/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Stein–Lovász greedy covering and transversal bounds

If every element `w ∈ W` of a finite ground set is hit by at least a `p`-fraction (`p > 0`) of
the tests in a nonempty finite family `S`, then for any integer threshold `a ≥ 1` (not required to
bound the test degrees), Stein's degree-descent induction produces a cover `G ⊆ S` of `W` of size
at most `|W| / a + (H_a - 1) / p` (`Cslib.exists_cover_card_le_card_div_add_harmonic_sub_one_div`).
Combining this with `H_a ≤ 1 + ln a` gives the primary bound `|W| / a + (ln a) / p` of the
Lovász–Stein covering theorem (`Cslib.exists_cover_card_le_card_div_add_log_div`, [Jukna2012,
Theorem 13.39]). When in addition each test `s ∈ S` hits at most `a` elements of `W`, double
counting `p * |W| ≤ a` yields the harmonic bound `H_a / p`
(`Cslib.exists_cover_card_le_harmonic_div`, valid for all `a : ℕ`) and the second inequality
`(1 + ln a) / p` of [Jukna2012, Theorem 13.39] (`Cslib.exists_cover_card_le_one_add_log_div`,
using `Real.log 0 = 0` at `a = 0`).

Specializing `S := X`, `W := F ⊆ 2 ^ X`, and `p := v / |X|` gives the Lovász–Stein transversal
bound without uniformity ([Jukna2012, Corollary 13.40]): if every set in `F` has size at least
`v ≥ 1` and every element of `X` belongs to at most `a` sets in `F`, then `F` has a transversal
`T ⊆ X` of size at most `(|X| / v) * H_a` (`Cslib.exists_transversal_card_le_harmonic`) and at
most `(|X| / v) * (1 + ln a)` (`Cslib.exists_transversal_card_le_one_add_log`).

When every element of `W` is hit equally often (`hconst`), taking `a := |W|` and double counting
yields a cover of size at most `(1 + ln |W|) |W| |S| / M` for any positive lower bound `M` on
total incidences (`Cslib.exists_cover_card_le_of_const_hit`, [Jukna2011, §1.2 and §2.6]).
Specializing to a uniform set family `F ⊆ 2 ^ X` gives Lemma 2 of
[Sergeev2026UniqueDisjointness, §3, p. 4] (`Cslib.exists_subset_cover_card_le_of_uniform`): `F`
contains a cover of `X` of size at most `(1 + ln |X|) |X| / s`, where `s` is the average
cardinality of a set in `F`.

## Main results

* `Cslib.exists_cover_card_le_card_div_add_harmonic_sub_one_div`: sharp Stein–Lovász harmonic
  covering bound `|W| / a + (H_a - 1) / p` for `1 ≤ a` ([Jukna2012, Theorem 13.39], harmonic form).
* `Cslib.exists_cover_card_le_card_div_add_log_div`: primary Lovász–Stein covering bound
  `|W| / a + (ln a) / p` for `1 ≤ a` ([Jukna2012, Theorem 13.39]).
* `Cslib.exists_cover_card_le_harmonic_div`, `Cslib.exists_cover_card_le_one_add_log_div`:
  Lovász–Stein covering bounds `H_a / p` and `(1 + ln a) / p` ([Jukna2012, Theorem 13.39]).
* `Cslib.exists_transversal_card_le_harmonic`, `Cslib.exists_transversal_card_le_one_add_log`:
  Lovász–Stein transversal bounds `(|X| / v) * H_a` and `(|X| / v) * (1 + ln a)` without
  uniformity ([Jukna2012, Corollary 13.40]).
* `Cslib.exists_cover_card_le_of_const_hit`: greedy covering from uniform degree and total
  incidences.
* `Cslib.exists_subset_cover_card_le_of_uniform`: Lemma 2 of [Sergeev2026UniqueDisjointness]
  (Sapozhenko–Lovász–Stein uniform set-covering bound).

## References

* [S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*, 2nd ed.][Jukna2011],
  §1.2 and §2.6
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012], Theorem 13.39
  and Corollary 13.40, p. 390
* [I. S. Sergeev, *Upper Bounds for the Monotone Rank of the Unique Disjointness Matrix*]
  [Sergeev2026UniqueDisjointness], §3, Lemma 2, p. 4
-/

public section

namespace Cslib

open Finset

/-- Double counting: if every `w ∈ U` is hit by at least `p * |S|` tests and every test hits at
most `b` elements of `U`, then `p * |U| ≤ b`. -/
private theorem mul_card_le_of_forall_card_filter_le {S β : Type*} [Fintype S] [Nonempty S]
    {U : Finset β} {hit : S → β → Prop} [DecidableRel hit] {p : ℝ} {b : ℕ}
    (hdeg : ∀ w ∈ U, p * Fintype.card S ≤ ((univ.filter (hit · w)).card : ℝ))
    (hbound : ∀ s : S, (U.filter (hit s ·)).card ≤ b) :
    p * (U.card : ℝ) ≤ b := by
  have hsum : (U.card : ℝ) * (p * Fintype.card S) ≤ (Fintype.card S : ℝ) * b := by
    simpa only [nsmul_eq_mul, card_univ] using
      card_nsmul_le_card_nsmul (s := U) (t := univ) (fun w s => hit s w)
        hdeg fun s _ => by exact_mod_cast hbound s
  nlinarith [show (0 : ℝ) < Fintype.card S from Nat.cast_pos.2 Fintype.card_pos]

/-- **Stein–Lovász degree-descent covering bound** (harmonic form of [Jukna2012], Theorem 13.39):
if every `w ∈ W` is hit by at least `p * |S|` tests in a nonempty finite family `S` (`p > 0`), then
for any integer threshold `a ≥ 1` (without assuming an upper bound on test degrees), some subset
`G ⊆ S` covers `W` with `|G| ≤ |W| / a + (H_a - 1) / p`. -/
theorem exists_cover_card_le_card_div_add_harmonic_sub_one_div
    {S β : Type*} [Fintype S] [Nonempty S]
    {W : Finset β} (hit : S → β → Prop) [DecidableRel hit] {p : ℝ} {a : ℕ}
    (hp : 0 < p) (ha : 1 ≤ a)
    (hdeg : ∀ w ∈ W, p * Fintype.card S ≤ ((univ.filter (hit · w)).card : ℝ)) :
    ∃ G : Finset S, (∀ w ∈ W, ∃ s ∈ G, hit s w) ∧
      (G.card : ℝ) ≤ (W.card : ℝ) / a + ((harmonic a : ℝ) - 1) / p := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · have hH : (1 : ℝ) ≤ (harmonic a : ℝ) := by exact_mod_cast one_le_harmonic (by omega)
    exact ⟨∅, by simp, by simpa using div_nonneg (sub_nonneg.2 hH) hp.le⟩
  obtain ⟨s₀, -, hs₀⟩ := exists_max_image (univ : Finset S) (fun s => (W.filter (hit s ·)).card)
    univ_nonempty
  set d := (W.filter (hit s₀ ·)).card
  have hd_ge : p * (W.card : ℝ) ≤ d :=
    mul_card_le_of_forall_card_filter_le hdeg fun s => hs₀ s (mem_univ s)
  have hd_pos : 0 < d := Nat.cast_pos.1 ((mul_pos hp (Nat.cast_pos.2 hWne.card_pos)).trans_le hd_ge)
  rcases lt_or_ge d a with hd_lt | hd_ge_a
  · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨G, hGcov, hGcard⟩ :=
      exists_cover_card_le_card_div_add_harmonic_sub_one_div hit hp (by omega : 1 ≤ a') hdeg
    refine ⟨G, hGcov, hGcard.trans ?_⟩
    have hWa' : p * (W.card : ℝ) ≤ a' := hd_ge.trans (by exact_mod_cast (by omega : d ≤ a'))
    have ha' : (0 : ℝ) < a' := Nat.cast_pos.2 (by omega)
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
    field_simp
    nlinarith
  · set W' := W.filter fun w => ¬ hit s₀ w
    have hsplit : d + W'.card = W.card := card_filter_add_card_filter_not (hit s₀ ·)
    obtain ⟨G', hG'cov, hG'card⟩ :=
      exists_cover_card_le_card_div_add_harmonic_sub_one_div (W := W') hit hp ha
        fun w hw => hdeg w (mem_filter.1 hw).1
    refine ⟨insert s₀ G', fun w hw => if h : hit s₀ w then ⟨s₀, mem_insert_self .., h⟩
      else (hG'cov w (mem_filter.2 ⟨hw, h⟩)).imp fun _ ⟨hs, hsw⟩ => ⟨mem_insert_of_mem hs, hsw⟩, ?_⟩
    have hcard : ((insert s₀ G').card : ℝ) ≤ G'.card + 1 := by exact_mod_cast card_insert_le s₀ G'
    have hW_ge : (W'.card : ℝ) + a ≤ W.card := by exact_mod_cast (by omega : W'.card + a ≤ W.card)
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 ha
    have : (W'.card : ℝ) / a + 1 ≤ (W.card : ℝ) / a :=
      (div_add_one ha_pos.ne').symm ▸ div_le_div_of_nonneg_right hW_ge ha_pos.le
    linarith
termination_by (a, W.card)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (show W'.card < W.card by omega)

/-- **Stein–Lovász covering theorem** ([Jukna2012], Theorem 13.39, primary bound): if every
`w ∈ W` is hit by at least `p * |S|` tests in a nonempty finite family `S` (`p > 0`), then for any
integer threshold `a ≥ 1` (without assuming an upper bound on test degrees), some subset `G ⊆ S`
covers `W` with `|G| ≤ |W| / a + (ln a) / p`. -/
theorem exists_cover_card_le_card_div_add_log_div
    {S β : Type*} [Fintype S] [Nonempty S]
    {W : Finset β} (hit : S → β → Prop) [DecidableRel hit] {p : ℝ} {a : ℕ}
    (hp : 0 < p) (ha : 1 ≤ a)
    (hdeg : ∀ w ∈ W, p * Fintype.card S ≤ ((univ.filter (hit · w)).card : ℝ)) :
    ∃ G : Finset S, (∀ w ∈ W, ∃ s ∈ G, hit s w) ∧
      (G.card : ℝ) ≤ (W.card : ℝ) / a + Real.log a / p := by
  obtain ⟨G, hGcov, hGcard⟩ :=
    exists_cover_card_le_card_div_add_harmonic_sub_one_div hit hp ha hdeg
  exact ⟨G, hGcov, hGcard.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (by linarith [harmonic_le_one_add_log a]) hp.le))⟩

/-- **Lovász–Stein harmonic covering theorem** ([Jukna2012], Theorem 13.39, harmonic form): if
every `w ∈ W` is hit by at least `p * |S|` tests in a nonempty finite family `S` (`p > 0`) and
every test hits at most `a` elements of `W`, then some subset `G ⊆ S` covers `W` with
`|G| ≤ H_a / p`. -/
theorem exists_cover_card_le_harmonic_div {S β : Type*} [Fintype S] [Nonempty S]
    {W : Finset β} (hit : S → β → Prop) [DecidableRel hit] {p : ℝ} {a : ℕ}
    (hp : 0 < p)
    (hdeg : ∀ w ∈ W, p * Fintype.card S ≤ ((univ.filter (hit · w)).card : ℝ))
    (hmax : ∀ s : S, (W.filter (hit s ·)).card ≤ a) :
    ∃ G : Finset S, (∀ w ∈ W, ∃ s ∈ G, hit s w) ∧
      (G.card : ℝ) ≤ (harmonic a : ℝ) / p := by
  have hWa : p * (W.card : ℝ) ≤ a := mul_card_le_of_forall_card_filter_le hdeg hmax
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hW0 : W = ∅ := card_eq_zero.1
      (Nat.cast_nonpos.1 (nonpos_of_mul_nonpos_right (Nat.cast_zero (R := ℝ) ▸ hWa) hp))
    exact ⟨∅, by simp [hW0], by simp⟩
  obtain ⟨G, hGcov, hGcard⟩ :=
    exists_cover_card_le_card_div_add_harmonic_sub_one_div hit hp ha hdeg
  refine ⟨G, hGcov, hGcard.trans ?_⟩
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 ha
  field_simp
  linarith

/-- **Lovász–Stein covering theorem** ([Jukna2012], Theorem 13.39, second inequality): if every
`w ∈ W` is hit by at least `p * |S|` tests in a nonempty finite family `S` (`p > 0`) and every
test hits at most `a` elements of `W`, then some subset `G ⊆ S` covers `W` with
`|G| ≤ (1 + ln a) / p` (valid for all `a : ℕ`, using Lean's `Real.log 0 = 0` convention at
`a = 0`; see `exists_cover_card_le_harmonic_div` for the exact `0` bound at `a = 0`). -/
theorem exists_cover_card_le_one_add_log_div {S β : Type*} [Fintype S] [Nonempty S]
    {W : Finset β} (hit : S → β → Prop) [DecidableRel hit] {p : ℝ} {a : ℕ}
    (hp : 0 < p)
    (hdeg : ∀ w ∈ W, p * Fintype.card S ≤ ((univ.filter (hit · w)).card : ℝ))
    (hmax : ∀ s : S, (W.filter (hit s ·)).card ≤ a) :
    ∃ G : Finset S, (∀ w ∈ W, ∃ s ∈ G, hit s w) ∧
      (G.card : ℝ) ≤ (1 + Real.log a) / p := by
  obtain ⟨G, hGcov, hGcard⟩ := exists_cover_card_le_harmonic_div hit hp hdeg hmax
  exact ⟨G, hGcov, hGcard.trans (div_le_div_of_nonneg_right (harmonic_le_one_add_log a) hp.le)⟩

/-- **Lovász–Stein harmonic transversal bound** ([Jukna2012], Corollary 13.40, harmonic form): if
every set `A ∈ F` (`F ⊆ 2 ^ X`) has size at least `v ≥ 1` and every element `x ∈ X` belongs to at
most `a` sets in `F`, then `F` has a transversal `T ⊆ X` meeting every set in `F` with
`|T| ≤ (|X| / v) * H_a`. -/
theorem exists_transversal_card_le_harmonic {α : Type*} [DecidableEq α]
    {X : Finset α} {F : Finset (Finset α)} (hF : F ⊆ X.powerset)
    {v a : ℕ} (hv : 1 ≤ v) (hsize : ∀ A ∈ F, v ≤ A.card)
    (hdeg : ∀ x ∈ X, (F.filter (x ∈ ·)).card ≤ a) :
    ∃ T ⊆ X, (∀ A ∈ F, (T ∩ A).Nonempty) ∧
      (T.card : ℝ) ≤ (X.card : ℝ) / v * (harmonic a : ℝ) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · exact ⟨∅, empty_subset X, by simp,
      by simpa using mul_nonneg (by positivity) (Rat.cast_nonneg.2 (harmonic_nonneg a))⟩
  have hXne : X.Nonempty := card_pos.1 <|
    (hv.trans (hsize A₀ hA₀)).trans (card_le_card (mem_powerset.1 (hF hA₀)))
  let _ : Nonempty X := hXne.coe_sort
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.2 hXne.card_pos
  have hdeg_hit : ∀ A ∈ F, (v : ℝ) / X.card * Fintype.card X ≤
      ((univ.filter fun x : X => x.val ∈ A).card : ℝ) := fun A hA => by
    have hcard : (univ.filter fun x : X => x.val ∈ A).card = A.card := by
      rw [univ_eq_attach, card_filter, sum_attach X fun x => if x ∈ A then 1 else 0, ← card_filter,
        filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 (hF hA))]
    rw [hcard, Fintype.card_coe, div_mul_cancel₀ _ hXpos.ne']
    exact_mod_cast hsize A hA
  obtain ⟨G, hGcov, hGcard⟩ :=
    exists_cover_card_le_harmonic_div (fun x : X => fun A => x.val ∈ A)
      (div_pos (Nat.cast_pos.2 hv) hXpos) hdeg_hit fun x => hdeg x.val x.property
  exact ⟨G.image Subtype.val, image_subset_iff.2 fun x _ => x.property,
    fun A hA => (hGcov A hA).elim fun x ⟨hxG, hxA⟩ =>
      ⟨x.val, mem_inter.2 ⟨mem_image_of_mem _ hxG, hxA⟩⟩,
    ((Nat.cast_le.2 card_image_le).trans hGcard).trans_eq
      (by rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm])⟩

/-- **Lovász–Stein transversal bound** ([Jukna2012], Corollary 13.40): if every set `A ∈ F`
(`F ⊆ 2 ^ X`) has size at least `v ≥ 1` and every element `x ∈ X` belongs to at most `a` sets in
`F`, then `F` has a transversal `T ⊆ X` meeting every set in `F` with
`|T| ≤ (|X| / v) * (1 + ln a)` (valid for all `a : ℕ`, using Lean's `Real.log 0 = 0` convention at
`a = 0`; see `exists_transversal_card_le_harmonic` for the exact `0` bound at `a = 0`). -/
theorem exists_transversal_card_le_one_add_log {α : Type*} [DecidableEq α]
    {X : Finset α} {F : Finset (Finset α)} (hF : F ⊆ X.powerset)
    {v a : ℕ} (hv : 1 ≤ v) (hsize : ∀ A ∈ F, v ≤ A.card)
    (hdeg : ∀ x ∈ X, (F.filter (x ∈ ·)).card ≤ a) :
    ∃ T ⊆ X, (∀ A ∈ F, (T ∩ A).Nonempty) ∧
      (T.card : ℝ) ≤ (X.card : ℝ) / v * (1 + Real.log a) := by
  obtain ⟨T, hTX, hTcov, hTcard⟩ := exists_transversal_card_le_harmonic hF hv hsize hdeg
  exact ⟨T, hTX, hTcov, hTcard.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log a)
    (by positivity))⟩

/-- **Greedy covering from constant hit count and total incidences** ([Jukna2011, §1.2 and §2.6]):
if every element of `W` (`W` nonempty) is hit by the same number of tests in `S` and the total
number of incidences is at least `M > 0`, some subset `G ⊆ S` covers `W` with
`|G| ≤ (1 + ln |W|) |W| |S| / M`. -/
theorem exists_cover_card_le_of_const_hit {S β : Type*} [Fintype S] [Nonempty S]
    {W : Finset β} (hW : W.Nonempty) (hit : S → β → Prop) [DecidableRel hit]
    (hconst : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      (univ.filter (hit · w₁)).card = (univ.filter (hit · w₂)).card)
    {M : ℝ} (hM0 : 0 < M) (hM : M ≤ ∑ s : S, ((W.filter (hit s ·)).card : ℝ)) :
    ∃ G : Finset S, (∀ w ∈ W, ∃ s ∈ G, hit s w) ∧
      (G.card : ℝ) ≤ (1 + Real.log W.card) * W.card * Fintype.card S / M := by
  obtain ⟨w₀, hw₀⟩ := id hW
  have hWpos : (0 : ℝ) < W.card := Nat.cast_pos.2 hW.card_pos
  have hSpos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  have hdouble : M ≤ W.card * ((univ.filter (hit · w₀)).card : ℝ) :=
    calc M ≤ ∑ s : S, ((W.filter (hit s ·)).card : ℝ) := hM
      _ = ∑ w ∈ W, ((univ.filter (hit · w)).card : ℝ) := by
          exact_mod_cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := W) (t := univ) (fun w s => hit s w)).symm
      _ = W.card * ((univ.filter (hit · w₀)).card : ℝ) := by
          rw [sum_congr rfl fun w hw => congrArg Nat.cast (hconst w hw w₀ hw₀), sum_const,
            nsmul_eq_mul]
  obtain ⟨G, hGcov, hGcard⟩ := exists_cover_card_le_one_add_log_div hit
    (p := M / (W.card * Fintype.card S)) (by positivity)
    (fun w hw => by
      rw [hconst w hw w₀ hw₀]
      field_simp
      nlinarith)
    fun s => card_filter_le W (hit s ·)
  exact ⟨G, hGcov, hGcard.trans_eq (by field_simp)⟩

/-- **Sapozhenko–Lovász–Stein uniform set-covering bound**
([Sergeev2026UniqueDisjointness, §3, Lemma 2, p. 4]; [Jukna2011, §2.6]): if `F ⊆ 2 ^ X` uniformly
covers a nonempty finite set `X` (`∀ x ∈ X, #{A ∈ F | x ∈ A} = d` with `d ≥ 1`), then `F` contains
a covering `G ⊆ F` of `X` of size `|G| ≤ (1 + ln |X|) |X| / s`, where
`s = (∑ A ∈ F, |A|) / |F|` is the average cardinality of a set in `F`. -/
theorem exists_subset_cover_card_le_of_uniform {α : Type*} [DecidableEq α]
    {X : Finset α} (hX : X.Nonempty) {F : Finset (Finset α)} (hF : F ⊆ X.powerset)
    {d : ℕ} (hd : 1 ≤ d) (hunif : ∀ x ∈ X, (F.filter (x ∈ ·)).card = d) :
    ∃ G ⊆ F, X ⊆ G.biUnion id ∧
      (G.card : ℝ) ≤ (1 + Real.log X.card) * X.card / ((∑ A ∈ F, (A.card : ℝ)) / F.card) := by
  obtain ⟨x₀, hx₀⟩ := id hX
  obtain ⟨A₀, hA₀⟩ := card_pos.1 ((hunif x₀ hx₀).symm ▸ hd)
  let _ : Nonempty F := ⟨⟨A₀, (mem_filter.1 hA₀).1⟩⟩
  have hcard_hit (x : α) :
      (univ.filter fun A : F => x ∈ A.val).card = (F.filter (x ∈ ·)).card := by
    rw [univ_eq_attach, card_filter, sum_attach F fun A => if x ∈ A then 1 else 0, ← card_filter]
  have hsum_eq : ∑ A ∈ F, (A.card : ℝ) = ∑ A : F, ((X.filter (· ∈ A.val)).card : ℝ) := by
    rw [← sum_attach F fun A => (A.card : ℝ), ← univ_eq_attach]
    refine sum_congr rfl fun A _ => ?_
    rw [filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 (hF A.property))]
  obtain ⟨G', hG'cov, hG'card⟩ := exists_cover_card_le_of_const_hit hX
    (fun A : F => fun x => x ∈ A.val)
    (fun x₁ hx₁ x₂ hx₂ => by rw [hcard_hit, hcard_hit, hunif x₁ hx₁, hunif x₂ hx₂])
    (sum_pos' (fun _ _ => by positivity)
      ⟨A₀, (mem_filter.1 hA₀).1, Nat.cast_pos.2 (card_pos.2 ⟨x₀, (mem_filter.1 hA₀).2⟩)⟩)
    hsum_eq.le
  exact ⟨G'.image Subtype.val, image_subset_iff.2 fun A _ => A.property,
    fun x hx => (hG'cov x hx).elim fun A' ⟨hA'G, hxA'⟩ =>
      mem_biUnion.2 ⟨A'.val, mem_image_of_mem _ hA'G, hxA'⟩,
    ((Nat.cast_le.2 card_image_le).trans hG'card).trans_eq
      (by rw [Fintype.card_coe, div_div_eq_mul_div])⟩

end Cslib
