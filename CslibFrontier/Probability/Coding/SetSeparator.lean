/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distributional Prefix-Free Set-Separator Codes

Given a finite universe `Fin S` and any distribution `μ` over disjoint subset pairs
`(A, B) : Finset (Fin S) × Finset (Fin S)`, this module constructs a `μ`-dependent deterministic
prefix-free binary code `enc` together with a decoding predicate `sep : List Bool → Fin S → Bool`
such that:

1. `Set.range enc` satisfies `InformationTheory.IsPrefixFree`, so `enc (A, B)` can be concatenated
   with subsequent protocol fields without length headers via
   `InformationTheory.IsPrefixFree.bind_append`
   (`CslibFrontier/Foundations/Data/BitString/List/PrefixFree.lean`).
2. For every disjoint pair `(A, B)`, `sep (enc (A, B))` evaluates to `true` on `A` and `false` on
   `B` (so `sepSet sep (enc (A, B))` contains `A` and is disjoint from `B`).
3. Under `μ`, the expected bit length of `enc` is at most
   `2 * E_μ[|A| + |B|] + 7`.

## Source attribution and formalization adaptation

* **Pinned source:** [LiLiangYuZhou2023] (`arXiv:2306.02253v3`, Section 5.1, Theorem 5.2, PDF p. 23
  / printed p. 22, and its application to cell sets `S_B` and `S_A \ S_B` in Section 5.1 Step 3,
  PDF p. 23 / printed p. 22, and Section 5.2 Eq. (11), PDF p. 25 / printed p. 24).
* **Source statement (paraphrase):** Theorem 5.2 of [LiLiangYuZhou2023] cites
  [ChazelleKilianRubinfeldTal2004], stating that for any two disjoint subsets `A, B` of a finite
  universe there exists a separating set `S*` (`A ⊆ S*` and `B ∩ S* = ∅`) encodable within at most
  `β (|A| + |B|)` bits in expectation for all `|A| + |B| > 0`, for a global constant `β > 0`.
* **Intentional proof and statement adaptation (original):** Rather than formalizing hypergraph
  peeling from [ChazelleKilianRubinfeldTal2004], `exists_prefixFree_separator_code` proves a
  distributional prefix-free variant tailored to [LiLiangYuZhou2023] Section 5.1 Step 3 and
  Section 5.2 Eq. (11), where receiver Bob has unbounded free computation and knows the input
  distribution `μ`. Specifically, `exists_prefixFree_separator_code` differs from Theorem 5.2 in
  three ways:
  1. `enc` and `sep` depend on `μ` (fixing a deterministic codebook `θ₀` adapted to `μ`);
  2. only the `μ`-average codeword length `E_μ[|enc(A, B)|]` is bounded (not per-pair expectation);
  3. there is an additive `+ 7` bits covering the empty case `|A| + |B| = 0` alongside `β = 2`.
  Sampling `T = 2 ^ (2 * S + 2)` independent uniform bitmasks on `Fin S`, encoding the 1-based
  index of the first separating mask (`Fin.find?`) via `true :: eliasGamma (j₀ + 1)` (or
  `false :: List.ofFn (fun i => decide (i ∈ A))` of length `S + 1` if none separates), and
  averaging over the random codebook yields `(enc, sep)`.

## Main definitions

* `Cslib.Probability.Coding.sepSet`: separating `Finset (Fin S)` decoded from a separator predicate
  and codeword.

## Main results

* `Cslib.Probability.Coding.mem_sepSet`, `Cslib.Probability.Coding.subset_sepSet_and_disjoint`:
  membership characterization and conversion from pointwise Boolean separation to
  `A ⊆ sepSet sep w ∧ Disjoint B (sepSet sep w)`.
* `Cslib.Probability.Coding.exists_prefixFree_separator_code`: existence of a `μ`-dependent
  deterministic prefix-free separator code with `μ`-expected bit length `≤ 2 * E_μ[|A| + |B|] + 7`.

## References

* [B. Chazelle, J. Kilian, R. Rubinfeld, A. Tal, *The Bloomier Filter: An Efficient Data Structure
  for Static Support Lookup Tables*][ChazelleKilianRubinfeldTal2004].
* [T. Li, J. Liang, H. Yu, R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Section 5.1, Theorem 5.2, and Section 5.2, Eq. (11).
-/

public section

namespace Cslib.Probability.Coding

open Cslib.BitString Cslib.Probability.PMF InformationTheory
open scoped BigOperators ENNReal

/-- Finite separating set `{x : Fin S | sep w x = true}` decoded from a separator codeword `w`. -/
def sepSet {S : ℕ} (sep : List Bool → Fin S → Bool) (w : List Bool) : Finset (Fin S) :=
  Finset.univ.filter fun x => sep w x = true

@[simp]
theorem mem_sepSet {S : ℕ} {sep : List Bool → Fin S → Bool} {w : List Bool} {x : Fin S} :
    x ∈ sepSet sep w ↔ sep w x = true := by
  simp [sepSet]

/-- Pointwise Boolean separation on `(A, B)` implies `A ⊆ sepSet sep w` and
`Disjoint B (sepSet sep w)`. -/
theorem subset_sepSet_and_disjoint {S : ℕ} {sep : List Bool → Fin S → Bool} {w : List Bool}
    {A B : Finset (Fin S)}
    (hA : ∀ x ∈ A, sep w x = true) (hB : ∀ y ∈ B, sep w y = false) :
    A ⊆ sepSet sep w ∧ Disjoint B (sepSet sep w) := by
  refine ⟨fun x hx => (mem_sepSet).mpr (hA x hx), ?_⟩
  rw [Finset.disjoint_left]
  intro y hy hmem
  have htrue : sep w y = true := (mem_sepSet).mp hmem
  rw [hB y hy] at htrue
  cases htrue

/-! ### Codebook construction for a fixed mask table `θ` -/

private def separates {S : ℕ} (r : Fin S → Bool) (A B : Finset (Fin S)) : Bool :=
  decide ((∀ x ∈ A, r x = true) ∧ (∀ y ∈ B, r y = false))

private theorem separates_eq_true_iff {S : ℕ} {r : Fin S → Bool} {A B : Finset (Fin S)} :
    separates r A B = true ↔ (∀ x ∈ A, r x = true) ∧ (∀ y ∈ B, r y = false) :=
  decide_eq_true_iff

private def encOf {S T : ℕ} (θ : Fin T → Fin S → Bool)
    (ab : Finset (Fin S) × Finset (Fin S)) : List Bool :=
  match Fin.find? (fun j : Fin T => separates (θ j) ab.1 ab.2) with
  | some j₀ => true :: eliasGamma (j₀.val + 1)
  | none => false :: List.ofFn (fun i : Fin S => decide (i ∈ ab.1))

private def sepOf {S T : ℕ} (θ : Fin T → Fin S → Bool) : List Bool → Fin S → Bool
  | true :: code =>
    let idx := decodeEliasGamma code - 1
    if h : idx < T then θ ⟨idx, h⟩ else fun _ => false
  | false :: bits => fun i => bits.getD i.val false
  | [] => fun _ => false

private theorem isPrefixFree_range_encOf {S T : ℕ} (θ : Fin T → Fin S → Bool) :
    IsPrefixFree (Set.range (encOf θ)) := by
  rintro _ ⟨ab₁, rfl⟩ _ ⟨ab₂, rfl⟩ hpref
  unfold encOf at hpref ⊢
  cases h₁ : Fin.find? (fun j : Fin T => separates (θ j) ab₁.1 ab₁.2) <;>
    cases h₂ : Fin.find? (fun j : Fin T => separates (θ j) ab₂.1 ab₂.2) <;>
    simp only [h₁, h₂] at hpref ⊢
  · rcases hpref with ⟨r, hr⟩
    have hlen := congrArg List.length hr
    simp only [List.length_append, List.length_cons, List.length_ofFn] at hlen
    have hr_nil : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [← hr, hr_nil, List.append_nil]
  · cases List.cons_prefix_cons.mp hpref |>.1
  · cases List.cons_prefix_cons.mp hpref |>.1
  · have hsub : eliasGamma (_ + 1) <+: eliasGamma (_ + 1) := (List.cons_prefix_cons.mp hpref).2
    rw [isPrefixFree_range_eliasGamma _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hsub]

private theorem sepOf_encOf {S T : ℕ} (θ : Fin T → Fin S → Bool)
    {A B : Finset (Fin S)} (hdisj : Disjoint A B) :
    (∀ x ∈ A, sepOf θ (encOf θ (A, B)) x = true) ∧
      (∀ y ∈ B, sepOf θ (encOf θ (A, B)) y = false) := by
  unfold encOf
  cases h : Fin.find? (fun j : Fin T => separates (θ j) A B) with
  | none =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · simp [sepOf, hx]
    · have hyA : y ∉ A := Finset.disjoint_right.mp hdisj hy
      simp [sepOf, hyA]
  | some j₀ =>
    have hsep := separates_eq_true_iff.mp (Fin.eq_true_of_find?_eq_some h)
    have hdec : decodeEliasGamma (eliasGamma (j₀.val + 1)) - 1 = j₀.val := by
      rw [decodeEliasGamma_eliasGamma (by omega)]
      omega
    have heval : sepOf θ (true :: eliasGamma (j₀.val + 1)) = θ j₀ := by
      funext i
      simp only [sepOf, hdec, dite_eq_left j₀.isLt, Fin.eta]
    rw [heval]
    exact hsep

/-! ### Expected codeword length under a random uniform codebook -/

private theorem card_filter_separates {S : ℕ} {A B : Finset (Fin S)} (hdisj : Disjoint A B) :
    (Finset.univ.filter fun r : Fin S → Bool => separates r A B = true).card =
      2 ^ (S - (A.card + B.card)) := by
  let U_rem : Finset (Fin S) := (A ∪ B)ᶜ
  let extend : ({i : Fin S // i ∈ U_rem} → Bool) → Fin S → Bool :=
    fun f i => if hi : i ∈ U_rem then f ⟨i, hi⟩ else decide (i ∈ A)
  have hbij : (Finset.univ : Finset ({i : Fin S // i ∈ U_rem} → Bool)).card =
      (Finset.univ.filter fun r : Fin S → Bool => separates r A B = true).card := by
    refine Finset.card_bij (fun f _ => extend f) ?_ ?_ ?_
    · intro f _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, separates_eq_true_iff.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
      · have hx_not : x ∉ U_rem := by simp [U_rem, hx]
        simp [extend, hx_not, hx]
      · have hy_not : y ∉ U_rem := by simp [U_rem, hy]
        have hyA : y ∉ A := Finset.disjoint_right.mp hdisj hy
        simp [extend, hy_not, hyA]
    · intro f₁ _ f₂ _ heq
      funext ⟨i, hi⟩
      have hi_eq := congrFun heq i
      simpa [extend, hi] using hi_eq
    · intro r hr
      obtain ⟨hA, hB⟩ := separates_eq_true_iff.mp (Finset.mem_filter.mp hr).2
      refine ⟨fun x => r x.val, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ U_rem
      · simp [extend, hi]
      · have hiAB : i ∈ A ∪ B := by
          dsimp only [U_rem] at hi
          rwa [Finset.mem_compl, not_not] at hi
        rcases Finset.mem_union.mp hiAB with hiA | hiB
        · simp [extend, hi, hiA, hA i hiA]
        · have hiA : i ∉ A := Finset.disjoint_right.mp hdisj hiB
          simp [extend, hi, hiA, hB i hiB]
  rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  congr 1
  rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj]

private theorem sum_row_separates_false {S : ℕ} {A B : Finset (Fin S)} (hdisj : Disjoint A B) :
    (∑ r : Fin S → Bool,
      ((PMF.uniformOfFintype (Fin S → Bool)) r).toReal *
        (if separates r A B = false then (1 : ℝ) else 0)) =
      1 - (2⁻¹ : ℝ) ^ (A.card + B.card) := by
  classical
  let μ := PMF.uniformOfFintype (Fin S → Bool)
  let event : Set (Fin S → Bool) := {r | separates r A B = true}
  have hk_le : A.card + B.card ≤ S := by
    have hle := Finset.card_le_univ (A ∪ B)
    rwa [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
  have hmass : (μ.toOuterMeasure event).toReal = (2⁻¹ : ℝ) ^ (A.card + B.card) := by
    dsimp only [μ]
    rw [toOuterMeasure_uniformOfFintype_toReal]
    simp only [event, Set.mem_ofPred_eq, card_filter_separates hdisj, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity),
      one_mul, ← pow_add, Nat.sub_add_cancel hk_le]
  have hcompl := eq_sub_of_add_eq' (toOuterMeasure_toReal_add_compl μ event)
  rw [hmass, toOuterMeasure_toReal_eq_sum_ite] at hcompl
  simpa only [μ, event, Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true] using hcompl

private theorem sum_codebook_prefix_false {S T : ℕ} {A B : Finset (Fin S)}
    (hdisj : Disjoint A B) {m : ℕ} (hm : m ≤ T) :
    (∑ θ : Fin T → Fin S → Bool,
      ((PMF.uniformOfFintype (Fin T → Fin S → Bool)) θ).toReal *
        (if ∀ j : Fin T, j.val < m → separates (θ j) A B = false then (1 : ℝ) else 0)) =
      (1 - (2⁻¹ : ℝ) ^ (A.card + B.card)) ^ m := by
  let rowPMF := PMF.uniformOfFintype (Fin S → Bool)
  let cbPMF := PMF.uniformOfFintype (Fin T → Fin S → Bool)
  have hmass (θ : Fin T → Fin S → Bool) :
      (cbPMF θ).toReal = ∏ j : Fin T, (rowPMF (θ j)).toReal := by
    simp [cbPMF, rowPMF, PMF.uniformOfFintype_apply, Fintype.card_fin,
      Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_pow, ← inv_pow]
  have hind (θ : Fin T → Fin S → Bool) :
      (if ∀ j : Fin T, j.val < m → separates (θ j) A B = false then (1 : ℝ) else 0) =
        ∏ j : Fin T,
          (if j.val < m then (if separates (θ j) A B = false then (1 : ℝ) else 0) else 1) := by
    split_ifs with hall
    · exact (Finset.prod_eq_one fun j _ => by by_cases hj : j.val < m <;> simp [hj, hall j]).symm
    · push Not at hall
      obtain ⟨j, hj, hsep⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hsep])).symm
  let g (j : Fin T) (r : Fin S → Bool) : ℝ :=
    (rowPMF r).toReal * (if j.val < m then (if separates r A B = false then 1 else 0) else 1)
  have hterm (θ : Fin T → Fin S → Bool) :
      (cbPMF θ).toReal *
        (if ∀ j : Fin T, j.val < m → separates (θ j) A B = false then (1 : ℝ) else 0) =
      ∏ j : Fin T, g j (θ j) := by
    rw [hmass θ, hind θ, ← Finset.prod_mul_distrib]
  change (∑ θ : Fin T → Fin S → Bool,
    (cbPMF θ).toReal *
      (if ∀ j : Fin T, j.val < m → separates (θ j) A B = false then (1 : ℝ) else 0)) = _
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hfactor (j : Fin T) :
      ∑ r : Fin S → Bool, g j r =
        if j.val < m then 1 - (2⁻¹ : ℝ) ^ (A.card + B.card) else 1 := by
    by_cases hj : j.val < m
    · rw [ite_eq_left hj]
      dsimp only [g]
      simp_rw [ite_eq_left hj]
      exact sum_row_separates_false hdisj
    · rw [ite_eq_right hj]
      dsimp only [g]
      simp_rw [ite_eq_right hj, mul_one]
      exact sum_toReal rowPMF
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Fin.card_filter_val_lt, min_eq_right hm]

private theorem nat_log_le_add_sum_pow_le {v k L : ℕ} (hv1 : 1 ≤ v) (hvL : v ≤ 2 ^ L) :
    Nat.log 2 v ≤ k + ∑ s ∈ Finset.range (L - k), (if 2 ^ (k + 1 + s) ≤ v then 1 else 0) := by
  set ℓ := Nat.log 2 v
  have hℓL : ℓ ≤ L := (Nat.log_mono_right hvL).trans (Nat.log_pow Nat.one_lt_two L).le
  calc ℓ ≤ k + (ℓ - k) := by omega
    _ = k + ∑ s ∈ Finset.range (ℓ - k), (if 2 ^ (k + 1 + s) ≤ v then 1 else 0) := by
        rw [Finset.sum_ite_of_true]
        · simp
        · intro s hs
          rw [Finset.mem_range] at hs
          exact (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mp (by omega)
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) k

private theorem one_sub_half_pow_pow_two_pow_le (k r : ℕ) :
    (1 - (2⁻¹ : ℝ) ^ k) ^ (2 ^ (k + r)) ≤ (2⁻¹ : ℝ) ^ r := by
  have hp0 : 0 ≤ (2⁻¹ : ℝ) ^ k := by positivity
  have hp1 : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hmp_eq : ((2 ^ (k + r) : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ k = (2 : ℝ) ^ r := by
    push_cast
    rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  have hmp_pos : 0 < (2 : ℝ) ^ r := by positivity
  calc (1 - (2⁻¹ : ℝ) ^ k) ^ (2 ^ (k + r))
      ≤ 1 / (1 + ((2 ^ (k + r) : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ k) :=
        Real.one_sub_pow_le_one_div_one_add_mul hp0 hp1 (2 ^ (k + r))
    _ ≤ 1 / (2 : ℝ) ^ r := one_div_le_one_div_of_le hmp_pos (by linarith)
    _ = (2⁻¹ : ℝ) ^ r := by rw [one_div, ← inv_pow]

private theorem expected_length_encOf_le {S : ℕ} {A B : Finset (Fin S)} (hdisj : Disjoint A B) :
    let T := 2 ^ (2 * S + 2)
    (∑ θ : Fin T → Fin S → Bool,
      ((PMF.uniformOfFintype (Fin T → Fin S → Bool)) θ).toReal *
        ((encOf θ (A, B)).length : ℝ)) ≤
      2 * ((A.card + B.card : ℕ) : ℝ) + 7 := by
  set L := 2 * S + 2
  set T := 2 ^ L
  set k := A.card + B.card
  have hk_le : k ≤ S := by
    have hle := Finset.card_le_univ (A ∪ B)
    rwa [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
  let fail (m : ℕ) (θ : Fin T → Fin S → Bool) : ℝ :=
    if ∀ j : Fin T, j.val < m → separates (θ j) A B = false then 1 else 0
  have hfail_nonneg (m : ℕ) (θ : Fin T → Fin S → Bool) : 0 ≤ fail m θ := by
    dsimp only [fail]
    split_ifs <;> norm_num
  have hpointwise (θ : Fin T → Fin S → Bool) :
      ((encOf θ (A, B)).length : ℝ) ≤
        2 + 2 * (k : ℝ) +
          2 * (∑ s ∈ Finset.range (L - k), fail (2 ^ (k + s)) θ) +
          (S + 1 : ℝ) * fail T θ := by
    unfold encOf
    cases hhit : Fin.find? (fun j : Fin T => separates (θ j) A B) with
    | none =>
      have hfT : fail T θ = 1 :=
        ite_eq_left fun j _ => Fin.eq_false_of_find?_eq_none hhit j
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.range (L - k), fail (2 ^ (k + s)) θ :=
        Finset.sum_nonneg fun s _ => hfail_nonneg _ θ
      simp only [List.length_cons, List.length_ofFn, Nat.cast_add, Nat.cast_one, hfT, mul_one]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    | some j₀ =>
      have hlog_real : (Nat.log 2 (j₀.val + 1) : ℝ) ≤
          (k : ℝ) + ∑ s ∈ Finset.range (L - k),
            (if 2 ^ (k + 1 + s) ≤ j₀.val + 1 then (1 : ℝ) else 0) :=
        mod_cast nat_log_le_add_sum_pow_le (k := k) (L := L) (by omega) j₀.isLt
      have hind_le : ∑ s ∈ Finset.range (L - k),
            (if 2 ^ (k + 1 + s) ≤ j₀.val + 1 then (1 : ℝ) else 0) ≤
          ∑ s ∈ Finset.range (L - k), fail (2 ^ (k + s)) θ := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs with hpow
        · have h2 : 2 ^ (k + s) ≤ j₀.val := by
            have hpow' : 2 * 2 ^ (k + s) ≤ j₀.val + 1 := by
              simpa [Nat.pow_succ', Nat.add_right_comm k 1 s] using hpow
            have hpos := Nat.two_pow_pos (k + s)
            omega
          dsimp only [fail]
          rw [ite_eq_left fun j hj =>
            Fin.eq_false_of_find?_eq_some_of_lt hhit j (Fin.lt_def.mpr (lt_of_lt_of_le hj h2))]
        · exact hfail_nonneg _ θ
      simp only [List.length_cons, length_eliasGamma, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ S + 1) (hfail_nonneg T θ)]
  let cbPMF := PMF.uniformOfFintype (Fin T → Fin S → Bool)
  have hsum_pt : ∑ θ, (cbPMF θ).toReal * ((encOf θ (A, B)).length : ℝ) ≤
      2 + 2 * (k : ℝ) +
        2 * (∑ s ∈ Finset.range (L - k), ∑ θ, (cbPMF θ).toReal * fail (2 ^ (k + s)) θ) +
        (S + 1 : ℝ) * (∑ θ, (cbPMF θ).toReal * fail T θ) := by
    calc ∑ θ, (cbPMF θ).toReal * ((encOf θ (A, B)).length : ℝ)
        ≤ ∑ θ, (cbPMF θ).toReal *
            (2 + 2 * (k : ℝ) +
              2 * (∑ s ∈ Finset.range (L - k), fail (2 ^ (k + s)) θ) +
              (S + 1 : ℝ) * fail T θ) := by
          gcongr with θ
          exact hpointwise θ
      _ = (∑ θ, (cbPMF θ).toReal) * (2 + 2 * (k : ℝ)) +
            2 * (∑ s ∈ Finset.range (L - k), ∑ θ, (cbPMF θ).toReal * fail (2 ^ (k + s)) θ) +
            (S + 1 : ℝ) * (∑ θ, (cbPMF θ).toReal * fail T θ) := by sum_ring [mul_add]
      _ = 2 + 2 * (k : ℝ) +
            2 * (∑ s ∈ Finset.range (L - k), ∑ θ, (cbPMF θ).toReal * fail (2 ^ (k + s)) θ) +
            (S + 1 : ℝ) * (∑ θ, (cbPMF θ).toReal * fail T θ) := by rw [sum_toReal cbPMF, one_mul]
  have htail_sum :
      ∑ s ∈ Finset.range (L - k), (∑ θ, (cbPMF θ).toReal * fail (2 ^ (k + s)) θ) ≤ 2 := by
    calc ∑ s ∈ Finset.range (L - k), (∑ θ, (cbPMF θ).toReal * fail (2 ^ (k + s)) θ)
        ≤ ∑ s ∈ Finset.range (L - k), (2⁻¹ : ℝ) ^ s := Finset.sum_le_sum fun s hs => by
          have hks_lt : k + s < L := Nat.lt_sub_iff_add_lt'.mp (Finset.mem_range.mp hs)
          rw [sum_codebook_prefix_false hdisj (Nat.pow_le_pow_right Nat.two_pos hks_lt.le)]
          exact one_sub_half_pow_pow_two_pow_le k s
      _ ≤ 2 := by simpa only [one_div] using sum_geometric_two_le (L - k)
  have hfallback_le : (S + 1 : ℝ) * (∑ θ, (cbPMF θ).toReal * fail T θ) ≤ 1 := by
    rw [sum_codebook_prefix_false hdisj le_rfl]
    have hpow_S : (S + 1 : ℝ) ≤ (2 : ℝ) ^ (L - k) := by
      exact_mod_cast Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right Nat.two_pos (by omega : S + 1 ≤ L - k))
    have hT_eq : T = 2 ^ (k + (L - k)) := by
      simp [T, Nat.add_sub_of_le (by omega : k ≤ L)]
    calc (S + 1 : ℝ) * (1 - (2⁻¹ : ℝ) ^ k) ^ T
        ≤ (2 : ℝ) ^ (L - k) * (2⁻¹ : ℝ) ^ (L - k) :=
          mul_le_mul hpow_S (hT_eq ▸ one_sub_half_pow_pow_two_pow_le k (L - k))
            (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _)
            (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  linarith

/-- **Distributional prefix-free set-separator code** (adapting [LiLiangYuZhou2023], Section 5.1,
Theorem 5.2, without hypergraph peeling from [ChazelleKilianRubinfeldTal2004]): for any
distribution `μ` over disjoint pairs `(A, B)` of subsets of `Fin S`, there exist a deterministic
prefix-free encoding `enc` (`IsPrefixFree (Set.range enc)`) and decoding predicate `sep` separating
all disjoint pairs with `μ`-expected codeword length `≤ 2 * E_μ[|A| + |B|] + 7`.

Unlike Theorem 5.2 of [LiLiangYuZhou2023] (which gives a single randomized scheme with per-instance
expected length `β (|A| + |B|)` for `|A| + |B| > 0`), here `enc` and `sep` depend on `μ`, only the
`μ`-average codeword length is bounded, and the `+ 7` term covers `|A| + |B| = 0`. -/
theorem exists_prefixFree_separator_code {S : ℕ}
    (μ : PMF (Finset (Fin S) × Finset (Fin S)))
    (hdisj : ∀ ab ∈ μ.support, Disjoint ab.1 ab.2) :
    ∃ (enc : Finset (Fin S) × Finset (Fin S) → List Bool)
      (sep : List Bool → Fin S → Bool),
      IsPrefixFree (Set.range enc) ∧
      (∀ A B : Finset (Fin S), Disjoint A B →
        (∀ x ∈ A, sep (enc (A, B)) x = true) ∧
        (∀ y ∈ B, sep (enc (A, B)) y = false)) ∧
      ∑ ab, (μ ab).toReal * ((enc ab).length : ℝ) ≤
        2 * (∑ ab, (μ ab).toReal * ((ab.1.card + ab.2.card : ℕ) : ℝ)) + 7 := by
  let T := 2 ^ (2 * S + 2)
  let cbPMF := PMF.uniformOfFintype (Fin T → Fin S → Bool)
  let score (θ : Fin T → Fin S → Bool) : ℝ :=
    ∑ ab, (μ ab).toReal * ((encOf θ ab).length : ℝ)
  set bound : ℝ := 2 * (∑ ab, (μ ab).toReal * ((ab.1.card + ab.2.card : ℕ) : ℝ)) + 7
  have havg : ∑ θ, (cbPMF θ).toReal * score θ ≤ bound := by
    calc ∑ θ, (cbPMF θ).toReal * score θ
        = ∑ ab, (μ ab).toReal *
            (∑ θ, (cbPMF θ).toReal * ((encOf θ ab).length : ℝ)) := by sum_ring [score]
      _ ≤ ∑ ab, (μ ab).toReal * (2 * ((ab.1.card + ab.2.card : ℕ) : ℝ) + 7) := by
          refine Finset.sum_le_sum fun ab _ => ?_
          by_cases hab : ab ∈ μ.support
          · exact mul_le_mul_of_nonneg_left
              (expected_length_encOf_le (hdisj ab hab)) ENNReal.toReal_nonneg
          · have h0 : (μ ab).toReal = 0 := by simp [(PMF.apply_eq_zero_iff μ ab).mpr hab]
            simp [h0]
      _ = bound := by
          simp only [bound, mul_add, mul_left_comm _ (2 : ℝ), Finset.sum_add_distrib,
            ← Finset.sum_mul, sum_toReal μ, one_mul, ← Finset.mul_sum]
  obtain ⟨θ₀, -, hθ₀⟩ := Finset.exists_le_of_sum_le (f := fun θ => (cbPMF θ).toReal * score θ)
    (g := fun θ => (cbPMF θ).toReal * bound) Finset.univ_nonempty
    (by simpa only [← Finset.sum_mul, sum_toReal cbPMF, one_mul] using havg)
  have hpos : 0 < (cbPMF θ₀).toReal := by
    simp [cbPMF, PMF.uniformOfFintype_apply, Fintype.card_fin, Fintype.card_bool,
      ENNReal.toReal_inv, ENNReal.toReal_pow]
  exact ⟨encOf θ₀, sepOf θ₀, isPrefixFree_range_encOf θ₀, fun A B hAB => sepOf_encOf θ₀ hAB,
    le_of_mul_le_mul_left hθ₀ hpos⟩

end Cslib.Probability.Coding
