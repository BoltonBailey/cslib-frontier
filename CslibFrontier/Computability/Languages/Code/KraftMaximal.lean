/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import CslibFrontier.Computability.Languages.SardinasPatterson -- shake: keep
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Foundations.Data.List.Append
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# General D-ary Kraft–McMillan Equivalence and Schützenberger's Finite Maximal Code Theorem

This module bridges Mathlib's `Mathlib.InformationTheory.Coding.{Kraft,KraftMcMillan}` and
Frontier's binary Kraft development (`CslibFrontier.Algorithms.Lean.Huffman.Kraft`) with the
general $D$-ary variable-length code theory of [JurgensenKonstantinidis1997], [BerstelPerrin1985],
[Kraft1949], [McMillan1956], and [Schutzenberger1955]:

1. **Arbitrary-code Kraft–McMillan inequality**: extends Mathlib's finite
   `IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one` to arbitrary (possibly infinite)
   uniquely decodable codes over a finite nonempty alphabet (`summable_one_div_card_pow_length`,
   `tsum_one_div_card_pow_length_le_one`), matching Mathlib's `Kraft.lean` for prefix-free codes.
2. **General $D$-ary Kraft and Kraft–McMillan equivalences**: for any finite nonempty alphabet `α`
   of cardinality $D \ge 1$, a finite multiset of lengths `ℓ : ι → ℕ` on `s : Finset ι` is realized
   by an injective prefix-free code if and only if $\sum_{a \in s} D^{-\ell(a)} \le 1$
   (`exists_isPrefixFree_iff_kraft_le_one`), and by an injective uniquely decodable code if and
   only if $\forall a \in s, 0 < \ell(a)$ and $\sum_{a \in s} D^{-\ell(a)} \le 1$
   (`exists_isUniquelyDecodable_iff_kraft_le_one`). In particular, every finite uniquely decodable
   code over an arbitrary alphabet has a length-preserving bijection to a finite prefix-free
   uniquely decodable code (`exists_isPrefixFree_with_same_lengths_of_isUniquelyDecodable`).
3. **Maximal codes, completeness, and Schützenberger's theorem**:
   - Every maximal code over any alphabet is complete (every word occurs as a contiguous factor of
     `C∗`), proved via unbordered word extensions for nontrivial alphabets and direct factor
     construction for empty/unary alphabets (`isCompleteLanguage_of_isMaximalCode`).
   - For every finite uniquely decodable code `S` over any alphabet `α`, maximality and completeness
     are equivalent (`isMaximalCode_iff_isCompleteLanguage`), and over any finite nonempty alphabet
     both are equivalent to Kraft sum equal to `1` (`isMaximalCode_iff_kraft_eq_one`).
   - For finite prefix-free codes (`[] ∉ S`), maximality as a prefix code coincides with maximality
     as a general code and with Kraft sum `1` (`isMaximalPrefixCode_iff_kraft_eq_one`), and every
     finite prefix code over a finite alphabet extends to a finite maximal prefix code
     (`exists_maximalPrefixCode_superset`).

## Main definitions

* `Cslib.Language.IsMaximalCode`: a uniquely decodable code admitting no strict uniquely decodable
  superset.
* `Cslib.Language.IsMaximalPrefixCode`: a prefix-free code (without `[]`) admitting no strict
  prefix-free superset of nonempty words.
* `Cslib.Language.IsCompleteLanguage`: every word is a contiguous factor of some word in `C∗`.

## Main results

* `Cslib.ForMathlib.InformationTheory.IsUniquelyDecodable.summable_one_div_card_pow_length`,
  `Cslib.ForMathlib.InformationTheory.IsUniquelyDecodable.tsum_one_div_card_pow_length_le_one`:
  Kraft–McMillan inequality for arbitrary uniquely decodable codes.
* `Cslib.Language.exists_isPrefixFree_iff_kraft_le_one`,
  `Cslib.Language.exists_isUniquelyDecodable_iff_kraft_le_one`: general $D$-ary Kraft and
  Kraft–McMillan characterizations.
* `Cslib.Language.exists_isPrefixFree_with_same_lengths_of_isUniquelyDecodable`: McMillan's
  length-preserving reduction from finite uniquely decodable codes to prefix codes.
* `Cslib.Language.exists_unbordered_extension`,
  `Cslib.Language.isUniquelyDecodable_insert_unbordered`: unbordered word extensions and
  code-preserving insertion of uncompletable unbordered words.
* `Cslib.Language.isCompleteLanguage_of_isMaximalCode`: every maximal code is complete.
* `Cslib.Language.sum_submonoidOfLanguage_le_inv_one_sub`,
  `Cslib.Language.factor_of_submonoid_decomp`,
  `Cslib.Language.one_le_kraft_of_isCompleteLanguage`: Kraft weight bound on `S∗` when the Kraft
  sum is `< 1`, suffix–star–prefix factor decomposition of long factors of `S∗`, and Kraft sum
  lower bound `≥ 1` for arbitrary complete finite languages.
* `Cslib.Language.isMaximalCode_iff_isCompleteLanguage`,
  `Cslib.Language.isMaximalCode_iff_kraft_eq_one`: Schützenberger's characterization of finite
  maximal codes.
* `Cslib.Language.isMaximalPrefixCode_iff_kraft_eq_one`,
  `Cslib.Language.exists_maximalPrefixCode_superset`: characterization and completion of finite
  prefix codes.

## References

* [L. G. Kraft, *A Device for Quantizing, Grouping, and Coding Amplitude-Modulated
  Pulses*][Kraft1949], 1949.
* [B. McMillan, *Two Inequalities Implied by Unique Decipherability*][McMillan1956], 1956.
* [M.-P. Schützenberger, *Une théorie algébrique du codage*][Schutzenberger1955], 1955.
* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
* [J. Berstel, D. Perrin, *Theory of Codes*][BerstelPerrin1985], 1985.
-/

public section

open scoped BigOperators

namespace Cslib.ForMathlib.InformationTheory

open _root_.InformationTheory

variable {α : Type*} [Fintype α] [Nonempty α]

private theorem IsUniquelyDecodable.finsetSum_one_div_card_pow_length_of_subtype
    {S : Set (List α)} (hS : IsUniquelyDecodable S) (F : Finset S) :
    ∑ w ∈ F, (1 / (Fintype.card α : ℝ)) ^ w.val.length ≤ 1 := by
  classical
  rw [← Finset.sum_image (s := F)
    (f := fun w : List α => (1 / (Fintype.card α : ℝ)) ^ w.length)
    (g := Subtype.val) fun _ _ _ _ => Subtype.ext]
  exact (hS.anti (Finset.coe_image (s := F) (f := Subtype.val) ▸
    Set.image_subset_iff.mpr fun (x : S) _ => x.property)).finsetSum_one_div_card_pow_length_le_one

/-- The Kraft–McMillan sum of an arbitrary (possibly infinite) uniquely decodable code is
summable. -/
theorem IsUniquelyDecodable.summable_one_div_card_pow_length
    {S : Set (List α)} (hS : IsUniquelyDecodable S) :
    Summable fun w : S => (1 / (Fintype.card α : ℝ)) ^ w.val.length :=
  summable_of_sum_le (fun _ => by positivity) (finsetSum_one_div_card_pow_length_of_subtype hS)

/-- **Kraft–McMillan inequality for arbitrary codes**: the Kraft sum of any (possibly infinite)
uniquely decodable code over a finite nonempty alphabet is at most `1`. -/
theorem IsUniquelyDecodable.tsum_one_div_card_pow_length_le_one
    {S : Set (List α)} (hS : IsUniquelyDecodable S) :
    ∑' w : S, (1 / (Fintype.card α : ℝ)) ^ w.val.length ≤ 1 :=
  (summable_one_div_card_pow_length hS).tsum_le_of_sum_le
    (finsetSum_one_div_card_pow_length_of_subtype hS)

end Cslib.ForMathlib.InformationTheory

namespace Cslib.Language

open InformationTheory

section PrefixCountingAndKraft

variable {α : Type*}

private def wordsOfLen [Fintype α] [DecidableEq α] (L : ℕ) : Finset (List α) :=
  Finset.univ.image (List.ofFn : (Fin L → α) → List α)

private theorem mem_wordsOfLen_iff [Fintype α] [DecidableEq α] {L : ℕ} {u : List α} :
    u ∈ wordsOfLen (α := α) L ↔ u.length = L := by
  simp only [wordsOfLen, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h ▸ List.length_ofFn, fun h => h ▸ ⟨fun i => u[i], List.ofFn_getElem⟩⟩

private theorem sum_kraft_wordsOfLen [Fintype α] [Nonempty α] [DecidableEq α] (k : ℕ) :
    ∑ u ∈ wordsOfLen (α := α) k, (1 / (Fintype.card α : ℝ)) ^ u.length = 1 := by
  rw [Finset.sum_congr rfl fun u hu => by rw [mem_wordsOfLen_iff.mp hu], Finset.sum_const,
    nsmul_eq_mul, wordsOfLen, Finset.card_image_of_injective _ List.ofFn_injective,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, one_div, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]

private def prefixUncovered [Fintype α] [DecidableEq α] (S : Finset (List α)) (L : ℕ) :
    Finset (List α) :=
  (wordsOfLen (α := α) L).filter fun u => ∀ w ∈ S, ¬ w <+: u

private theorem prefixUncovered_spec [Fintype α] [Nonempty α] [DecidableEq α]
    {S : Finset (List α)} {L : ℕ}
    (hpf : IsPrefixFree (S : Set (List α))) (hL : ∀ w ∈ S, w.length ≤ L) :
    ∑ u ∈ prefixUncovered S L, (1 / (Fintype.card α : ℝ)) ^ u.length +
        ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length = 1 ∧
      IsPrefixFree ((S ∪ prefixUncovered S L : Finset (List α)) : Set (List α)) := by
  let preExt (w : List α) : Finset (List α) := (wordsOfLen (α := α) (L - w.length)).image (w ++ ·)
  have hdisj : (S : Set (List α)).PairwiseDisjoint preExt :=
    fun w₁ hw₁ w₂ hw₂ hne => Finset.disjoint_left.mpr fun _ h₁ h₂ => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨_, _, h₂⟩ := Finset.mem_image.mp h₂
      exact hne ((List.prefix_or_prefix_of_prefix ⟨_, rfl⟩ ⟨_, h₂⟩).elim
        (hpf w₁ hw₁ w₂ hw₂) fun h => (hpf w₂ hw₂ w₁ hw₁ h).symm)
  have hsub : S.biUnion preExt ⊆ wordsOfLen (α := α) L := Finset.biUnion_subset.mpr fun w hw =>
    Finset.image_subset_iff.mpr fun t ht => mem_wordsOfLen_iff.mpr
      (by grind [List.length_append, mem_wordsOfLen_iff.mp ht, hL w hw])
  have hsdiff : prefixUncovered S L = wordsOfLen (α := α) L \ S.biUnion preExt := by
    ext u
    simp only [prefixUncovered, preExt, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_image, mem_wordsOfLen_iff]
    exact ⟨fun ⟨hu, hno⟩ => ⟨hu, fun ⟨w, hw, t, _, hwu⟩ => hno w hw ⟨t, hwu⟩⟩,
      fun ⟨hu, hno⟩ =>
        ⟨hu, fun w hw ⟨t, hwu⟩ => hno ⟨w, hw, t, by grind [List.length_append], hwu⟩⟩⟩
  refine ⟨?_, fun x hx y hy hp => ?_⟩
  · have hcov : ∑ u ∈ S.biUnion preExt, (1 / (Fintype.card α : ℝ)) ^ u.length =
        ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length :=
      (Finset.sum_biUnion hdisj).trans <| Finset.sum_congr rfl fun w _ => by
        rw [Finset.sum_image fun _ _ _ _ h => List.append_right_injective w h]
        simp only [List.length_append, pow_add, ← Finset.mul_sum, sum_kraft_wordsOfLen, mul_one]
    rw [← hcov, hsdiff, Finset.sum_sdiff hsub, sum_kraft_wordsOfLen]
  · rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hpf x hx y hy hp
    · exact absurd hp ((Finset.mem_filter.mp hy).2 x hx)
    · exact absurd (hp.eq_of_length (le_antisymm hp.length_le
        ((mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hx).1).symm ▸ hL y hy)) ▸ List.prefix_refl _)
        ((Finset.mem_filter.mp hx).2 y hy)
    · exact hp.eq_of_length ((mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hx).1).trans
        (mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hy).1).symm)

private theorem exists_isPrefixFree_of_kraft_real {ι : Type*} [Fintype α] [Nonempty α]
    (s : Finset ι) (ℓ : ι → ℕ)
    (hkraft : (∑ a ∈ s, (1 / (Fintype.card α : ℝ)) ^ ℓ a) ≤ 1) :
    ∃ code : ι → List α,
      Set.InjOn code (s : Set ι) ∧
      IsPrefixFree (code '' (s : Set ι)) ∧
      ∀ a ∈ s, (code a).length = ℓ a := by
  classical
  induction hn : s.card generalizing s with
  | zero =>
      exact Finset.card_eq_zero.mp hn ▸ ⟨fun _ => [], by simp, fun _ hx => by simp at hx, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s ℓ (Finset.card_pos.mp (by omega))
    set t := s.erase a
    have hat : a ∉ t := Finset.notMem_erase a s
    rw [← Finset.insert_erase ha] at hkraft ⊢
    have hlt_t : ∑ x ∈ t, (1 / (Fintype.card α : ℝ)) ^ ℓ x < 1 := by
      rw [Finset.sum_insert hat] at hkraft
      linarith [show (0 : ℝ) < (1 / (Fintype.card α : ℝ)) ^ ℓ a by positivity]
    obtain ⟨code', hinj', hpf', hlen'⟩ :=
      ih t hlt_t.le (by simp [t, Finset.card_erase_of_mem ha, hn])
    let S' : Finset (List α) := t.image code'
    obtain ⟨hcard, hTpf⟩ := prefixUncovered_spec (S := S') (L := ℓ a)
      (by simpa [S', Finset.coe_image] using hpf') fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        exact hlen' x hx ▸ hmax x (Finset.mem_of_mem_erase hx)
    obtain ⟨u, hu⟩ := Finset.nonempty_of_sum_ne_zero (show ∑ u ∈ prefixUncovered S' (ℓ a),
        (1 / (Fintype.card α : ℝ)) ^ u.length ≠ 0 by
      rw [Finset.sum_image hinj', Finset.sum_congr (s₁ := t) rfl fun x hx => by rw [hlen' x hx]]
        at hcard
      linarith)
    let code : ι → List α := Function.update code' a u
    have heqOn : Set.EqOn code code' (t : Set ι) := fun x hx =>
      Function.update_of_ne (fun h : x = a => hat (h ▸ hx)) u code'
    exact ⟨code, (Finset.coe_insert a t).symm ▸ (Set.injOn_insert hat).mpr
      ⟨hinj'.congr heqOn.symm, by
        rw [heqOn.image_eq, show code a = u from Function.update_self a u code']
        exact fun ⟨x, hx, hxu⟩ => (Finset.mem_filter.mp hu).2 u
          (Finset.mem_image.mpr ⟨x, hx, hxu⟩) (List.prefix_refl u)⟩,
      (show code '' ((insert a t : Finset ι) : Set ι) = insert u (S' : Set (List α)) by
        simp only [Finset.coe_insert, Set.image_insert_eq, code, Function.update_self,
          heqOn.image_eq, S', Finset.coe_image]) ▸
        hTpf.anti (Set.insert_subset (Finset.mem_coe.mpr (Finset.mem_union_right _ hu))
          (Finset.coe_subset.mpr Finset.subset_union_left)),
      fun x hx => (Finset.mem_insert.mp hx).elim
        (fun h => by simpa [code, h] using mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hu).1)
        fun h => heqOn h ▸ hlen' x h⟩

/-- **Integer-scaled general $D$-ary Kraft converse**: over any finite nonempty alphabet `α` of
size `D = Fintype.card α`, if `∀ a ∈ s, ℓ a ≤ L` and `∑ a ∈ s, D ^ (L - ℓ a) ≤ D ^ L`, then
there exists an injective prefix-free code on `s` achieving exact codeword lengths `ℓ`. -/
theorem exists_isPrefixFree_of_kraft_nat {ι : Type*} [Fintype α] [Nonempty α]
    (s : Finset ι) (ℓ : ι → ℕ) (L : ℕ)
    (hL : ∀ a ∈ s, ℓ a ≤ L)
    (hkraft : (∑ a ∈ s, Fintype.card α ^ (L - ℓ a)) ≤ Fintype.card α ^ L) :
    ∃ code : ι → List α,
      Set.InjOn code (s : Set ι) ∧
      IsPrefixFree (code '' (s : Set ι)) ∧
      ∀ a ∈ s, (code a).length = ℓ a := by
  have hD : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine exists_isPrefixFree_of_kraft_real s ℓ <|
    le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (Fintype.card α : ℝ) ^ L)
  rw [mul_one, Finset.mul_sum, Finset.sum_congr rfl fun a ha => by
    rw [one_div, inv_pow, ← pow_sub₀ _ hD (hL a ha), ← Nat.cast_pow],
    ← Nat.cast_sum, ← Nat.cast_pow]
  exact_mod_cast hkraft

/-- **General $D$-ary Kraft Theorem** [Kraft1949; JurgensenKonstantinidis1997]: over any finite
nonempty alphabet `α`, a finite symbol set `s` admits an injective prefix-free code of codeword
lengths `ℓ` if and only if `∑ a ∈ s, (1 / Fintype.card α : ℝ) ^ ℓ a ≤ 1`. -/
theorem exists_isPrefixFree_iff_kraft_le_one {ι : Type*} [Fintype α] [Nonempty α]
    (s : Finset ι) (ℓ : ι → ℕ) :
    (∃ code : ι → List α,
      Set.InjOn code (s : Set ι) ∧
      IsPrefixFree (code '' (s : Set ι)) ∧
      ∀ a ∈ s, (code a).length = ℓ a) ↔
      (∑ a ∈ s, (1 / (Fintype.card α : ℝ)) ^ ℓ a) ≤ 1 := by
  classical
  refine ⟨fun ⟨code, hinj, hpf, hlen⟩ => ?_, exists_isPrefixFree_of_kraft_real s ℓ⟩
  have hkraft := (show IsPrefixFree ((s.image code : Finset (List α)) : Set (List α)) by
    simpa [Finset.coe_image] using hpf).finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_image hinj] at hkraft
  exact (Finset.sum_congr rfl fun a ha => by rw [hlen a ha]).symm.trans_le hkraft

/-- **General $D$-ary Kraft–McMillan Theorem** [Kraft1949; McMillan1956;
JurgensenKonstantinidis1997]: over any finite nonempty alphabet `α`, a finite symbol set `s`
admits an injective uniquely decodable code of codeword lengths `ℓ` if and only if all target
lengths are positive (`∀ a ∈ s, 0 < ℓ a`) and `∑ a ∈ s, (1 / Fintype.card α : ℝ) ^ ℓ a ≤ 1`.

The positivity condition `∀ a ∈ s, 0 < ℓ a` is necessary for the singleton boundary `s = {a}`,
`ℓ a = 0`, where the Kraft sum is `1` and `{[]}` is prefix-free yet not uniquely decodable. -/
theorem exists_isUniquelyDecodable_iff_kraft_le_one {ι : Type*} [Fintype α] [Nonempty α]
    (s : Finset ι) (ℓ : ι → ℕ) :
    (∃ code : ι → List α,
      Set.InjOn code (s : Set ι) ∧
      IsUniquelyDecodable (code '' (s : Set ι)) ∧
      ∀ a ∈ s, (code a).length = ℓ a) ↔
      (∀ a ∈ s, 0 < ℓ a) ∧ (∑ a ∈ s, (1 / (Fintype.card α : ℝ)) ^ ℓ a) ≤ 1 := by
  classical
  constructor
  · rintro ⟨code, hinj, hud, hlen⟩
    have hkraft := (show IsUniquelyDecodable ((s.image code : Finset (List α)) : Set (List α)) by
      simpa [Finset.coe_image] using hud).finsetSum_one_div_card_pow_length_le_one
    rw [Finset.sum_image hinj] at hkraft
    exact ⟨fun a ha => hlen a ha ▸ List.length_pos_iff.mpr fun h => hud.epsilon_notMem ⟨a, ha, h⟩,
      (Finset.sum_congr rfl fun a ha => by rw [hlen a ha]).symm.trans_le hkraft⟩
  · rintro ⟨hpos, hkraft⟩
    obtain ⟨code, hinj, hpf, hlen⟩ := (exists_isPrefixFree_iff_kraft_le_one s ℓ).mpr hkraft
    exact ⟨code, hinj, hpf.isUniquelyDecodable fun ⟨a, ha, hnil⟩ =>
      Nat.ne_of_gt (hpos a ha) (by simpa [hnil] using (hlen a ha).symm), hlen⟩

/-- **McMillan's Length-Preserving Prefix Reduction** [McMillan1956; JurgensenKonstantinidis1997]:
for every finite uniquely decodable code `S` over an arbitrary alphabet `α`, there exists an
injective length-preserving re-encoding `code : List α → List α` on `S` whose image is a
prefix-free uniquely decodable code. -/
theorem exists_isPrefixFree_with_same_lengths_of_isUniquelyDecodable
    {S : Finset (List α)} (hud : IsUniquelyDecodable (S : Set (List α))) :
    ∃ code : List α → List α,
      Set.InjOn code (S : Set (List α)) ∧
      IsPrefixFree (code '' (S : Set (List α))) ∧
      IsUniquelyDecodable (code '' (S : Set (List α))) ∧
      ∀ w ∈ S, (code w).length = w.length := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨id, by simp, fun _ hx => by simp at hx, by simpa using IsUniquelyDecodable.empty,
      by simp⟩
  let used : Finset α := S.biUnion List.toFinset
  obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil w₀ fun h => hud.epsilon_notMem (h ▸ hw₀)
  have : Nonempty used := ⟨⟨a₀, Finset.mem_biUnion.mpr ⟨w₀, hw₀, List.mem_toFinset.mpr ha₀⟩⟩⟩
  let toUsed : List α → List used :=
    List.map fun a => if h : a ∈ used then ⟨a, h⟩ else Classical.arbitrary used
  have hmap_mem : ∀ w ∈ S, (toUsed w).map Subtype.val = w := fun w hw =>
    List.map_map.trans <| (List.map_congr_left fun a ha => by
      have hau : a ∈ used := Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr ha⟩
      simp [hau]).trans (List.map_id w)
  have hemb_inj : Function.Injective (List.map (Subtype.val : used → α)) :=
    List.map_injective_iff.mpr Subtype.val_injective
  have hud' : IsUniquelyDecodable (toUsed '' (S : Set (List α))) := fun L₁ L₂ h₁ h₂ hflat =>
    have hmem {L : List (List used)} (hL : ∀ u ∈ L, u ∈ toUsed '' (S : Set (List α))) :
        ∀ w ∈ L.map (List.map Subtype.val), w ∈ (S : Set (List α)) := fun _ hw =>
      (List.mem_map.mp hw).elim fun _ ⟨hu, h⟩ =>
        (hL _ hu).elim fun v ⟨hv, hv'⟩ =>
          h ▸ (congrArg (List.map Subtype.val) hv' ▸ hmap_mem v hv).symm ▸ hv
    List.map_injective_iff.mpr hemb_inj <| hud _ _ (hmem h₁) (hmem h₂)
      (by rw [← List.map_flatten, hflat, List.map_flatten])
  obtain ⟨code₀, hinj₀, hpf₀, hlen₀⟩ :=
    (exists_isPrefixFree_iff_kraft_le_one (α := used) S List.length).mpr
      ((exists_isUniquelyDecodable_iff_kraft_le_one (α := used) S List.length).mp
        ⟨toUsed, fun x hx y hy h => by rw [← hmap_mem x hx, ← hmap_mem y hy, h], hud',
          fun _ _ => List.length_map _⟩).2
  let code : List α → List α := fun w => (code₀ w).map Subtype.val
  have hpf : IsPrefixFree (code '' (S : Set (List α))) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
    exact congrArg (List.map Subtype.val) <| hpf₀ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ <|
      (hemb_inj (show ((code₀ y).take (code₀ x).length).map Subtype.val =
          (code₀ x).map Subtype.val by
        rw [List.map_take,
          ← show (code₀ x).map Subtype.val ++ t = (code₀ y).map Subtype.val from ht,
          ← List.length_map (f := Subtype.val), List.take_left])) ▸
        List.take_prefix _ _
  exact ⟨code, fun x hx y hy h => hinj₀ hx hy (hemb_inj h), hpf,
    hpf.isUniquelyDecodable fun ⟨w, hw, hnil⟩ => hud.epsilon_notMem
      ((List.eq_nil_of_length_eq_zero <|
        (hlen₀ w hw).symm.trans ((List.length_map _).symm.trans (congrArg List.length hnil))) ▸ hw),
    fun w hw => (List.length_map _).trans (hlen₀ w hw)⟩

end PrefixCountingAndKraft

section MaximalAndCompleteCodes

variable {α : Type*}

/-- A uniquely decodable code `C` is *maximal* if no word outside `C` can be added while
preserving unique decodability [JurgensenKonstantinidis1997; BerstelPerrin1985]. -/
@[expose] def IsMaximalCode (C : Set (List α)) : Prop :=
  IsUniquelyDecodable C ∧ ∀ w ∉ C, ¬ IsUniquelyDecodable (insert w C)

/-- A prefix-free code `C` (not containing `[]`) is *maximal as a prefix code* if no nonempty word
outside `C` can be added while preserving prefix-freeness. -/
@[expose] def IsMaximalPrefixCode (C : Set (List α)) : Prop :=
  IsPrefixFree C ∧ [] ∉ C ∧ ∀ w ∉ C, w ≠ [] → ¬ IsPrefixFree (insert w C)

/-- A set of words `C` is *complete* (dense in `List α` under the factor order) if every word is a
contiguous factor of some word in `submonoidOfLanguage C` (equivalently `C∗`)
[JurgensenKonstantinidis1997; BerstelPerrin1985]. -/
@[expose] def IsCompleteLanguage (C : Set (List α)) : Prop :=
  ∀ z : List α, ∃ y : List α, FreeMonoid.ofList y ∈ submonoidOfLanguage C ∧ z <:+: y

private theorem isMaximalCode_of_kraft_eq_one [Fintype α] [Nonempty α] {S : Finset (List α)}
    (hud : IsUniquelyDecodable (S : Set (List α)))
    (hkraft : ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length = 1) :
    IsMaximalCode (S : Set (List α)) := by
  classical
  refine ⟨hud, fun w hw hins => ?_⟩
  have hle := (show IsUniquelyDecodable ((insert w S : Finset (List α)) : Set (List α)) by
    simpa [Finset.coe_insert] using hins).finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_insert hw, hkraft] at hle
  linarith [show (0 : ℝ) < (1 / (Fintype.card α : ℝ)) ^ w.length by positivity]

/-- **Unbordered word extension** [BerstelPerrin1985]: over any alphabet with at least two
distinct letters, every word `z` is a contiguous factor of a nonempty unbordered word `u` (one
having no nonempty proper prefix that is also a suffix). -/
theorem exists_unbordered_extension [Nontrivial α] (z : List α) :
    ∃ u : List α, u ≠ [] ∧ z <:+: u ∧
      ∀ p : List α, p ≠ [] → p.length < u.length → p <+: u → ¬ p <:+ u := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let k := z.length + 1
  let u := List.replicate k a ++ List.replicate 1 b ++ z ++ List.replicate k b
  have hulen : u.length = 3 * k := by grind [List.length_append, List.length_replicate]
  refine ⟨u, List.ne_nil_of_length_pos (by omega),
    ⟨List.replicate k a ++ List.replicate 1 b, List.replicate k b, rfl⟩,
    fun p hpne hplt ⟨suf, hsuf⟩ ⟨pre, hpre⟩ => ?_⟩
  have hprelen : pre.length + p.length = 3 * k := by grind [List.length_append]
  let i := if pre.length ≤ k then k - pre.length
    else if pre.length ≤ 2 * k then 2 * k - pre.length else 0
  have hi : i < p.length ∧ i < k ∧ (pre.length + i = k ∨ 2 * k ≤ pre.length + i) := by
    grind [List.length_pos_iff.mpr hpne]
  have hper : u[i]? = u[pre.length + i]? :=
    calc u[i]? = p[i]? := by rw [← hsuf, List.getElem?_append_left hi.1]
      _ = u[pre.length + i]? := by
        rw [← hpre, List.getElem?_append_right (Nat.le_add_right pre.length i),
          Nat.add_sub_cancel_left]
  simp only [u, List.getElem?_append, List.length_append, List.length_replicate,
    List.getElem?_replicate] at hper
  split_ifs at hper <;> first | exact hab (Option.some.inj hper) | omega

/-- **Unbordered word insertion preserves unique decodability** [BerstelPerrin1985]: if `C` is
uniquely decodable and `u` is an unbordered word that does not occur as a contiguous factor of
any word in `submonoidOfLanguage C`, then `insert u C` is uniquely decodable. -/
theorem isUniquelyDecodable_insert_unbordered {C : Set (List α)}
    (hC : IsUniquelyDecodable C) {u : List α}
    (hu_not_factor : ∀ y, FreeMonoid.ofList y ∈ submonoidOfLanguage C → ¬ u <:+: y)
    (hu_unbordered : ∀ p : List α, p ≠ [] → p.length < u.length → p <+: u → ¬ p <:+ u) :
    IsUniquelyDecodable (insert u C) := by
  classical
  have hsub {L : List (List α)} (hL : ∀ w ∈ L, w ∈ insert u C) (hu : u ∉ L) :
      ∀ w ∈ L, w ∈ C := fun w hw => (hL w hw).resolve_left fun h => hu (h ▸ hw)
  have hnot_only {X Y : List (List α)} (hY : ∀ w ∈ Y, w ∈ insert u C)
      (huX : u ∈ X) (huY : u ∉ Y) (hEq : X.flatten = Y.flatten) : False :=
    let ⟨A, R, hX⟩ := List.append_of_mem huX
    hu_not_factor Y.flatten (mem_submonoidOfLanguage_iff.mpr ⟨Y, rfl, hsub hY huY⟩)
      ⟨A.flatten, R.flatten, by simpa [hX, List.append_assoc] using hEq⟩
  have hno_lt (X Y P Q : List (List α)) (hYC : ∀ w ∈ Y, w ∈ C)
      (hEq : X.flatten ++ (u ++ P.flatten) = Y.flatten ++ (u ++ Q.flatten))
      (hlt : X.flatten.length < Y.flatten.length) : False := by
    obtain ⟨t, hYeq, hut⟩ := (List.append_eq_append_iff.mp hEq).resolve_right
      fun ⟨_, h, _⟩ => by grind [List.length_append]
    have hnfY := hu_not_factor Y.flatten (mem_submonoidOfLanguage_iff.mpr ⟨Y, rfl, hYC⟩)
    rcases List.append_eq_append_iff.mp hut with ⟨s, rfl, _⟩ | ⟨_ | ⟨c, cs⟩, hp, hpu⟩
    · exact hnfY ⟨X.flatten, s, by simp [hYeq, List.append_assoc]⟩
    · exact hnfY ⟨X.flatten, [], by simp [hYeq, hp]⟩
    · obtain ⟨q, hq, _⟩ := (List.append_eq_append_iff.mp hpu).resolve_left
        fun ⟨_, h, _⟩ => by grind [List.length_append]
      exact hu_unbordered (c :: cs) (List.cons_ne_nil _ _) (by grind [List.length_append])
        ⟨q, hq.symm⟩ ⟨t, hp.symm⟩
  have hsplit {L : List (List α)} (hL : ∀ w ∈ L, w ∈ insert u C) (hu : u ∈ L) :
      ∃ A R, L = A ++ u :: R ∧ ∀ w ∈ A, w ∈ C :=
    let ⟨A, _, R, hL', hu', hA⟩ := List.exists_eq_append_cons_of_exists_mem ⟨u, hu, rfl⟩
    ⟨A, R, hu' ▸ hL',
      fun w hw => (hL w (hL' ▸ List.mem_append_left _ hw)).resolve_left (hA w hw ∘ Eq.symm)⟩
  intro L₁ L₂ h₁ h₂ hflat
  induction hn : L₁.length using Nat.strong_induction_on generalizing L₁ L₂ with
  | ind n ih =>
    by_cases hu₁ : u ∈ L₁ <;> by_cases hu₂ : u ∈ L₂
    · obtain ⟨A₁, R₁, rfl, hA₁C⟩ := hsplit h₁ hu₁
      obtain ⟨A₂, R₂, rfl, hA₂C⟩ := hsplit h₂ hu₂
      have hflat' : A₁.flatten ++ (u ++ R₁.flatten) = A₂.flatten ++ (u ++ R₂.flatten) := by
        simpa [List.append_assoc] using hflat
      rcases List.append_inj hflat' (le_antisymm (not_lt.mp (hno_lt A₂ A₁ R₂ R₁ hA₁C hflat'.symm))
          (not_lt.mp (hno_lt A₁ A₂ R₁ R₂ hA₂C hflat'))) with ⟨hAflat, huR⟩
      rw [hC A₁ A₂ hA₁C hA₂C hAflat,
        ih R₁.length (by grind [List.length_append]) R₁ R₂
          (fun w hw => h₁ w (by simp [hw])) (fun w hw => h₂ w (by simp [hw]))
          (List.append_cancel_left huR) rfl]
    · exact (hnot_only h₂ hu₁ hu₂ hflat).elim
    · exact (hnot_only h₁ hu₂ hu₁ hflat.symm).elim
    · exact hC L₁ L₂ (hsub h₁ hu₁) (hsub h₂ hu₂) hflat

/-- Every maximal code is complete
[Schutzenberger1955; BerstelPerrin1985; JurgensenKonstantinidis1997]. -/
theorem isCompleteLanguage_of_isMaximalCode {C : Set (List α)}
    (hmax : IsMaximalCode C) : IsCompleteLanguage C := by
  by_cases hnt : Nontrivial α
  · intro z
    by_contra hnot
    push Not at hnot
    obtain ⟨u, _, hzinf, hunb⟩ := exists_unbordered_extension (α := α) z
    have hnf : ∀ y, FreeMonoid.ofList y ∈ submonoidOfLanguage C → ¬ u <:+: y :=
      fun y hy hinf => hnot y hy (hzinf.trans hinf)
    exact hmax.2 u (fun h => hnf u (ofList_mem_submonoidOfLanguage h) (List.infix_refl u))
      (isUniquelyDecodable_insert_unbordered hmax.1 hnf hunb)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    by_cases hne : Nonempty α
    · obtain ⟨c, hcC⟩ : C.Nonempty := Set.ne_empty_iff_nonempty.mp fun h =>
        hmax.2 [hne.some] (h ▸ Set.notMem_empty _)
          (by simpa [h] using IsUniquelyDecodable.singleton (List.cons_ne_nil hne.some []))
      intro z
      let y : List α := (List.replicate z.length c).flatten
      have htake : y.take z.length = z := List.ext_getElem
        (List.length_take_of_le (by
          simpa [y, List.length_flatten, List.map_replicate] using Nat.le_mul_of_pos_right z.length
            (List.length_pos_iff.mpr fun h => hmax.1.epsilon_notMem (h ▸ hcC))))
        fun _ _ _ => Subsingleton.elim _ _
      exact ⟨y, mem_submonoidOfLanguage_iff.mpr
        ⟨List.replicate z.length c, rfl, fun _ hw => List.eq_of_mem_replicate hw ▸ hcC⟩,
        [], y.drop z.length, by simpa [htake] using List.take_append_drop z.length y⟩
    · exact fun
        | [] => ⟨[], Submonoid.one_mem _, List.infix_refl []⟩
        | a :: _ => (hne ⟨a⟩).elim

private theorem prefix_flatten_eq_append {S : Set (List α)} :
    ∀ (L : List (List α)), (∀ c ∈ L, c ∈ S) →
      ∀ (z v : List α), z ++ v = L.flatten →
        ∃ (x t : List α), FreeMonoid.ofList x ∈ submonoidOfLanguage S ∧
          (t = [] ∨ ∃ c ∈ S, t <+: c) ∧ z = x ++ t
  | [], _, z, _, h => ⟨[], [], Submonoid.one_mem _, Or.inl rfl, (List.append_eq_nil_iff.mp h).1⟩
  | c :: cs, hL, z, v, h => by
    rcases List.append_eq_append_iff.mp (List.flatten_cons ▸ h) with ⟨r, hc, _⟩ | ⟨r, rfl, hv⟩
    · exact ⟨[], z, Submonoid.one_mem _, Or.inr ⟨c, hL c List.mem_cons_self, ⟨r, hc.symm⟩⟩, rfl⟩
    · obtain ⟨x, t, hx, ht, rfl⟩ :=
        prefix_flatten_eq_append cs (fun d hd => hL d (List.mem_cons_of_mem c hd)) r v hv.symm
      exact ⟨c ++ x, t, FreeMonoid.ofList_append c x ▸
        Submonoid.mul_mem _ (ofList_mem_submonoidOfLanguage (hL c List.mem_cons_self)) hx,
        ht, (List.append_assoc c x t).symm⟩

/-- Any contiguous factor `z` of a word in `submonoidOfLanguage S` of length at least the maximum
word length of `S` decomposes as `s ++ x ++ t` with `s` a suffix of a word in `S` (or `[]`),
`x ∈ submonoidOfLanguage S`, and `t` a prefix of a word in `S` (or `[]`). -/
theorem factor_of_submonoid_decomp {S : Finset (List α)} {z y : List α}
    (hy : FreeMonoid.ofList y ∈ submonoidOfLanguage (S : Set (List α)))
    (hinf : z <:+: y) (hlen : S.sup List.length ≤ z.length) :
    ∃ s x t : List α,
      (s = [] ∨ ∃ c ∈ S, s <:+ c) ∧
      FreeMonoid.ofList x ∈ submonoidOfLanguage (S : Set (List α)) ∧
      (t = [] ∨ ∃ c ∈ S, t <+: c) ∧
      z = s ++ x ++ t := by
  obtain ⟨L, hLflat, hLS⟩ := mem_submonoidOfLanguage_iff.mp hy
  obtain ⟨u, v, huv⟩ := hinf
  have huv' : u ++ (z ++ v) = L.flatten := List.append_assoc u z v ▸ huv.trans hLflat
  clear hLflat huv hy
  induction L generalizing u with
  | nil =>
    exact ⟨[], [], [], Or.inl rfl, Submonoid.one_mem _, Or.inl rfl,
      List.eq_nil_of_length_eq_zero (by grind [List.length_append, List.flatten_nil])⟩
  | cons c cs ih =>
    rcases List.append_eq_append_iff.mp (List.flatten_cons ▸ huv') with
      ⟨s, hc, hzv⟩ | ⟨r, _, hrflat⟩
    · rcases List.append_eq_append_iff.mp hzv with ⟨r, hs, _⟩ | ⟨z', rfl, hz'v⟩
      · have hcle := Finset.le_sup (f := List.length) (hLS c List.mem_cons_self)
        exact ⟨s, [], [], Or.inr ⟨c, hLS c List.mem_cons_self, ⟨u, hc.symm⟩⟩,
          Submonoid.one_mem _, Or.inl rfl,
          by simpa [List.eq_nil_of_length_eq_zero (show r.length = 0 by grind [List.length_append])]
            using hs.symm⟩
      · obtain ⟨x, t, hx, ht, rfl⟩ := prefix_flatten_eq_append cs
          (fun d hd => hLS d (List.mem_cons_of_mem c hd)) z' v hz'v.symm
        exact ⟨s, x, t, Or.inr ⟨c, hLS c List.mem_cons_self, ⟨u, hc.symm⟩⟩, hx, ht,
          (List.append_assoc s x t).symm⟩
    · exact ih (fun d hd => hLS d (List.mem_cons_of_mem c hd)) r hrflat.symm

/-- **Bernoulli weight bound on `S∗`** [BerstelPerrin1985]: when a finite language `S` over a
finite nonempty alphabet `α` has Kraft sum `p < 1`, the total Kraft weight of any finite subset `W`
of `submonoidOfLanguage S` is at most `(1 - p)⁻¹`. -/
theorem sum_submonoidOfLanguage_le_inv_one_sub [Fintype α] [Nonempty α]
    {S : Finset (List α)}
    (hlt : ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length < 1)
    {W : Finset (List α)}
    (hW : ∀ x ∈ W, FreeMonoid.ofList x ∈ submonoidOfLanguage (S : Set (List α))) :
    ∑ x ∈ W, (1 / (Fintype.card α : ℝ)) ^ x.length ≤
      1 / (1 - ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length) := by
  classical
  let f : List α → ℝ := fun x => (1 / (Fintype.card α : ℝ)) ^ x.length
  let F : Finset (List α) :=
    ((Finset.range (W.sup List.length + 1)).biUnion (wordsOfLen (α := α))).filter fun x =>
      FreeMonoid.ofList x ∈ submonoidOfLanguage (S : Set (List α))
  have hmemF {x : List α} : x ∈ F ↔ x.length ≤ W.sup List.length ∧
      FreeMonoid.ofList x ∈ submonoidOfLanguage (S : Set (List α)) := by
    simp [F, mem_wordsOfLen_iff]
  have hFsub : F ⊆ {[]} ∪ (S ×ˢ F).image fun p => p.1 ++ p.2 := fun x hx => by
    obtain ⟨hxlen, hxM⟩ := hmemF.mp hx
    obtain ⟨_ | ⟨c, cs⟩, hLflat, hLS⟩ := mem_submonoidOfLanguage_iff.mp hxM
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hLflat)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c, cs.flatten),
        Finset.mk_mem_product (hLS c List.mem_cons_self)
          (hmemF.mpr ⟨by grind [List.flatten_cons, List.length_append],
            mem_submonoidOfLanguage_iff.mpr
              ⟨cs, rfl, fun d hd => hLS d (List.mem_cons_of_mem c hd)⟩⟩),
        hLflat.symm⟩)
  have hF_le : ∑ x ∈ F, f x ≤ 1 + (∑ w ∈ S, f w) * (∑ y ∈ F, f y) := calc
    ∑ x ∈ F, f x ≤ ∑ x ∈ {[]}, f x + ∑ x ∈ (S ×ˢ F).image fun p => p.1 ++ p.2, f x :=
      (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity).trans
        (Finset.sum_union_le_of_nonneg fun _ _ => by positivity)
    _ ≤ 1 + ∑ p ∈ S ×ˢ F, f (p.1 ++ p.2) := by
      rw [Finset.sum_singleton, show f [] = 1 by simp [f]]
      exact add_le_add le_rfl (Finset.sum_image_le_of_nonneg fun _ _ => by positivity)
    _ = 1 + (∑ w ∈ S, f w) * (∑ y ∈ F, f y) := by
      simp only [f, Finset.sum_product, List.length_append, pow_add, ← Finset.mul_sum,
        ← Finset.sum_mul]
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => hmemF.mpr ⟨Finset.le_sup hx, hW x hx⟩) fun _ _ _ => by positivity).trans
      ((le_div_iff₀ (by linarith)).mpr (by
        linarith [sub_mul (1 : ℝ) (∑ w ∈ S, f w) (∑ x ∈ F, f x)]))

/-- Any complete finite language over a finite nonempty alphabet has Kraft sum at least `1`
(hence equal to `1` when uniquely decodable) [Schutzenberger1955; BerstelPerrin1985]. -/
theorem one_le_kraft_of_isCompleteLanguage [Fintype α] [Nonempty α] {S : Finset (List α)}
    (hcomp : IsCompleteLanguage (S : Set (List α))) :
    1 ≤ ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length := by
  classical
  by_contra hnot
  push Not at hnot
  let f : List α → ℝ := fun x => (1 / (Fintype.card α : ℝ)) ^ x.length
  let P : Finset (List α) := insert [] (S.biUnion fun c => c.inits.toFinset)
  let Q : Finset (List α) := insert [] (S.biUnion fun c => c.tails.toFinset)
  set M : ℕ := S.sup List.length
  obtain ⟨K, hKR⟩ := exists_nat_gt ((∑ s ∈ Q, f s) * (1 / (1 - ∑ w ∈ S, f w)) * (∑ t ∈ P, f t))
  let W : Finset (List α) :=
    ((Finset.range (M + K)).biUnion (wordsOfLen (α := α))).filter fun x =>
      FreeMonoid.ofList x ∈ submonoidOfLanguage (S : Set (List α))
  let band : Finset (List α) := (Finset.Ico M (M + K)).biUnion (wordsOfLen (α := α))
  have hband_sub : band ⊆ (Q ×ˢ (W ×ˢ P)).image fun p => p.1 ++ p.2.1 ++ p.2.2 := fun z hz => by
    obtain ⟨m, hm, hzm⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨y, hyM, hinf⟩ := hcomp z
    obtain ⟨s, x, t, hs, hxM, ht, rfl⟩ := factor_of_submonoid_decomp hyM hinf
      (by grind [Finset.mem_Ico.mp hm, mem_wordsOfLen_iff.mp hzm])
    exact Finset.mem_image.mpr ⟨(s, x, t), Finset.mk_mem_product
      (by simpa [Q, List.mem_tails] using hs) (Finset.mk_mem_product
        (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x.length, Finset.mem_range.mpr
          (by grind [Finset.mem_Ico.mp hm, mem_wordsOfLen_iff.mp hzm, List.length_append]),
          mem_wordsOfLen_iff.mpr rfl⟩, hxM⟩)
        (by simpa [P, List.mem_inits] using ht)), rfl⟩
  refine not_lt.mpr ?_ hKR
  calc
    (K : ℝ) = ∑ z ∈ band, f z := by
      rw [Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h₁ h₂ =>
          hne ((mem_wordsOfLen_iff.mp h₁).symm.trans (mem_wordsOfLen_iff.mp h₂)),
        Finset.sum_congr rfl fun m _ => sum_kraft_wordsOfLen (α := α) m]
      simp [Nat.card_Ico]
    _ ≤ ∑ p ∈ Q ×ˢ (W ×ˢ P), f (p.1 ++ p.2.1 ++ p.2.2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hband_sub fun _ _ _ => by positivity).trans
        (Finset.sum_image_le_of_nonneg fun _ _ => by positivity)
    _ = (∑ s ∈ Q, f s) * (∑ x ∈ W, f x) * (∑ t ∈ P, f t) := by
      simp only [f, Finset.sum_product, List.length_append, pow_add, ← Finset.mul_sum,
        ← Finset.sum_mul]
    _ ≤ (∑ s ∈ Q, f s) * (1 / (1 - ∑ w ∈ S, f w)) * (∑ t ∈ P, f t) := by
      gcongr
      exact sum_submonoidOfLanguage_le_inv_one_sub hnot fun _ hx => (Finset.mem_filter.mp hx).2

/-- **Schützenberger's Finite Maximal Code Theorem (Kraft sum characterization)**
[Schutzenberger1955; BerstelPerrin1985; JurgensenKonstantinidis1997]: a finite uniquely decodable
code `S` over a finite nonempty alphabet `α` is maximal if and only if its Kraft–McMillan sum
equals `1`. -/
theorem isMaximalCode_iff_kraft_eq_one [Fintype α] [Nonempty α] {S : Finset (List α)}
    (hud : IsUniquelyDecodable (S : Set (List α))) :
    IsMaximalCode (S : Set (List α)) ↔
      ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length = 1 :=
  ⟨fun hmax => le_antisymm hud.finsetSum_one_div_card_pow_length_le_one
    (one_le_kraft_of_isCompleteLanguage (isCompleteLanguage_of_isMaximalCode hmax)),
   isMaximalCode_of_kraft_eq_one hud⟩

/-- **Schützenberger's Finite Maximal Code Theorem (completeness characterization)**
[Schutzenberger1955; BerstelPerrin1985; JurgensenKonstantinidis1997]: a finite uniquely decodable
code `S` over any alphabet `α` is maximal if and only if it is complete. -/
theorem isMaximalCode_iff_isCompleteLanguage {S : Finset (List α)}
    (hud : IsUniquelyDecodable (S : Set (List α))) :
    IsMaximalCode (S : Set (List α)) ↔ IsCompleteLanguage (S : Set (List α)) := by
  classical
  refine ⟨isCompleteLanguage_of_isMaximalCode, fun hcomp => ?_⟩
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨hud, fun
      | [], _, hins => hins.epsilon_notMem (Set.mem_insert _ _)
      | a :: _, _, _ => isEmptyElim a⟩
  · rcases finite_or_infinite α with _ | _
    · have := Fintype.ofFinite α
      exact (isMaximalCode_iff_kraft_eq_one hud).mpr
        (le_antisymm hud.finsetSum_one_div_card_pow_length_le_one
          (one_le_kraft_of_isCompleteLanguage hcomp))
    · obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (S.biUnion List.toFinset)
      obtain ⟨_, hyM, u, v, huv⟩ := hcomp [a]
      obtain ⟨L, hLflat, hLS⟩ := mem_submonoidOfLanguage_iff.mp hyM
      obtain ⟨w, hwL, haw⟩ := List.mem_flatten.mp (show a ∈ L.flatten by
        rw [← hLflat, ← huv]
        simp)
      exact absurd (Finset.mem_biUnion.mpr ⟨w, hLS w hwL, List.mem_toFinset.mpr haw⟩) ha

/-- Characterization of maximal finite prefix codes: for a finite prefix-free code `S` (`[] ∉ S`)
over a finite nonempty alphabet, maximality as a prefix code is equivalent to Kraft sum `1` (and
therefore to maximality among all uniquely decodable codes). -/
theorem isMaximalPrefixCode_iff_kraft_eq_one [Fintype α] [Nonempty α] {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) (hε : [] ∉ S) :
    IsMaximalPrefixCode (S : Set (List α)) ↔
      ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length = 1 := by
  classical
  have hud : IsUniquelyDecodable (S : Set (List α)) := hpf.isUniquelyDecodable hε
  refine ⟨fun hmax => ?_, fun hkraft =>
    ⟨hpf, hε, fun w hw hwne hins => (isMaximalCode_of_kraft_eq_one hud hkraft).2 w hw
      (hins.isUniquelyDecodable fun | Or.inl h => hwne h.symm | Or.inr h => hε h)⟩⟩
  let L : ℕ := max 1 (S.sup List.length)
  obtain ⟨hcard, hTpf⟩ :=
    prefixUncovered_spec (L := L) hpf fun _ hw => (Finset.le_sup hw).trans (le_max_right _ _)
  have hempty : prefixUncovered S L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
    hmax.2.2 u (fun h => (Finset.mem_filter.mp hu).2 u h (List.prefix_refl u))
      (List.ne_nil_of_length_pos (mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hu).1 ▸ by omega))
      (hTpf.anti (Set.insert_subset (Finset.mem_coe.mpr (Finset.mem_union_right _ hu))
        (Finset.coe_subset.mpr Finset.subset_union_left)))
  simpa [hempty] using hcard

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A prefix code which is a maximal code is a
maximal prefix code. -/
theorem IsMaximalCode.isMaximalPrefixCode_of_isPrefixFree {C : Set (List α)}
    (h : IsMaximalCode C) (hp : IsPrefixFree C) : IsMaximalPrefixCode C :=
  ⟨hp, h.1.epsilon_notMem, fun w hw hw0 hpf =>
    h.2 w hw (hpf.isUniquelyDecodable (by
      rintro (h0 | h0)
      exacts [hw0 h0.symm, h.1.epsilon_notMem h0]))⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.1(c)]** for finite languages, over any alphabet: a
finite language is a maximal prefix code if and only if it is a prefix code and a maximal code.
(The source states this for thin languages over an alphabet with at least two letters.) -/
theorem isMaximalPrefixCode_iff_isPrefixFree_and_isMaximalCode {S : Finset (List α)} :
    IsMaximalPrefixCode (S : Set (List α)) ↔
      IsPrefixFree (S : Set (List α)) ∧ IsMaximalCode (S : Set (List α)) := by
  classical
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => h.2.isMaximalPrefixCode_of_isPrefixFree h.1⟩
  have hud := h.1.isUniquelyDecodable h.2.1
  rcases isEmpty_or_nonempty α with _ | _
  · exact (isMaximalCode_iff_isCompleteLanguage hud).mpr fun
      | [] => ⟨[], Submonoid.one_mem _, List.infix_refl []⟩
      | a :: _ => isEmptyElim a
  rcases finite_or_infinite α with _ | _
  · have := Fintype.ofFinite α
    exact (isMaximalCode_iff_kraft_eq_one hud).mpr
      ((isMaximalPrefixCode_iff_kraft_eq_one h.1 h.2.1).mp h)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (S.biUnion List.toFinset)
  have hfresh {x : List α} (hx : x ∈ S) : a ∉ x := fun hax =>
    ha (Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr hax⟩)
  refine (h.2.2 [a] (fun hS => hfresh hS (List.mem_singleton_self a)) (List.cons_ne_nil _ _)
    ?_).elim
  rintro x (rfl | hx) y (rfl | hy) hxy
  · rfl
  · exact (hfresh hy (hxy.subset (List.mem_singleton_self a))).elim
  · rcases List.prefix_cons_iff.mp hxy with rfl | ⟨t, rfl, -⟩
    · exact (h.2.1 hx).elim
    · exact (hfresh hx List.mem_cons_self).elim
  · exact h.1 x hx y hy hxy

/-- Every finite prefix-free code (`[] ∉ S`) over a finite alphabet extends to a finite maximal
prefix code (and hence a finite maximal uniquely decodable code). -/
theorem exists_maximalPrefixCode_superset [Finite α] {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) (hε : [] ∉ S) :
    ∃ T : Finset (List α),
      S ⊆ T ∧ IsMaximalPrefixCode (T : Set (List α)) ∧ IsMaximalCode (T : Set (List α)) := by
  classical
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨S, Finset.Subset.rfl,
      ⟨hpf, hε, fun | [], _, h, _ => h rfl | a :: _, _, _, _ => isEmptyElim a⟩,
      ⟨hpf.isUniquelyDecodable hε, fun
        | [], _, h => h.epsilon_notMem (Set.mem_insert _ _)
        | a :: _, _, _ => isEmptyElim a⟩⟩
  have := Fintype.ofFinite α
  let L : ℕ := max 1 (S.sup List.length)
  obtain ⟨hcard, hTpf⟩ :=
    prefixUncovered_spec (L := L) hpf fun _ hw => (Finset.le_sup hw).trans (le_max_right _ _)
  let T : Finset (List α) := S ∪ prefixUncovered S L
  have hTε : [] ∉ T := fun h => (Finset.mem_union.mp h).elim hε fun hE => by
    grind [mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hE).1]
  have hkraft : ∑ w ∈ T, (1 / (Fintype.card α : ℝ)) ^ w.length = 1 := by
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun w hw (hE : w ∈ prefixUncovered S L) =>
        (Finset.mem_filter.mp hE).2 w hw (List.prefix_refl w)), add_comm]
    exact hcard
  exact ⟨T, Finset.subset_union_left, (isMaximalPrefixCode_iff_kraft_eq_one hTpf hTε).mpr hkraft,
    isMaximalCode_of_kraft_eq_one (hTpf.isUniquelyDecodable hTε) hkraft⟩

/-! ### Checked boundary and maximality witnesses -/

-- Maximal binary prefix code `{0, 10, 11}`: Kraft sum is `1/2 + 1/4 + 1/4 = 1`.
private example :
    IsMaximalCode (({[false], [true, false], [true, true]} : Finset (List Bool)) :
      Set (List Bool)) :=
  isMaximalCode_of_kraft_eq_one (IsPrefixFree.isUniquelyDecodable (by decide) (by decide))
    (by norm_num [Finset.sum_insert, Finset.sum_singleton])

-- Non-maximal binary prefix code `{0, 10}`: Kraft sum is `3/4 < 1`.
private example :
    ¬ IsMaximalCode (({[false], [true, false]} : Finset (List Bool)) : Set (List Bool)) := by
  rw [isMaximalCode_iff_kraft_eq_one (IsPrefixFree.isUniquelyDecodable (by decide) (by decide))]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

-- Boundary check: `{[]}` is realizable by `IsPrefixFree` with length `0` (Kraft sum `1`),
-- but NOT by `IsUniquelyDecodable` because `0 < ℓ a` fails.
private example :
    (∃ code : Unit → List Bool,
      Set.InjOn code (Finset.univ : Finset Unit) ∧
      IsPrefixFree (code '' (Finset.univ : Finset Unit)) ∧
      ∀ a ∈ (Finset.univ : Finset Unit), (code a).length = 0) ∧
    ¬ (∃ code : Unit → List Bool,
      Set.InjOn code (Finset.univ : Finset Unit) ∧
      IsUniquelyDecodable (code '' (Finset.univ : Finset Unit)) ∧
      ∀ a ∈ (Finset.univ : Finset Unit), (code a).length = 0) := by
  rw [exists_isPrefixFree_iff_kraft_le_one, exists_isUniquelyDecodable_iff_kraft_le_one]
  norm_num

end MaximalAndCompleteCodes

end Cslib.Language
