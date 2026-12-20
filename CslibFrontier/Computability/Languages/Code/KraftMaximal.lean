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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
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
  let T : Finset (List α) := F.image Subtype.val
  have hTS : (T : Set (List α)) ⊆ S := by
    intro w hw
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨x, _, rfl⟩
    exact x.property
  calc
    ∑ w ∈ F, (1 / (Fintype.card α : ℝ)) ^ w.val.length =
        ∑ w ∈ T, (1 / (Fintype.card α : ℝ)) ^ w.length := by
      simp [T]
    _ ≤ 1 := (hS.anti hTS).finsetSum_one_div_card_pow_length_le_one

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
  constructor
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · intro hlen
    refine ⟨fun i => u[i.val]'(by omega), ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i hi₁ hi₂
    simp

private theorem card_wordsOfLen [Fintype α] [DecidableEq α] (L : ℕ) :
    (wordsOfLen (α := α) L).card = Fintype.card α ^ L := by
  rw [wordsOfLen, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

private theorem card_filter_prefix_wordsOfLen [Fintype α] [DecidableEq α]
    {L : ℕ} {w : List α} (hw : w.length ≤ L) :
    ((wordsOfLen (α := α) L).filter fun u => w <+: u).card =
      Fintype.card α ^ (L - w.length) := by
  have heq :
      (wordsOfLen (α := α) L).filter (fun u => w <+: u) =
        (wordsOfLen (α := α) (L - w.length)).image (w ++ ·) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, mem_wordsOfLen_iff]
    constructor
    · rintro ⟨hulen, ⟨t, rfl⟩⟩
      refine ⟨t, ?_, rfl⟩
      simp only [List.length_append] at hulen
      omega
    · rintro ⟨t, htlen, rfl⟩
      refine ⟨?_, List.prefix_append w t⟩
      simp only [List.length_append, htlen]
      omega
  rw [heq, Finset.card_image_of_injective _ (List.append_right_injective w), card_wordsOfLen]

private theorem exists_word_length_no_prefix_of_sum_lt [Fintype α] {S : Finset (List α)} {L : ℕ}
    (hL : ∀ w ∈ S, w.length ≤ L)
    (hlt : (∑ w ∈ S, Fintype.card α ^ (L - w.length)) < Fintype.card α ^ L) :
    ∃ u : List α, u.length = L ∧ ∀ w ∈ S, ¬ w <+: u := by
  classical
  let covered : Finset (List α) :=
    S.biUnion fun w => (wordsOfLen (α := α) L).filter fun u => w <+: u
  have hcard : covered.card < (wordsOfLen (α := α) L).card := by
    calc
      covered.card ≤ ∑ w ∈ S, ((wordsOfLen (α := α) L).filter fun u => w <+: u).card :=
        Finset.card_biUnion_le
      _ = ∑ w ∈ S, Fintype.card α ^ (L - w.length) :=
        Finset.sum_congr rfl fun w hw => card_filter_prefix_wordsOfLen (hL w hw)
      _ < Fintype.card α ^ L := hlt
      _ = (wordsOfLen (α := α) L).card := (card_wordsOfLen L).symm
  obtain ⟨u, huW, huNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨u, mem_wordsOfLen_iff.mp huW, fun w hw hpref => huNot ?_⟩
  exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨huW, hpref⟩⟩

private theorem kraft_nat_eq_mul_real {ι : Type*} [Fintype α] [Nonempty α]
    (s : Finset ι) (ℓ : ι → ℕ) (L : ℕ) (hL : ∀ a ∈ s, ℓ a ≤ L) :
    ((∑ a ∈ s, Fintype.card α ^ (L - ℓ a) : ℕ) : ℝ) =
      (Fintype.card α : ℝ) ^ L * ∑ a ∈ s, (1 / (Fintype.card α : ℝ)) ^ ℓ a := by
  have hD : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Nat.cast_pow, one_div, inv_pow, pow_sub₀ _ hD (hL a ha)]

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
  classical
  induction hn : s.card generalizing s L with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    exact ⟨fun _ => [], by simp, by intro _ hx; simp at hx, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s ℓ (Finset.card_pos.mp (by omega))
    have hL_scale : (∑ x ∈ s, Fintype.card α ^ (ℓ a - ℓ x)) ≤ Fintype.card α ^ ℓ a := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := L - ℓ a) (Fintype.card_pos (α := α)))
      rw [Finset.sum_mul, ← Nat.pow_add, Nat.add_sub_of_le (hL a ha)]
      exact (Finset.sum_congr rfl fun x hx => by
        rw [← Nat.pow_add, add_comm, Nat.sub_add_sub_cancel (hL a ha) (hmax x hx)]).trans_le hkraft
    let s' : Finset ι := s.erase a
    have hlt_s' : (∑ x ∈ s', Fintype.card α ^ (ℓ a - ℓ x)) < Fintype.card α ^ ℓ a := by
      have h := Finset.add_sum_erase s (fun x => Fintype.card α ^ (ℓ a - ℓ x)) ha
      simp only [Nat.sub_self, pow_zero] at h
      dsimp only [s']
      omega
    obtain ⟨code', hinj', hpf', hlen'⟩ :=
      ih s' (ℓ a) (fun x hx => hmax x (Finset.mem_of_mem_erase hx)) hlt_s'.le
        (by rw [Finset.card_erase_of_mem ha, hn]; simp)
    obtain ⟨u, hulen, hnopref⟩ := exists_word_length_no_prefix_of_sum_lt (S := s'.image code')
      (L := ℓ a)
      (fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        rw [hlen' x hx]
        exact hmax x (Finset.mem_of_mem_erase hx))
      (by
        rw [Finset.sum_image hinj', Finset.sum_congr rfl fun x hx => by rw [hlen' x hx]]
        exact hlt_s')
    let code : ι → List α := Function.update code' a u
    have hno_u : ∀ x ∈ s', ¬ code' x <+: u := fun x hx =>
      hnopref (code' x) (Finset.mem_image_of_mem code' hx)
    have hpref_imp : ∀ x ∈ s, ∀ y ∈ s, code x <+: code y → x = y := by
      intro x hx y hy hpref
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact hxa.trans hya.symm
      · have hy' : y ∈ s' := Finset.mem_erase.mpr ⟨hya, hy⟩
        simp only [code, hxa, Function.update_self, Function.update_of_ne hya] at hpref
        have hle : (code' y).length ≤ u.length := by
          rw [hlen' y hy', hulen]
          exact hmax y hy
        have heq : u = code' y := hpref.eq_of_length (le_antisymm hpref.length_le hle)
        exact absurd (heq ▸ List.prefix_refl _) (hno_u y hy')
      · have hx' : x ∈ s' := Finset.mem_erase.mpr ⟨hxa, hx⟩
        simp only [code, hya, Function.update_self, Function.update_of_ne hxa] at hpref
        exact absurd hpref (hno_u x hx')
      · have hx' : x ∈ s' := Finset.mem_erase.mpr ⟨hxa, hx⟩
        have hy' : y ∈ s' := Finset.mem_erase.mpr ⟨hya, hy⟩
        simp only [code, Function.update_of_ne hxa, Function.update_of_ne hya] at hpref
        exact hinj' hx' hy' (hpf' _ ⟨x, hx', rfl⟩ _ ⟨y, hy', rfl⟩ hpref)
    refine ⟨code, fun x hx y hy hxy => hpref_imp x hx y hy (hxy ▸ List.prefix_refl _),
      fun _ ⟨x, hx, hxe⟩ _ ⟨y, hy, hye⟩ hp => hxe ▸ hye ▸ congrArg code (hpref_imp x hx y hy
        (hxe.symm ▸ hye.symm ▸ hp)),
      fun x hx => ?_⟩
    rcases eq_or_ne x a with rfl | hxa
    · simp [code, hulen]
    · simp [code, hxa, hlen' x (Finset.mem_erase.mpr ⟨hxa, hx⟩)]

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
  constructor
  · rintro ⟨code, hinj, hpf, hlen⟩
    have hS : IsPrefixFree ((s.image code : Finset (List α)) : Set (List α)) := by
      simpa [Finset.coe_image] using hpf
    have hkraft := hS.finsetSum_one_div_card_pow_length_le_one
    rw [Finset.sum_image hinj] at hkraft
    exact (Finset.sum_congr rfl fun a ha => by rw [hlen a ha]).symm.trans_le hkraft
  · intro hkraft
    let L : ℕ := s.sup ℓ
    have hL : ∀ a ∈ s, ℓ a ≤ L := fun _ ha => Finset.le_sup ha
    refine exists_isPrefixFree_of_kraft_nat s ℓ L hL ?_
    have hreal : ((∑ a ∈ s, Fintype.card α ^ (L - ℓ a) : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) ^ L := by
      rw [kraft_nat_eq_mul_real s ℓ L hL]
      exact mul_le_of_le_one_right (by positivity) hkraft
    exact_mod_cast hreal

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
    have hpos : ∀ a ∈ s, 0 < ℓ a := fun a ha => by
      rw [← hlen a ha]
      exact List.length_pos_iff.mpr fun hnil => hud.epsilon_notMem ⟨a, ha, hnil⟩
    have hS : IsUniquelyDecodable ((s.image code : Finset (List α)) : Set (List α)) := by
      simpa [Finset.coe_image] using hud
    have hkraft := hS.finsetSum_one_div_card_pow_length_le_one
    rw [Finset.sum_image hinj] at hkraft
    exact ⟨hpos, (Finset.sum_congr rfl fun a ha => by rw [hlen a ha]).symm.trans_le hkraft⟩
  · rintro ⟨hpos, hkraft⟩
    obtain ⟨code, hinj, hpf, hlen⟩ := (exists_isPrefixFree_iff_kraft_le_one s ℓ).mpr hkraft
    have hε : [] ∉ code '' (s : Set ι) := by
      rintro ⟨a, ha, hnil⟩
      have h0 := hlen a ha
      rw [hnil, List.length_nil] at h0
      exact absurd h0.symm (Nat.ne_of_gt (hpos a ha))
    exact ⟨code, hinj, hpf.isUniquelyDecodable hε, hlen⟩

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
  obtain ⟨a₀, ha₀⟩ :=
    List.exists_mem_of_ne_nil w₀ fun hnil => hud.epsilon_notMem (hnil ▸ hw₀)
  let d₀ : used := ⟨a₀, Finset.mem_biUnion.mpr ⟨w₀, hw₀, List.mem_toFinset.mpr ha₀⟩⟩
  have : Nonempty used := ⟨d₀⟩
  let toUsed : List α → List used :=
    List.map fun a => if h : a ∈ used then ⟨a, h⟩ else d₀
  have hmap_mem : ∀ w ∈ S, (toUsed w).map Subtype.val = w := fun w hw => by
    rw [List.map_map]
    refine (List.map_congr_left fun a ha => ?_).trans (List.map_id w)
    have hau : a ∈ used := Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr ha⟩
    simp [hau]
  have hinj_toUsed : Set.InjOn toUsed (S : Set (List α)) := fun x hx y hy h => by
    rw [← hmap_mem x hx, ← hmap_mem y hy, h]
  have hemb_inj : Function.Injective (List.map (Subtype.val : used → α)) :=
    List.map_injective_iff.mpr Subtype.val_injective
  have hud' : IsUniquelyDecodable ((S.image toUsed : Finset (List used)) : Set (List used)) := by
    intro L₁ L₂ h₁ h₂ hflat
    have hmemS : ∀ {L : List (List used)}, (∀ u ∈ L, u ∈ S.image toUsed) →
        ∀ w ∈ L.map (List.map Subtype.val), w ∈ (S : Set (List α)) := by
      intro L hL w hw
      rcases List.mem_map.mp hw with ⟨u, huL, rfl⟩
      rcases Finset.mem_image.mp (hL u huL) with ⟨v, hvS, rfl⟩
      simpa [hmap_mem v hvS] using hvS
    exact List.map_injective_iff.mpr hemb_inj <| hud _ _ (hmemS h₁) (hmemS h₂) <| by
      rw [← List.map_flatten, hflat, List.map_flatten]
  have hkraft : (∑ w ∈ S, (1 / (Fintype.card used : ℝ)) ^ w.length) ≤ 1 := by
    have hle := hud'.finsetSum_one_div_card_pow_length_le_one
    rw [Finset.sum_image hinj_toUsed] at hle
    simpa [toUsed] using hle
  obtain ⟨code₀, hinj₀, hpf₀, hlen₀⟩ :=
    (exists_isPrefixFree_iff_kraft_le_one (α := used) S List.length).mpr hkraft
  let code : List α → List α := fun w => (code₀ w).map Subtype.val
  have hpf : IsPrefixFree (code '' (S : Set (List α))) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hp
    have hp₀ : code₀ x <+: code₀ y := by
      rcases hp with ⟨t, ht⟩
      change (code₀ x).map Subtype.val ++ t = (code₀ y).map Subtype.val at ht
      have htake : (code₀ y).take (code₀ x).length = code₀ x := hemb_inj <| by
        rw [List.map_take, ← ht, ← List.length_map (f := Subtype.val), List.take_left]
      exact htake ▸ List.take_prefix _ _
    exact congrArg (List.map Subtype.val) (hpf₀ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hp₀)
  have hlen : ∀ w ∈ S, (code w).length = w.length := fun w hw =>
    (List.length_map _).trans (hlen₀ w hw)
  have hε : [] ∉ code '' (S : Set (List α)) := by
    rintro ⟨w, hw, hnil⟩
    have hw0 : w.length = 0 := by simpa [hnil] using (hlen w hw).symm
    exact hud.epsilon_notMem (List.eq_nil_of_length_eq_zero hw0 ▸ hw)
  exact ⟨code, fun x hx y hy h => hinj₀ hx hy (hemb_inj h), hpf, hpf.isUniquelyDecodable hε, hlen⟩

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
  have hins' : IsUniquelyDecodable ((insert w S : Finset (List α)) : Set (List α)) := by
    simpa [Finset.coe_insert] using hins
  have hle := hins'.finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_insert hw, hkraft] at hle
  have hpos : (0 : ℝ) < (1 / (Fintype.card α : ℝ)) ^ w.length := by positivity
  linarith

/-- **Unbordered word extension** [BerstelPerrin1985]: over any alphabet with at least two
distinct letters, every word `z` is a contiguous factor of a nonempty unbordered word `u` (one
having no nonempty proper prefix that is also a suffix). -/
theorem exists_unbordered_extension [Nontrivial α] (z : List α) :
    ∃ u : List α, u ≠ [] ∧ z <:+: u ∧
      ∀ p : List α, p ≠ [] → p.length < u.length → p <+: u → ¬ p <:+ u := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let k := z.length + 1
  let u := List.replicate k a ++ [b] ++ z ++ List.replicate k b
  have hulen : u.length = k + 1 + z.length + k := by
    simp only [u, List.length_append, List.length_replicate, List.length_singleton]
  have hget : ∀ (j : ℕ) (hj : j < u.length),
      (j < k → u[j] = a) ∧ (j = k → u[j] = b) ∧ (k + 1 + z.length ≤ j → u[j] = b) := by
    intro j hj
    refine ⟨fun hjk => ?_, fun hjk => ?_, fun hjk => ?_⟩
    · simp only [u]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · subst hjk
      simp only [u]
      rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
        List.getElem_append_right (by simp)]
      simp
    · simp only [u]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  refine ⟨u, List.ne_nil_of_length_pos (by omega),
    ⟨List.replicate k a ++ [b], List.replicate k b, rfl⟩, ?_⟩
  intro p hpne hplt ⟨suf, hsuf⟩ ⟨pre, hpre⟩
  have hprelen : pre.length + p.length = u.length := by
    simpa [List.length_append] using congrArg List.length hpre
  have hppos : 0 < p.length := List.length_pos_iff.mpr hpne
  have hp_pref : ∀ i (hi : i < p.length), p[i] = u[i]'(by omega) := fun i hi => by
    simp [← hsuf, List.getElem_append_left hi]
  have hp_suf : ∀ i (hi : i < p.length), p[i] = u[pre.length + i]'(by omega) := fun i hi => by
    simp [← hpre, List.getElem_append_right (Nat.le_add_right pre.length i)]
  have hpgtk : k < p.length := by
    by_contra hle
    have ha : p[p.length - 1]'(by omega) = a :=
      (hp_pref (p.length - 1) (by omega)).trans ((hget (p.length - 1) (by omega)).1 (by omega))
    have hb : p[p.length - 1]'(by omega) = b :=
      (hp_suf (p.length - 1) (by omega)).trans
        ((hget (pre.length + (p.length - 1)) (by omega)).2.2 (by omega))
    exact hab (ha.symm.trans hb)
  have hshift : ∀ j (hj : j < k), u[pre.length + j]'(by omega) = a := fun j hj =>
    (hp_suf j (by omega)).symm.trans ((hp_pref j (by omega)).trans ((hget j (by omega)).1 hj))
  let m : ℕ := if pre.length ≤ k then k else max pre.length (k + 1 + z.length)
  have hm_lt : m < u.length := by
    dsimp only [m]
    split_ifs <;> omega
  have ha : u[m]'hm_lt = a := by
    have hidx : pre.length + (m - pre.length) = m := by
      dsimp only [m]
      split_ifs <;> omega
    simpa [hidx] using hshift (m - pre.length) (by dsimp only [m]; split_ifs <;> omega)
  have hb : u[m]'hm_lt = b := by
    by_cases hle : pre.length ≤ k
    · exact (hget m hm_lt).2.1 (by simp [m, hle])
    · exact (hget m hm_lt).2.2 (by simp [m, hle])
  exact hab (ha.symm.trans hb)

/-- **Unbordered word insertion preserves unique decodability** [BerstelPerrin1985]: if `C` is
uniquely decodable and `u` is an unbordered word that does not occur as a contiguous factor of
any word in `submonoidOfLanguage C`, then `insert u C` is uniquely decodable. -/
theorem isUniquelyDecodable_insert_unbordered {C : Set (List α)}
    (hC : IsUniquelyDecodable C) {u : List α}
    (hu_not_factor : ∀ y, FreeMonoid.ofList y ∈ submonoidOfLanguage C → ¬ u <:+: y)
    (hu_unbordered : ∀ p : List α, p ≠ [] → p.length < u.length → p <+: u → ¬ p <:+ u) :
    IsUniquelyDecodable (insert u C) := by
  classical
  have hsplit : ∀ L : List (List α), u ∈ L → ∃ A R, L = A ++ u :: R ∧ u ∉ A := by
    intro L
    induction L with
    | nil => exact fun h => absurd h List.not_mem_nil
    | cons x xs ih =>
      intro h
      by_cases hxu : x = u
      · exact ⟨[], xs, hxu ▸ rfl, List.not_mem_nil⟩
      · rcases ih ((List.mem_cons.mp h).resolve_left fun hx => hxu hx.symm) with ⟨A, R, rfl, hA⟩
        exact ⟨x :: A, R, rfl, fun hm => (List.mem_cons.mp hm).elim (fun hx => hxu hx.symm) hA⟩
  have hnot_only : ∀ {X Y : List (List α)},
      (∀ w ∈ Y, w ∈ insert u C) → u ∈ X → u ∉ Y → X.flatten = Y.flatten → False := by
    intro X Y hY huX huY hEq
    obtain ⟨A, R, rfl⟩ := List.append_of_mem huX
    exact hu_not_factor Y.flatten
      (mem_submonoidOfLanguage_iff.mpr
        ⟨Y, rfl, fun w hw => (hY w hw).resolve_left fun h => huY (h ▸ hw)⟩)
      ⟨A.flatten, R.flatten,
        by simpa [List.flatten_append, List.flatten_cons, List.append_assoc] using hEq⟩
  have hno_lt : ∀ (X Y P Q : List (List α)), (∀ w ∈ Y, w ∈ C) →
      X.flatten ++ (u ++ P.flatten) = Y.flatten ++ (u ++ Q.flatten) →
      ¬ X.flatten.length < Y.flatten.length := by
    intro X Y P Q hYC hEq hlt
    rcases List.append_eq_append_iff.mp hEq with ⟨t, hYeq, hut⟩ | ⟨t, hXeq, _⟩
    · have htpos : 0 < t.length := by
        have := congrArg List.length hYeq
        simp only [List.length_append] at this
        omega
      by_cases hule : u.length ≤ t.length
      · have hutake : u = t.take u.length := by
          simpa [List.take_left, List.take_append_of_le_length hule] using
            congrArg (List.take u.length) hut
        have hupref : u <+: t := hutake ▸ List.take_prefix u.length t
        exact hu_not_factor Y.flatten (mem_submonoidOfLanguage_iff.mpr ⟨Y, rfl, hYC⟩)
          (hYeq ▸ hupref.isInfix.trans (List.suffix_append _ _).isInfix)
      · let p := u.take (u.length - t.length)
        have hlenp : p.length = u.length - t.length := List.length_take_of_le (Nat.sub_le _ _)
        have hu_eq : u = t ++ p := by
          have htake := congrArg (List.take u.length) hut
          rw [List.take_left, List.take_append, List.take_of_length_le (by omega),
            List.take_append_of_le_length (by omega)] at htake
          exact htake
        exact hu_unbordered p (List.ne_nil_of_length_pos (by omega)) (by omega)
          (List.take_prefix _ u) ⟨t, hu_eq.symm⟩
    · have := congrArg List.length hXeq
      simp only [List.length_append] at this
      omega
  intro L₁ L₂ h₁ h₂ hflat
  induction hn : L₁.length using Nat.strong_induction_on generalizing L₁ L₂ with
  | ind n ih =>
    by_cases hu₁ : u ∈ L₁
    · by_cases hu₂ : u ∈ L₂
      · obtain ⟨A₁, R₁, rfl, hA₁not⟩ := hsplit L₁ hu₁
        obtain ⟨A₂, R₂, rfl, hA₂not⟩ := hsplit L₂ hu₂
        have hA₁C : ∀ w ∈ A₁, w ∈ C := fun w hw =>
          (h₁ w (List.mem_append_left _ hw)).resolve_left fun h => hA₁not (h ▸ hw)
        have hA₂C : ∀ w ∈ A₂, w ∈ C := fun w hw =>
          (h₂ w (List.mem_append_left _ hw)).resolve_left fun h => hA₂not (h ▸ hw)
        have hflat' : A₁.flatten ++ (u ++ R₁.flatten) = A₂.flatten ++ (u ++ R₂.flatten) := by
          simpa [List.flatten_append, List.flatten_cons, List.append_assoc] using hflat
        have hlen_eq : A₁.flatten.length = A₂.flatten.length := by
          have h1 := hno_lt A₁ A₂ R₁ R₂ hA₂C hflat'
          have h2 := hno_lt A₂ A₁ R₂ R₁ hA₁C hflat'.symm
          omega
        rcases List.append_inj hflat' hlen_eq with ⟨hAflat, huR⟩
        have hRlen : R₁.length < n := by
          simp only [List.length_append, List.length_cons] at hn
          omega
        rw [hC A₁ A₂ hA₁C hA₂C hAflat, ih R₁.length hRlen R₁ R₂
          (fun w hw => h₁ w (List.mem_append_right _ (List.mem_cons_of_mem u hw)))
          (fun w hw => h₂ w (List.mem_append_right _ (List.mem_cons_of_mem u hw)))
          (List.append_cancel_left huR) rfl]
      · exact (hnot_only h₂ hu₁ hu₂ hflat).elim
    · by_cases hu₂ : u ∈ L₂
      · exact (hnot_only h₁ hu₂ hu₁ hflat.symm).elim
      · exact hC L₁ L₂
          (fun w hw => (h₁ w hw).resolve_left fun h => hu₁ (h ▸ hw))
          (fun w hw => (h₂ w hw).resolve_left fun h => hu₂ (h ▸ hw)) hflat

/-- Every maximal code is complete
[Schutzenberger1955; BerstelPerrin1985; JurgensenKonstantinidis1997]. -/
theorem isCompleteLanguage_of_isMaximalCode {C : Set (List α)}
    (hmax : IsMaximalCode C) : IsCompleteLanguage C := by
  by_cases hnt : Nontrivial α
  · intro z
    by_contra hnot
    push Not at hnot
    obtain ⟨u, _, hzinf, hunb⟩ := exists_unbordered_extension (α := α) z
    have hu_not_factor : ∀ y, FreeMonoid.ofList y ∈ submonoidOfLanguage C → ¬ u <:+: y :=
      fun y hy hinf => hnot y hy (hzinf.trans hinf)
    have huNotMem : u ∉ C := fun huC =>
      hu_not_factor u (ofList_mem_submonoidOfLanguage huC) (List.infix_refl u)
    exact hmax.2 u huNotMem (isUniquelyDecodable_insert_unbordered hmax.1 hu_not_factor hunb)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    by_cases hne : Nonempty α
    · have hCne : C.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        obtain ⟨a₀⟩ := hne
        exact hmax.2 [a₀] (Set.notMem_empty _)
          (by simpa using IsUniquelyDecodable.singleton (List.cons_ne_nil a₀ []))
      obtain ⟨c, hcC⟩ := hCne
      have hcpos : 0 < c.length :=
        List.length_pos_iff.mpr fun hnil => hmax.1.epsilon_notMem (hnil ▸ hcC)
      intro z
      let y : List α := (List.replicate z.length c).flatten
      refine ⟨y, mem_submonoidOfLanguage_iff.mpr
        ⟨List.replicate z.length c, rfl, fun w hw => List.eq_of_mem_replicate hw ▸ hcC⟩, ?_⟩
      have hlen_le : z.length ≤ y.length := by
        simp only [y, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        exact Nat.le_mul_of_pos_right z.length hcpos
      have htake : y.take z.length = z :=
        List.ext_getElem (List.length_take_of_le hlen_le) fun _ _ _ => Subsingleton.elim _ _
      exact ⟨[], y.drop z.length, by simpa [htake] using List.take_append_drop z.length y⟩
    · intro z
      cases z with
      | nil => exact ⟨[], Submonoid.one_mem _, List.infix_refl []⟩
      | cons a _ => exact (hne ⟨a⟩).elim

private theorem prefix_flatten_eq_append {S : Set (List α)} :
    ∀ (L : List (List α)), (∀ c ∈ L, c ∈ S) →
      ∀ (z v : List α), z ++ v = L.flatten →
        ∃ (x t : List α), FreeMonoid.ofList x ∈ submonoidOfLanguage S ∧
          (t = [] ∨ ∃ c ∈ S, t <+: c) ∧ z = x ++ t
  | [], _, z, _, h => by
    have hz : z = [] := (List.append_eq_nil_iff.mp h).1
    exact ⟨[], [], Submonoid.one_mem _, Or.inl rfl, by simp [hz]⟩
  | c :: cs, hL, z, v, h => by
    simp only [List.flatten_cons] at h
    by_cases hle : z.length ≤ c.length
    · have hpref : z <+: c := by
        rcases List.append_eq_append_iff.mp h with ⟨r, hceq, _⟩ | ⟨r, hzeq, _⟩
        · exact ⟨r, hceq.symm⟩
        · have hr : r = [] := by
            have := congrArg List.length hzeq
            simp only [List.length_append] at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          exact ⟨[], by simpa [hr] using hzeq⟩
      exact ⟨[], z, Submonoid.one_mem _, Or.inr ⟨c, hL c List.mem_cons_self, hpref⟩, by simp⟩
    · rcases List.append_eq_append_iff.mp h with ⟨r, hceq, _⟩ | ⟨r, hzeq, hv⟩
      · have := congrArg List.length hceq
        simp only [List.length_append] at this
        omega
      · obtain ⟨x, t, hxM, ht, rfl⟩ :=
          prefix_flatten_eq_append cs (fun d hd => hL d (List.mem_cons_of_mem c hd)) r v hv.symm
        refine ⟨c ++ x, t, ?_, ht, by rw [hzeq, List.append_assoc]⟩
        rw [FreeMonoid.ofList_append]
        exact Submonoid.mul_mem _ (ofList_mem_submonoidOfLanguage (hL c List.mem_cons_self)) hxM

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
  rcases mem_submonoidOfLanguage_iff.mp hy with ⟨L, hLflat, hLS⟩
  rcases hinf with ⟨u, v, huv⟩
  rw [FreeMonoid.toList_ofList] at hLflat
  have huv' : u ++ z ++ v = L.flatten := by rw [huv, hLflat]
  clear hLflat huv hy
  induction L generalizing u with
  | nil =>
    have hz : z = [] := by
      have := congrArg List.length huv'
      simp only [List.flatten_nil, List.length_append, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], [], [], Or.inl rfl, Submonoid.one_mem _, Or.inl rfl, by simp [hz]⟩
  | cons c cs ih =>
    simp only [List.flatten_cons] at huv'
    rw [List.append_assoc] at huv'
    by_cases hcu : c.length ≤ u.length
    · rcases List.append_eq_append_iff.mp huv' with ⟨r, hceq, _⟩ | ⟨r, hueq, hrflat⟩
      · have hr : r = [] := by
          have := congrArg List.length hceq
          simp only [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        have huc : u = c := by simpa [hr] using hceq.symm
        rw [huc] at huv'
        have hrest : [] ++ z ++ v = cs.flatten := by
          simpa using List.append_cancel_left huv'
        exact ih (fun d hd => hLS d (List.mem_cons_of_mem c hd)) [] hrest
      · exact ih (fun d hd => hLS d (List.mem_cons_of_mem c hd)) r
          (by simpa [List.append_assoc] using hrflat.symm)
    · rcases List.append_eq_append_iff.mp huv' with ⟨s, hceq, hzv⟩ | ⟨r, hueq, _⟩
      · have hslen : s.length ≤ S.sup List.length := by
          have hcS : c ∈ S := hLS c List.mem_cons_self
          have hcle : c.length ≤ S.sup List.length := Finset.le_sup hcS
          have := congrArg List.length hceq
          simp only [List.length_append] at this
          omega
        rcases List.append_eq_append_iff.mp hzv with ⟨r, hseq, _⟩ | ⟨z', hzeq, hz'v⟩
        · have hr : r = [] := by
            have := congrArg List.length hseq
            simp only [List.length_append] at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          exact ⟨s, [], [], Or.inr ⟨c, hLS c List.mem_cons_self, ⟨u, hceq.symm⟩⟩,
            Submonoid.one_mem _, Or.inl rfl, by simpa [hr] using hseq.symm⟩
        · obtain ⟨x, t, hxM, ht, rfl⟩ := prefix_flatten_eq_append cs
            (fun d hd => hLS d (List.mem_cons_of_mem c hd)) z' v hz'v.symm
          refine ⟨s, x, t, Or.inr ⟨c, hLS c List.mem_cons_self, ⟨u, hceq.symm⟩⟩, hxM, ht, ?_⟩
          rw [hzeq, List.append_assoc]
      · have := congrArg List.length hueq
        simp only [List.length_append] at this
        omega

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
  set N : ℕ := W.sup List.length
  set p : ℝ := ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length
  set D : ℝ := (Fintype.card α : ℝ)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr Fintype.card_pos
  have hp_nonneg : 0 ≤ p := Finset.sum_nonneg fun _ _ => by positivity
  have hε : [] ∉ S := fun hmem => by
    have hle : (1 : ℝ) ≤ p := by
      simpa only [List.length_nil, pow_zero] using
        Finset.single_le_sum (f := fun w : List α => (1 / D) ^ w.length)
          (fun _ _ => by positivity) hmem
    linarith
  let layer : ℕ → Finset (List α) := fun k =>
    (Finset.univ : Finset (Fin k → S)).image fun f => (List.ofFn fun i => (f i).val).flatten
  have hWsub : W ⊆ (Finset.range (N + 1)).biUnion layer := by
    intro x hx
    have hxle : x.length ≤ N := Finset.le_sup hx
    rcases mem_submonoidOfLanguage_iff.mp (hW x hx) with ⟨L, hLflat, hLS⟩
    have hLlen : L.length ≤ x.length := by
      have h1 : ∀ K : List (List α), (∀ c ∈ K, c ∈ S) → K.length ≤ K.flatten.length := by
        intro K hK
        induction K with
        | nil => simp
        | cons c cs ih =>
          have hcpos : 1 ≤ c.length :=
            List.length_pos_iff.mpr fun hnil => hε (hnil ▸ hK c List.mem_cons_self)
          have := ih fun d hd => hK d (List.mem_cons_of_mem c hd)
          simp only [List.length_cons, List.flatten_cons, List.length_append]
          omega
      rw [FreeMonoid.toList_ofList] at hLflat
      exact hLflat ▸ h1 L hLS
    refine Finset.mem_biUnion.mpr ⟨L.length, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨fun i => ⟨L[i.val], hLS _ (List.getElem_mem _)⟩, Finset.mem_univ _, ?_⟩⟩
    rw [FreeMonoid.toList_ofList] at hLflat
    rw [hLflat, List.ofFn_getElem]
  have hlayer_le : ∀ k, ∑ x ∈ layer k, (1 / D) ^ x.length ≤ p ^ k := by
    intro k
    let g : (Fin k → S) → List α := fun f => (List.ofFn fun i => (f i).val).flatten
    have hle1 : ∑ x ∈ layer k, (1 / D) ^ x.length ≤ ∑ f : Fin k → S, (1 / D) ^ (g f).length :=
      Finset.sum_image_le_of_nonneg (f := fun x : List α => (1 / D) ^ x.length)
        (g := g) fun _ _ => by positivity
    have heq : ∑ f : Fin k → S, (1 / D) ^ (g f).length = p ^ k := by
      calc
        ∑ f : Fin k → S, (1 / D) ^ (g f).length =
            ∑ f : Fin k → S, ∏ i : Fin k, (1 / D) ^ (f i).val.length := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.prod_pow_eq_pow_sum]
          simp [g, List.length_flatten, List.map_ofFn, List.sum_ofFn]
        _ = p ^ k := by
          rw [← Fintype.sum_pow (fun w : S => (1 / D) ^ w.val.length) k]
          congr 1
          exact Finset.sum_coe_sort S fun w => (1 / D) ^ w.length
    exact hle1.trans heq.le
  calc
    ∑ x ∈ W, (1 / D) ^ x.length ≤
        ∑ x ∈ (Finset.range (N + 1)).biUnion layer, (1 / D) ^ x.length :=
      Finset.sum_le_sum_of_subset_of_nonneg hWsub fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.range (N + 1), ∑ x ∈ layer k, (1 / D) ^ x.length :=
      Finset.sum_biUnion_le_of_nonneg _ _ fun _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.range (N + 1), p ^ k := Finset.sum_le_sum fun k _ => hlayer_le k
    _ ≤ 1 / (1 - p) := by
      rw [geom_sum_eq hlt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hp_nonneg (N + 1)])
        (sub_nonneg.mpr hlt.le)

/-- Any complete finite language over a finite nonempty alphabet has Kraft sum at least `1`
(hence equal to `1` when uniquely decodable) [Schutzenberger1955; BerstelPerrin1985]. -/
theorem one_le_kraft_of_isCompleteLanguage [Fintype α] [Nonempty α] {S : Finset (List α)}
    (hcomp : IsCompleteLanguage (S : Set (List α))) :
    1 ≤ ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length := by
  classical
  by_contra hnot
  push Not at hnot
  set p : ℝ := ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length
  set D : ℝ := (Fintype.card α : ℝ)
  set M : ℕ := S.sup List.length
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr Fintype.card_pos
  have hDne : D ≠ 0 := hDpos.ne'
  let P : Finset (List α) :=
    insert [] (S.biUnion fun c => (Finset.range (c.length + 1)).image fun i => c.take i)
  let Q : Finset (List α) :=
    insert [] (S.biUnion fun c => (Finset.range (c.length + 1)).image fun i => c.drop i)
  have hmemP : ∀ t, (t = [] ∨ ∃ c ∈ S, t <+: c) → t ∈ P := by
    rintro t (rfl | ⟨c, hcS, r, rfl⟩)
    · exact Finset.mem_insert_self [] _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_, hcS,
        Finset.mem_image.mpr ⟨t.length, Finset.mem_range.mpr (by simp), List.take_left⟩⟩)
  have hmemQ : ∀ s, (s = [] ∨ ∃ c ∈ S, s <:+ c) → s ∈ Q := by
    rintro s (rfl | ⟨c, hcS, r, rfl⟩)
    · exact Finset.mem_insert_self [] _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_, hcS,
        Finset.mem_image.mpr ⟨r.length, Finset.mem_range.mpr (by simp), List.drop_left⟩⟩)
  set R : ℝ :=
    (∑ s ∈ Q, (1 / D) ^ s.length) * (∑ t ∈ P, (1 / D) ^ t.length) * (1 / (1 - p))
  obtain ⟨K, hKR⟩ := exists_nat_gt R
  set N : ℕ := M + K
  let W : Finset (List α) :=
    ((Finset.range (N + 1)).biUnion (wordsOfLen (α := α))).filter fun x =>
      FreeMonoid.ofList x ∈ submonoidOfLanguage (S : Set (List α))
  let band : Finset (List α) := (Finset.Icc (M + 1) N).biUnion (wordsOfLen (α := α))
  have hband_sum : ∑ z ∈ band, (1 / D) ^ z.length = (K : ℝ) := by
    rw [Finset.sum_biUnion fun m₁ _ m₂ _ hne => Finset.disjoint_left.mpr fun u h₁ h₂ =>
      hne ((mem_wordsOfLen_iff.mp h₁).symm.trans (mem_wordsOfLen_iff.mp h₂))]
    have hterm : ∀ m ∈ Finset.Icc (M + 1) N, ∑ z ∈ wordsOfLen (α := α) m, (1 / D) ^ z.length = 1 :=
      fun m _ => by
        rw [Finset.sum_congr rfl fun z hz => by rw [mem_wordsOfLen_iff.mp hz],
          Finset.sum_const, nsmul_eq_mul, card_wordsOfLen, Nat.cast_pow, one_div, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero m hDne)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : N + 1 - (M + 1) = K)
  let covered : Finset (List α) :=
    Q.biUnion fun s => P.biUnion fun t => W.image fun x => s ++ x ++ t
  have hband_sub : band ⊆ covered := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨m, hm, hzm⟩
    have hzlen : z.length = m := mem_wordsOfLen_iff.mp hzm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    rcases hcomp z with ⟨y, hyM, hinf⟩
    obtain ⟨s, x, t, hs, hxM, ht, rfl⟩ := factor_of_submonoid_decomp hyM hinf (by omega)
    have hxW : x ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x.length,
      Finset.mem_range.mpr (by simp only [List.length_append] at hzlen; omega),
      mem_wordsOfLen_iff.mpr rfl⟩, hxM⟩
    exact Finset.mem_biUnion.mpr ⟨s, hmemQ s hs, Finset.mem_biUnion.mpr ⟨t, hmemP t ht,
      Finset.mem_image.mpr ⟨x, hxW, rfl⟩⟩⟩
  have hbound : ∑ z ∈ band, (1 / D) ^ z.length ≤ R := by
    calc
      ∑ z ∈ band, (1 / D) ^ z.length ≤ ∑ z ∈ covered, (1 / D) ^ z.length :=
        Finset.sum_le_sum_of_subset_of_nonneg hband_sub fun _ _ _ => by positivity
      _ ≤ ∑ s ∈ Q, ∑ z ∈ P.biUnion (fun t => W.image fun x => s ++ x ++ t), (1 / D) ^ z.length :=
        Finset.sum_biUnion_le_of_nonneg _ _ fun _ _ => by positivity
      _ ≤ ∑ s ∈ Q, ∑ t ∈ P, ∑ z ∈ W.image (fun x => s ++ x ++ t), (1 / D) ^ z.length :=
        Finset.sum_le_sum fun _ _ => Finset.sum_biUnion_le_of_nonneg _ _ fun _ _ => by positivity
      _ ≤ ∑ s ∈ Q, ∑ t ∈ P, ∑ x ∈ W, (1 / D) ^ (s ++ x ++ t).length :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ = (∑ s ∈ Q, (1 / D) ^ s.length) * (∑ t ∈ P, (1 / D) ^ t.length) *
            (∑ x ∈ W, (1 / D) ^ x.length) := by
        simp_rw [List.length_append, pow_add, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      _ ≤ R := mul_le_mul_of_nonneg_left
        (sum_submonoidOfLanguage_le_inv_one_sub hnot fun _ hx => (Finset.mem_filter.mp hx).2)
        (by positivity)
  linarith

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
  rcases isEmpty_or_nonempty α with hEmpty | hNe
  · refine ⟨hud, fun w _ hins => ?_⟩
    cases w with
    | nil => exact hins.epsilon_notMem (Set.mem_insert _ _)
    | cons a _ => exact isEmptyElim a
  · rcases finite_or_infinite α with hFin | hInf
    · have := Fintype.ofFinite α
      exact (isMaximalCode_iff_kraft_eq_one hud).mpr
        (le_antisymm hud.finsetSum_one_div_card_pow_length_le_one
          (one_le_kraft_of_isCompleteLanguage hcomp))
    · exfalso
      let used : Finset α := S.biUnion List.toFinset
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset used
      rcases hcomp [a] with ⟨y, hyM, u, v, huv⟩
      rcases mem_submonoidOfLanguage_iff.mp hyM with ⟨L, hLflat, hLS⟩
      have hay : a ∈ L.flatten := by
        rw [← FreeMonoid.toList_ofList y, hLflat] at huv
        rw [← huv]
        simp
      rcases List.mem_flatten.mp hay with ⟨w, hwL, haw⟩
      exact ha (Finset.mem_biUnion.mpr ⟨w, hLS w hwL, List.mem_toFinset.mpr haw⟩)

/-- Characterization of maximal finite prefix codes: for a finite prefix-free code `S` (`[] ∉ S`)
over a finite nonempty alphabet, maximality as a prefix code is equivalent to Kraft sum `1` (and
therefore to maximality among all uniquely decodable codes). -/
theorem isMaximalPrefixCode_iff_kraft_eq_one [Fintype α] [Nonempty α] {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) (hε : [] ∉ S) :
    IsMaximalPrefixCode (S : Set (List α)) ↔
      ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length = 1 := by
  have hud : IsUniquelyDecodable (S : Set (List α)) := hpf.isUniquelyDecodable hε
  constructor
  · intro hmax
    apply le_antisymm hud.finsetSum_one_div_card_pow_length_le_one
    by_contra hlt
    push Not at hlt
    let L : ℕ := max 1 (S.sup List.length)
    have hL : ∀ w ∈ S, w.length ≤ L := fun _ hw => (Finset.le_sup hw).trans (le_max_right _ _)
    have hsum_lt : (∑ w ∈ S, Fintype.card α ^ (L - w.length)) < Fintype.card α ^ L := by
      have hreal :
          ((∑ w ∈ S, Fintype.card α ^ (L - w.length) : ℕ) : ℝ) < (Fintype.card α : ℝ) ^ L := by
        rw [kraft_nat_eq_mul_real S List.length L hL]
        exact mul_lt_of_lt_one_right (by positivity) hlt
      exact_mod_cast hreal
    obtain ⟨u, hulen, hnopref⟩ := exists_word_length_no_prefix_of_sum_lt hL hsum_lt
    have hune : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    have huNot : u ∉ (S : Set (List α)) := fun huS => hnopref u huS (List.prefix_refl u)
    have hins_pf : IsPrefixFree (insert u (S : Set (List α))) := by
      rintro x (rfl | hx) y (rfl | hy) hp
      · rfl
      · have hle : y.length ≤ x.length := by rw [hulen]; exact hL y hy
        have hxy : x = y := hp.eq_of_length (le_antisymm hp.length_le hle)
        exact absurd (hxy ▸ List.prefix_refl y) (hnopref y hy)
      · exact absurd hp (hnopref x hx)
      · exact hpf x hx y hy hp
    exact hmax.2.2 u huNot hune hins_pf
  · intro hkraft
    have hmax := isMaximalCode_of_kraft_eq_one hud hkraft
    refine ⟨hpf, hε, fun w hw hwne hins_pf => ?_⟩
    have hε' : [] ∉ insert w (S : Set (List α)) := by
      rintro (h | h)
      · exact hwne h.symm
      · exact hε h
    exact hmax.2 w hw (hins_pf.isUniquelyDecodable hε')

/-- Every finite prefix-free code (`[] ∉ S`) over a finite alphabet extends to a finite maximal
prefix code (and hence a finite maximal uniquely decodable code). -/
theorem exists_maximalPrefixCode_superset [Finite α] {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) (hε : [] ∉ S) :
    ∃ T : Finset (List α),
      S ⊆ T ∧ IsMaximalPrefixCode (T : Set (List α)) ∧ IsMaximalCode (T : Set (List α)) := by
  classical
  rcases isEmpty_or_nonempty α with hEmpty | hNe
  · refine ⟨S, Finset.Subset.rfl, ⟨hpf, hε, fun w _ hwne _ => ?_⟩,
      ⟨hpf.isUniquelyDecodable hε, fun w _ hins => ?_⟩⟩
    · cases w with
      | nil => exact hwne rfl
      | cons a _ => exact isEmptyElim a
    · cases w with
      | nil => exact hins.epsilon_notMem (Set.mem_insert _ _)
      | cons a _ => exact isEmptyElim a
  have := Fintype.ofFinite α
  let L : ℕ := max 1 (S.sup List.length)
  have hL : ∀ w ∈ S, w.length ≤ L := fun _ hw => (Finset.le_sup hw).trans (le_max_right _ _)
  let extra : Finset (List α) := (wordsOfLen (α := α) L).filter fun u => ∀ w ∈ S, ¬ w <+: u
  let T : Finset (List α) := S ∪ extra
  have hTpf : IsPrefixFree (T : Set (List α)) := by
    intro x hx y hy hp
    rcases Finset.mem_union.mp hx with hxS | hxE <;> rcases Finset.mem_union.mp hy with hyS | hyE
    · exact hpf x hxS y hyS hp
    · exact absurd hp ((Finset.mem_filter.mp hyE).2 x hxS)
    · have hle : y.length ≤ x.length :=
        (mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hxE).1).symm ▸ hL y hyS
      exact absurd (hp.eq_of_length (le_antisymm hp.length_le hle) ▸ List.prefix_refl y)
        ((Finset.mem_filter.mp hxE).2 y hyS)
    · exact hp.eq_of_length ((mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hxE).1).trans
        (mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hyE).1).symm)
  have hTε : [] ∉ T := fun hmem => (Finset.mem_union.mp hmem).elim hε fun hE => by
    have hlen := mem_wordsOfLen_iff.mp (Finset.mem_filter.mp hE).1
    simp only [List.length_nil] at hlen
    omega
  have hTmax_pf : IsMaximalPrefixCode (T : Set (List α)) := by
    refine ⟨hTpf, hTε, fun u hu _ hins => ?_⟩
    have hkill : ∀ v : List α, v.length = L → (u <+: v ∨ v <+: u) → False := by
      intro v hvL hcomp
      by_cases hcov : ∃ w ∈ S, w <+: v
      · rcases hcov with ⟨w, hwS, hwv⟩
        have hwT : w ∈ T := Finset.mem_union_left extra hwS
        rcases hcomp with huv | hvu
        · rcases List.prefix_or_prefix_of_prefix hwv huv with hwu | huw
          · exact hu (hins w (Or.inr hwT) u (Or.inl rfl) hwu ▸ hwT)
          · exact hu (hins u (Or.inl rfl) w (Or.inr hwT) huw ▸ hwT)
        · exact hu (hins w (Or.inr hwT) u (Or.inl rfl) (hwv.trans hvu) ▸ hwT)
      · push Not at hcov
        have hvT : v ∈ T :=
          Finset.mem_union_right S (Finset.mem_filter.mpr ⟨mem_wordsOfLen_iff.mpr hvL, hcov⟩)
        exact hcomp.elim (fun huv => hu (hins u (Or.inl rfl) v (Or.inr hvT) huv ▸ hvT))
          (fun hvu => hu (hins v (Or.inr hvT) u (Or.inl rfl) hvu ▸ hvT))
    by_cases hule : u.length ≤ L
    · obtain ⟨a₀⟩ := hNe
      exact hkill (u ++ List.replicate (L - u.length) a₀)
        (by simp only [List.length_append, List.length_replicate]; omega)
        (Or.inl (List.prefix_append u _))
    · exact hkill (u.take L) (List.length_take_of_le (by omega)) (Or.inr (List.take_prefix L u))
  exact ⟨T, Finset.subset_union_left, hTmax_pf,
    isMaximalCode_of_kraft_eq_one (hTpf.isUniquelyDecodable hTε)
      ((isMaximalPrefixCode_iff_kraft_eq_one hTpf hTε).mp hTmax_pf)⟩

/-! ### Checked boundary and maximality witnesses -/

-- Maximal binary prefix code `{0, 10, 11}`: Kraft sum is `1/2 + 1/4 + 1/4 = 1`.
private example :
    IsMaximalCode (({[false], [true, false], [true, true]} : Finset (List Bool)) :
      Set (List Bool)) := by
  have hud : IsUniquelyDecodable
      (({[false], [true, false], [true, true]} : Finset (List Bool)) : Set (List Bool)) :=
    IsPrefixFree.isUniquelyDecodable (by decide) (by decide)
  refine isMaximalCode_of_kraft_eq_one hud ?_
  norm_num [Finset.sum_insert, Finset.sum_singleton]

-- Non-maximal binary prefix code `{0, 10}`: Kraft sum is `3/4 < 1`.
private example :
    ¬ IsMaximalCode (({[false], [true, false]} : Finset (List Bool)) : Set (List Bool)) := by
  have hud : IsUniquelyDecodable
      (({[false], [true, false]} : Finset (List Bool)) : Set (List Bool)) :=
    IsPrefixFree.isUniquelyDecodable (by decide) (by decide)
  rw [isMaximalCode_iff_kraft_eq_one hud]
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
