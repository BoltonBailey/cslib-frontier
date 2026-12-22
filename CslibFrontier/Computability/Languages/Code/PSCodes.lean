/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import CslibFrontier.Computability.Languages.Code.NCodes
public import CslibFrontier.Foundations.Combinatorics.Words.Power
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Combinatorics.Words.Conjugacy
import CslibFrontier.Computability.Languages.SardinasPatterson

/-!
# `n`-ps-codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 550–551], following Ito,
Jürgensen, Shyr and Thierrin, call a language an *`n`-ps-code* if each of its subsets with at most
`n` elements is prefix-free or suffix-free. Unlike the hierarchy of `n`-codes, this hierarchy
collapses at `n = 4`.

Following `InformationTheory.IsPrefixFree` and `Cslib.Language.IsSuffixFree`, the predicate
`IsNPSCode` does not exclude the empty word `[]` (in particular, `{[]}` is an `n`-ps-code for every
`n`). In the source, languages are taken over nonempty words `A⁺`; accordingly, the inclusion of
`n`-ps-codes in `n`-codes (`IsNPSCode.isNCode`) assumes `[] ∉ L`. Anti-commutativity `(C_ac)`
(`u ++ v = v ++ u → u = v`, defined on p. 549) is proved for every `2`-ps-code without that
assumption (`{[]}` satisfies both `IsNPSCode 2` and `(C_ac)` while not being uniquely decodable).

The strict inclusion `𝓛_{4-ps} ⊊ 𝓛_{3-ps}` is taken from the source's Fig. 7.2 (p. 561); the
explicit witness `{00, 001, 11, 011}` used here is this formalization's own and does not appear on
p. 551.

On p. 551 the source also introduces *g-3-ps-codes* by condition `(C_{g-3-ps})`, citing [49], and
claims `𝓛_{3-ps} ⊊ 𝓛_{g-3-ps} ⊊ 𝓛_{2-ps}`. As printed, `(C_{g-3-ps})` forbids, in a `2`-ps-code,
three distinct words `u, v, w` with `{u, v}` `D_p`-dependent and `{v, w}` `D_s`-dependent;
`isNPSCode_three_iff` shows that this is exactly the class of `3`-ps-codes. So the strict inclusion
`𝓛_{3-ps} ⊊ 𝓛_{g-3-ps}` fails for the condition as printed; the condition of [49] (Ito, Jürgensen,
Shyr and Thierrin, 1989), which was not consulted, is not formalized, and no separate predicate is
introduced for the printed one.

## Main definitions

* `Cslib.Language.IsNPSCode`: every finite subset with at most `n` elements is prefix-free or
  suffix-free.

## Main results

* `Cslib.Language.isNPSCode_iff_of_four_le`: for `n ≥ 4`, the `n`-ps-codes are exactly the
  prefix-free or suffix-free languages (`𝓛_{4-ps} = 𝓛_p ∪ 𝓛_s`).
* `Cslib.Language.IsNPSCode.exists_prefix_suffix_decomposition`: every `3`-ps-code is the disjoint
  union of a prefix-free language and a suffix-free language.
* `Cslib.Language.isNPSCode_two_iff`: a language is a `2`-ps-code iff no word of it is both a
  proper prefix and a proper suffix of another word of it (condition `(C_d)`).
* `Cslib.Language.isNPSCode_three_iff`: a language is a `3`-ps-code iff it is a `2`-ps-code with
  no three distinct words `u, v, w` such that `u, v` are prefix-comparable and `v, w` are
  suffix-comparable (condition `(C_{g-3-ps})` as printed).
* `Cslib.Language.isNPSCode_two_iff_forall_wordPow`: a language is a `2`-ps-code iff it contains
  no two words `(ab)ᵏa` and `(ab)ᵏ⁺¹a` with `ab` nonempty.
* `Cslib.Language.isNPSCode_three_iff_forall_append`: a language is a `3`-ps-code iff it is a
  `2`-ps-code avoiding two explicit patterns on three words (this formalization's own
  characterization, used to decide the property for regular languages).
* `Cslib.Language.IsNPSCode.isNCode`: every `n`-ps-code of nonempty words is an `n`-code.
* `Cslib.Language.IsNPSCode.two_anticommutative`: every `2`-ps-code satisfies anti-commutativity
  `u ++ v = v ++ u → u = v` (condition `(C_ac)`).
* `Cslib.Language.zero_zeroOneZero_isNCode_two_not_isNPSCode`,
  `Cslib.Language.prefix_union_suffix_not_isNPSCode`,
  `Cslib.Language.exists_isNPSCode_two_not_prefix_union_suffix`,
  `Cslib.Language.exists_isNPSCode_two_not_three`,
  `Cslib.Language.exists_isNPSCode_three_not_four`: separating examples over `Bool` (with
  `0 = false`, `1 = true`): `{0, 010}` is a `2`-code but not a `2`-ps-code; `{10, 010} ∪
  {0, 1}` is the union of a prefix-free language and a suffix-free language but is not a
  `2`-ps-code; `0⁺1⁺` witnesses a `2`-ps-code of nonempty words that is not the union of a
  prefix-free language and a suffix-free language, hence not a `3`-ps-code; and
  `{00, 001, 11, 011}`, this formalization's own witness for the strict inclusion of Fig. 7.2,
  p. 561, is a `3`-ps-code of nonempty words that is not a `4`-ps-code.
* `Cslib.Language.isNPSCode_three_incomparable_isUniquelyDecodable`: the `3`-ps-codes and the
  codes are incomparable; with `IsNPSCode.isNCode` this gives `𝓛_{3-ps} ⊊ 𝓛_{3-code}`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*}

/-- A language is an *`n`-ps-code* if each of its subsets with at most `n` elements is prefix-free
or suffix-free [JurgensenKonstantinidis1997, §6, condition `(C_{n-ps})`]. Following
`InformationTheory.IsPrefixFree` and `Cslib.Language.IsSuffixFree`, this predicate does not exclude
the empty word `[]` (in particular, `{[]}` is an `n`-ps-code for every `n`). -/
def IsNPSCode (n : ℕ) (L : Set (List α)) : Prop :=
  ∀ F : Finset (List α), (F : Set (List α)) ⊆ L → F.card ≤ n →
    IsPrefixFree (F : Set (List α)) ∨ IsSuffixFree (F : Set (List α))

/-- Every `n`-ps-code is an `m`-ps-code for any `m ≤ n`. -/
theorem IsNPSCode.of_le {m n : ℕ} {L : Set (List α)} (h : IsNPSCode n L) (hmn : m ≤ n) :
    IsNPSCode m L :=
  fun F hF hc => h F hF (hc.trans hmn)

/-- Every subset of an `n`-ps-code is an `n`-ps-code. -/
theorem IsNPSCode.anti {n : ℕ} {L L' : Set (List α)} (h : IsNPSCode n L) (hL : L' ⊆ L) :
    IsNPSCode n L' :=
  fun F hF hc => h F (hF.trans hL) hc

/-- Every prefix-free language is an `n`-ps-code for every `n`. -/
theorem isNPSCode_of_isPrefixFree {n : ℕ} {L : Set (List α)} (h : IsPrefixFree L) :
    IsNPSCode n L :=
  fun _ hF _ => Or.inl (h.anti hF)

/-- Every suffix-free language is an `n`-ps-code for every `n`. -/
theorem isNPSCode_of_isSuffixFree {n : ℕ} {L : Set (List α)} (h : IsSuffixFree L) :
    IsNPSCode n L :=
  fun _ hF _ => Or.inr (h.anti hF)

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** For `n ≥ 4`, the `n`-ps-codes are exactly the
languages that are prefix-free or suffix-free. -/
theorem isNPSCode_iff_of_four_le {n : ℕ} (hn : 4 ≤ n) {L : Set (List α)} :
    IsNPSCode n L ↔ IsPrefixFree L ∨ IsSuffixFree L := by
  classical
  refine ⟨fun h => ?_, fun h => h.elim isNPSCode_of_isPrefixFree isNPSCode_of_isSuffixFree⟩
  by_contra hcon
  simp only [not_or, IsPrefixFree, IsSuffixFree, not_forall] at hcon
  obtain ⟨⟨a, ha, b, hb, hab, hne⟩, ⟨c, hc, d, hd, hcd, hne'⟩⟩ := hcon
  have hsub : (({a, b, c, d} : Finset (List α)) : Set (List α)) ⊆ L := by
    simp [Set.insert_subset_iff, ha, hb, hc, hd]
  rcases h _ hsub ((Finset.card_le_four).trans hn) with hp | hs
  · exact hne (hp a (by simp) b (by simp) hab)
  · exact hne' (hs c (by simp) d (by simp) hcd)

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** Every `3`-ps-code is the disjoint union of a
prefix-free language and a suffix-free language: the words not comparable in the prefix order with
another word form a prefix-free set, and the remaining words form a suffix-free set. -/
theorem IsNPSCode.exists_prefix_suffix_decomposition {L : Set (List α)} (h : IsNPSCode 3 L) :
    ∃ P S : Set (List α), Disjoint P S ∧ P ∪ S = L ∧ IsPrefixFree P ∧ IsSuffixFree S := by
  classical
  let P := {u ∈ L | ∀ v ∈ L, v ≠ u → ¬u <+: v ∧ ¬v <+: u}
  refine ⟨P, L \ P, Set.disjoint_sdiff_right, Set.union_sdiff_cancel fun _ hu => hu.1,
    fun x hx y hy hxy => ?_, fun a ha b hb hab => ?_⟩
  · by_contra hne
    exact (hx.2 y hy.1 (Ne.symm hne)).1 hxy
  · by_contra hne
    have hpa : ¬a ∈ P := ha.2
    simp only [P, Set.mem_ofPred_eq, ha.1, true_and, not_forall, not_and_or, not_not] at hpa
    obtain ⟨c, hc, hca, hrel⟩ := hpa
    have hsub : (({a, b, c} : Finset (List α)) : Set (List α)) ⊆ L := by
      simp [Set.insert_subset_iff, ha.1, hb.1, hc]
    rcases h _ hsub Finset.card_le_three with hp | hs
    · rcases hrel with hac | hca'
      · exact hca (hp a (by simp) c (by simp) hac).symm
      · exact hca (hp c (by simp) a (by simp) hca')
    · exact hne (hs a (by simp) b (by simp) hab)

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_d)`]** A language is a `2`-ps-code iff no
word of it is both a proper prefix and a proper suffix of another word of it. -/
theorem isNPSCode_two_iff {L : Set (List α)} :
    IsNPSCode 2 L ↔ ∀ u ∈ L, ∀ v ∈ L, u <+: v → u <:+ v → u = v := by
  classical
  constructor
  · intro h u hu v hv hp hs
    have hsub : (({u, v} : Finset (List α)) : Set (List α)) ⊆ L := by
      simp [Set.insert_subset_iff, hu, hv]
    rcases h _ hsub Finset.card_le_two with hpf | hsf
    · exact hpf u (by simp) v (by simp) hp
    · exact hsf u (by simp) v (by simp) hs
  · intro h F hF hc
    by_contra hcon
    simp only [not_or, IsPrefixFree, IsSuffixFree, not_forall] at hcon
    obtain ⟨⟨x, hx, y, hy, hxy, hne⟩, ⟨x', hx', y', hy', hxy', hne'⟩⟩ := hcon
    have hF2 : F = {x, y} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, Finset.mem_coe.mp hx, Finset.mem_coe.mp hy])
      (hc.trans (Finset.card_pair hne).ge)).symm
    rw [hF2] at hx' hy'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact hne' rfl
    · exact hne (h x' (hF hx) y' (hF hy) hxy hxy')
    · exact hne (hxy.eq_of_length (le_antisymm hxy.length_le hxy'.length_le))
    · exact hne' rfl

/-- **[JurgensenKonstantinidis1997, §6, p. 551; condition `(C_ac)`, p. 549]** Every `2`-ps-code
is anti-commutative: distinct words of it do not commute (`u ++ v = v ++ u → u = v`).

Over nonempty words (`[] ∉ L`), condition `(C_ac)` characterizes `2`-codes
(`isNCode_two_iff`), and `IsNPSCode.isNCode` gives the `2`-code property directly; when `[]` is
permitted, `{[]}` satisfies both `IsNPSCode 2` and `(C_ac)` without being uniquely decodable. -/
theorem IsNPSCode.two_anticommutative {L : Set (List α)} (h : IsNPSCode 2 L) {u v : List α}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ++ v = v ++ u) : u = v := by
  have h2 := isNPSCode_two_iff.mp h
  wlog hle : u.length ≤ v.length generalizing u v
  · exact (this hv hu huv.symm (by omega)).symm
  refine h2 u hu v hv ?_ ?_
  · exact List.prefix_of_prefix_length_le (huv ▸ List.prefix_append u v)
      (List.prefix_append v u) hle
  · exact List.suffix_of_suffix_length_le (List.suffix_append v u)
      (huv ▸ List.suffix_append u v) hle

/-- If two distinct words of a `2`-ps-code are comparable in the prefix order, they are not
comparable in the suffix order. -/
private theorem IsNPSCode.not_prefix_comparable_and_suffix_comparable {L : Set (List α)}
    (h : IsNPSCode 2 L) {u v : List α} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v)
    (hp : u <+: v ∨ v <+: u) (hs : u <:+ v ∨ v <:+ u) : False := by
  have h2 := isNPSCode_two_iff.mp h
  rcases hp with hp | hp <;> rcases hs with hs | hs
  · exact huv (h2 u hu v hv hp hs)
  · exact huv (hp.eq_of_length (le_antisymm hp.length_le hs.length_le))
  · exact huv (hp.eq_of_length (le_antisymm hp.length_le hs.length_le)).symm
  · exact huv (h2 v hv u hu hp hs).symm

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_{g-3-ps})`, p. 551]** A language is a
`3`-ps-code iff it is a `2`-ps-code with no three distinct words `u, v, w` such that `u, v` are
comparable in the prefix order (`{u, v}` is `D_p`-dependent) and `v, w` are comparable in the
suffix order (`{v, w}` is `D_s`-dependent).

The right-hand side is the independence condition of `(C_{g-3-ps})` as printed on p. 551, so the
printed condition defines exactly the `3`-ps-codes, and the strict inclusion
`𝓛_{3-ps} ⊊ 𝓛_{g-3-ps}` claimed on the same page fails for the condition as printed. -/
theorem isNPSCode_three_iff {L : Set (List α)} :
    IsNPSCode 3 L ↔ IsNPSCode 2 L ∧ ∀ u ∈ L, ∀ v ∈ L, ∀ w ∈ L, u ≠ v → v ≠ w → u ≠ w →
      (u <+: v ∨ v <+: u) → ¬(v <:+ w ∨ w <:+ v) := by
  classical
  constructor
  · refine fun h => ⟨h.of_le (by omega), fun u hu v hv w hw huv hvw huw hp hs => ?_⟩
    have hsub : (({u, v, w} : Finset (List α)) : Set (List α)) ⊆ L := by
      simp [Set.insert_subset_iff, hu, hv, hw]
    rcases h _ hsub Finset.card_le_three with hpf | hsf
    · rcases hp with hp | hp
      · exact huv (hpf u (by simp) v (by simp) hp)
      · exact huv (hpf v (by simp) u (by simp) hp).symm
    · rcases hs with hs | hs
      · exact hvw (hsf v (by simp) w (by simp) hs)
      · exact hvw (hsf w (by simp) v (by simp) hs).symm
  · rintro ⟨h2, h3⟩ F hF hc
    have key : ∀ u ∈ L, ∀ v ∈ L, ∀ w ∈ L, u ≠ v → v ≠ w → (u <+: v ∨ v <+: u) →
        (v <:+ w ∨ w <:+ v) → False := fun u hu v hv w hw huv hvw hp hs => by
      by_cases huw : u = w
      · subst huw
        exact h2.not_prefix_comparable_and_suffix_comparable hu hv huv hp hs.symm
      · exact h3 u hu v hv w hw huv hvw huw hp hs
    by_contra hcon
    simp only [not_or, IsPrefixFree, IsSuffixFree, not_forall] at hcon
    obtain ⟨⟨x, hx, y, hy, hxy, hne⟩, ⟨x', hx', y', hy', hxy', hne'⟩⟩ := hcon
    have hshare : x' = x ∨ x' = y ∨ y' = x ∨ y' = y := by
      by_contra hns
      simp only [not_or] at hns
      obtain ⟨h1, h2, h3, h4⟩ := hns
      have hsub : ({x, y, x', y'} : Finset (List α)) ⊆ F := by
        simp [Finset.insert_subset_iff, Finset.mem_coe.mp hx, Finset.mem_coe.mp hy,
          Finset.mem_coe.mp hx', Finset.mem_coe.mp hy']
      have := (Finset.card_le_card hsub).trans hc
      rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm h1, Ne.symm h3]),
        Finset.card_insert_of_notMem (by simp [Ne.symm h2, Ne.symm h4]),
        Finset.card_pair hne'] at this
      omega
    rcases hshare with rfl | rfl | rfl | rfl
    · exact key y (hF hy) x' (hF hx) y' (hF hy') (Ne.symm hne) hne' (Or.inr hxy) (Or.inl hxy')
    · exact key x (hF hx) x' (hF hy) y' (hF hy') hne hne' (Or.inl hxy) (Or.inl hxy')
    · exact key y (hF hy) y' (hF hx) x' (hF hx') (Ne.symm hne) (Ne.symm hne') (Or.inr hxy)
        (Or.inr hxy')
    · exact key x (hF hx) y' (hF hy) x' (hF hx') hne (Ne.symm hne') (Or.inl hxy) (Or.inr hxy')

/-- In a `3`-ps-code, no word `v` has a distinct word `u` comparable with it in the prefix order
and a distinct word `w` comparable with it in the suffix order. Unlike `isNPSCode_three_iff`,
`u ≠ w` is not assumed. -/
private theorem IsNPSCode.three_false {L : Set (List α)} (h : IsNPSCode 3 L) {u v w : List α}
    (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L) (huv : u ≠ v) (hvw : v ≠ w)
    (hp : u <+: v ∨ v <+: u) (hs : v <:+ w ∨ w <:+ v) : False := by
  obtain ⟨h2, h3⟩ := isNPSCode_three_iff.mp h
  by_cases huw : u = w
  · subst huw
    exact h2.not_prefix_comparable_and_suffix_comparable hu hv huv hp hs.symm
  · exact h3 u hu v hv w hw huv hvw huw hp hs

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_d)`, p. 551]** A language is a `2`-ps-code
iff it contains no two words `(ab)ᵏa` and `(ab)ᵏ⁺¹a` with `ab` nonempty. By Lyndon's theorem
(`Cslib.Combinatorics.Words.exists_of_append_eq_append`), these are exactly the pairs `u ≠ v`
with `v = ux = yu` of condition `(C_d)` (`isNPSCode_two_iff`). -/
theorem isNPSCode_two_iff_forall_wordPow {L : Set (List α)} :
    IsNPSCode 2 L ↔ ∀ a b : List α, a ++ b ≠ [] → ∀ k : ℕ,
      Combinatorics.Words.wordPow (a ++ b) k ++ a ∈ L →
        Combinatorics.Words.wordPow (a ++ b) (k + 1) ++ a ∉ L := by
  rw [isNPSCode_two_iff]
  constructor
  · intro h a b hab k hu hv
    have heq := h _ hu _ hv ⟨b ++ a, by rw [Combinatorics.Words.wordPow_succ]; simp⟩
      ⟨a ++ b, by rw [Combinatorics.Words.wordPow_succ']; simp⟩
    rw [Combinatorics.Words.wordPow_succ] at heq
    have := congrArg List.length heq
    have hpos := List.length_pos_iff.mpr hab
    simp only [List.length_append] at this hpos
    omega
  · rintro h u hu v hv ⟨x, rfl⟩ ⟨y, hy⟩
    by_contra hne
    have hy0 : y ≠ [] := by
      rintro rfl
      simp only [List.nil_append] at hy
      exact hne hy
    obtain ⟨a, b, k, rfl, rfl, rfl⟩ := Combinatorics.Words.exists_of_append_eq_append hy0 hy
    refine h a b hy0 k hu ?_
    rw [Combinatorics.Words.wordPow_succ]
    simpa only [List.append_assoc] using hv

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** A language is a `3`-ps-code iff it is a
`2`-ps-code and no words `x, y, z` show one of the following patterns:

* `x`, `z` and `xyz` lie in `L`, where `xy` and `yz` are nonempty (`x` is a proper prefix and `z`
  a proper suffix of `xyz`);
* `x`, `z` are nonempty and three of the four words `y`, `xy`, `yz`, `xyz` lie in `L`.

Each pattern exhibits a word `v ∈ L` with a distinct word of `L` comparable with it in the prefix
order and another distinct word of `L` comparable with it in the suffix order, which is the
condition of `isNPSCode_three_iff`; conversely, every such triple has one of these shapes. This
characterization is this formalization's own; it underlies the decision procedure for regular
languages. -/
theorem isNPSCode_three_iff_forall_append {L : Set (List α)} :
    IsNPSCode 3 L ↔ IsNPSCode 2 L ∧ ∀ x y z : List α,
      (x ++ y ≠ [] → y ++ z ≠ [] → x ∈ L → z ∈ L → x ++ y ++ z ∉ L) ∧
      (x ≠ [] → z ≠ [] → y ∈ L → x ++ y ++ z ∈ L → x ++ y ∉ L ∧ y ++ z ∉ L) ∧
      (x ≠ [] → z ≠ [] → x ++ y ∈ L → y ++ z ∈ L → y ∉ L ∧ x ++ y ++ z ∉ L) := by
  have hl : ∀ {s t : List α}, s.length ≠ t.length → s ≠ t := fun h e => h (congrArg _ e)
  constructor
  · intro h
    refine ⟨h.of_le (by omega), fun x y z => ⟨fun hxy hyz hx hz hv => ?_,
      fun hx hz hy hv => ?_, fun hx hz hu hw => ?_⟩⟩
    · have h1 := List.length_pos_iff.mpr hxy
      have h2 := List.length_pos_iff.mpr hyz
      simp only [List.length_append] at h1 h2
      exact h.three_false hx hv hz (hl (by simp only [List.length_append]; omega))
        (hl (by simp only [List.length_append]; omega)) (Or.inl ⟨y ++ z, by simp⟩)
        (Or.inr ⟨x ++ y, by simp⟩)
    · have h1 := List.length_pos_iff.mpr hx
      have h2 := List.length_pos_iff.mpr hz
      refine ⟨fun hu => ?_, fun hu => ?_⟩
      · exact h.three_false hv hu hy (hl (by simp only [List.length_append]; omega))
          (hl (by simp only [List.length_append]; omega)) (Or.inr ⟨z, by simp⟩)
          (Or.inr ⟨x, rfl⟩)
      · exact h.three_false hy hu hv (hl (by simp only [List.length_append]; omega))
          (hl (by simp only [List.length_append]; omega)) (Or.inl ⟨z, rfl⟩)
          (Or.inl ⟨x, by simp⟩)
    · have h1 := List.length_pos_iff.mpr hx
      have h2 := List.length_pos_iff.mpr hz
      refine ⟨fun hy => ?_, fun hv => ?_⟩
      · exact h.three_false hw hy hu (hl (by simp only [List.length_append]; omega))
          (hl (by simp only [List.length_append]; omega)) (Or.inr ⟨z, rfl⟩)
          (Or.inl ⟨x, rfl⟩)
      · exact h.three_false hu hv hw (hl (by simp only [List.length_append]; omega))
          (hl (by simp only [List.length_append]; omega)) (Or.inl ⟨z, by simp⟩)
          (Or.inr ⟨x, by simp⟩)
  · rintro ⟨h2, h⟩
    refine isNPSCode_three_iff.mpr ⟨h2, fun u hu v hv w hw huv hvw _ hp hs => ?_⟩
    rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have ht : t ≠ [] := by rintro rfl; simp at huv
      rcases hs with ⟨s, rfl⟩ | ⟨s, hs⟩
      · have hs0 : s ≠ [] := by rintro rfl; simp at hvw
        exact ((h s u t).2.1 hs0 ht hu (by simpa using hw)).2 hv
      · have hs0 : s ≠ [] := by rintro rfl; simp at hs; exact hvw hs.symm
        rcases List.append_eq_append_iff.mp hs.symm with ⟨a, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
        · exact (h u a w).1 (by simpa using hs0) (by simpa using ht) hu hw
            (by simpa using hv)
        · exact ((h s c t).2.2 hs0 ht hu hw).2 (by simpa using hv)
    · have ht : t ≠ [] := by rintro rfl; simp at huv
      rcases hs with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · have hs0 : s ≠ [] := by rintro rfl; simp at hvw
        exact ((h s v t).2.2 hs0 ht hw hu).1 hv
      · have hs0 : s ≠ [] := by rintro rfl; simp at hvw
        exact ((h s w t).2.1 hs0 ht hw (by simpa using hu)).1 hv

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** Every `n`-ps-code of nonempty words is an
`n`-code: each of its subsets with at most `n` elements is prefix-free or suffix-free, hence a code.
For `n = 2` this is the source's "every 2-ps-code is a 2-code"; for `n = 3` it is the inclusion
`𝓛_{3-ps} ⊆ 𝓛_{3-code}`. -/
theorem IsNPSCode.isNCode {n : ℕ} {L : Set (List α)} (h : IsNPSCode n L) (hε : [] ∉ L) :
    IsNCode n L := fun F hF hc =>
  (h F hF hc).elim (fun hp => hp.isUniquelyDecodable fun h' => hε (hF h'))
    (fun hs => hs.isUniquelyDecodable fun h' => hε (hF h'))

/-! ### Examples over `Bool` -/

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** `{0, 010}` is a `2`-code but not a
`2`-ps-code, so `𝓛_{2-ps} ⊊ 𝓛_{2-code}` (with `IsNPSCode.isNCode`). -/
theorem zero_zeroOneZero_isNCode_two_not_isNPSCode :
    IsNCode 2 ({[false], [false, true, false]} : Set (List Bool)) ∧
    ¬IsNPSCode 2 ({[false], [false, true, false]} : Set (List Bool)) := by
  refine ⟨isNCode_two_iff.mpr ⟨by simp, ?_⟩, fun h => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl) <;> decide
  · have := isNPSCode_two_iff.mp h [false] (by simp) [false, true, false] (by simp)
      (by decide) (by decide)
    simp at this

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** The union of the prefix-free language
`{10, 010}` and the suffix-free language `{0, 1}` is not a `2`-ps-code. -/
theorem prefix_union_suffix_not_isNPSCode :
    IsPrefixFree ({[true, false], [false, true, false]} : Set (List Bool)) ∧
    IsSuffixFree ({[false], [true]} : Set (List Bool)) ∧
    ¬IsNPSCode 2 (({[true, false], [false, true, false]} : Set (List Bool)) ∪
      {[false], [true]}) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp only [IsPrefixFree, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl) <;> decide
  · simp only [IsSuffixFree, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl) <;> decide
  · have := isNPSCode_two_iff.mp h [false] (by simp) [false, true, false] (by simp)
      (by decide) (by decide)
    simp at this

/-- The language `0⁺1⁺ = {0^m 1^n | m, n ≥ 1}` over `Bool`. -/
private def zeroPlusOnePlus : Set (List Bool) :=
  {w | ∃ m n, 0 < m ∧ 0 < n ∧ w = List.replicate m false ++ List.replicate n true}

private theorem prefix_replicate_append {a b : α} (hab : a ≠ b) {m n p q : ℕ} (hn : 0 < n)
    (hq : 0 < q) (h : List.replicate m a ++ List.replicate n b <+: List.replicate p a ++
      List.replicate q b) : m = p ∧ n ≤ q := by
  obtain ⟨t, ht⟩ := h
  rcases lt_trichotomy m p with hmp | rfl | hpm
  · have := congrArg (·[m]?) ht
    exact (hab (by simpa [List.getElem?_append, hmp, hn] using this.symm)).elim
  · simp only [List.append_assoc, List.append_cancel_left_eq] at ht
    have := congrArg List.length ht
    simp only [List.length_append, List.length_replicate] at this
    exact ⟨rfl, by omega⟩
  · have := congrArg (·[p]?) ht
    exact (hab (by simpa [List.getElem?_append, hpm, hq] using this)).elim

private theorem isNPSCode_two_zeroPlusOnePlus : IsNPSCode 2 zeroPlusOnePlus := by
  refine isNPSCode_two_iff.mpr ?_
  rintro _ ⟨m, n, hm, hn, rfl⟩ _ ⟨p, q, hp, hq, rfl⟩ hpre hsuf
  obtain ⟨rfl, -⟩ := prefix_replicate_append Bool.false_ne_true hn hq hpre
  rw [← List.reverse_prefix] at hsuf
  simp only [List.reverse_append, List.reverse_replicate] at hsuf
  obtain ⟨rfl, -⟩ := prefix_replicate_append (Bool.false_ne_true).symm hm hp hsuf
  rfl

private theorem not_exists_prefix_suffix_decomposition_zeroPlusOnePlus :
    ¬∃ P S : Set (List Bool), P ∪ S = zeroPlusOnePlus ∧ IsPrefixFree P ∧ IsSuffixFree S := by
  rintro ⟨P, S, hPS, hP, hS⟩
  have hw : ∀ a b, 0 < a → 0 < b →
      List.replicate a false ++ List.replicate b true ∈ P ∨
        List.replicate a false ++ List.replicate b true ∈ S := fun a b ha hb => by
    rw [← Set.mem_union, hPS]
    exact ⟨a, b, ha, hb, rfl⟩
  have np : ∀ x y, x ∈ P → y ∈ P → x <+: y → x ≠ y → False :=
    fun x y hx hy hxy hne => hne (hP x hx y hy hxy)
  have ns : ∀ x y, x ∈ S → y ∈ S → x <:+ y → x ≠ y → False :=
    fun x y hx hy hxy hne => hne (hS x hx y hy hxy)
  rcases hw 1 1 (by decide) (by decide) with h11 | h11
  · have h12 := (hw 1 2 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h11 h (by decide) (by decide)
    have h22 := (hw 2 2 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h12 h (by decide) (by decide)
    have h21 := (hw 2 1 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h h22 (by decide) (by decide)
    have h32 := (hw 3 2 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h12 h (by decide) (by decide)
    have h31 := (hw 3 1 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h h32 (by decide) (by decide)
    exact ns _ _ h21 h31 (by decide) (by decide)
  · have h21 := (hw 2 1 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h11 h (by decide) (by decide)
    have h22 := (hw 2 2 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h21 h (by decide) (by decide)
    have h12 := (hw 1 2 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h h22 (by decide) (by decide)
    have h23 := (hw 2 3 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h21 h (by decide) (by decide)
    have h13 := (hw 1 3 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h h23 (by decide) (by decide)
    exact np _ _ h12 h13 (by decide) (by decide)

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** There exists a binary `2`-ps-code of nonempty
words (witnessed by `0⁺1⁺`) that is not the union of a prefix-free language and a suffix-free
language. -/
theorem exists_isNPSCode_two_not_prefix_union_suffix :
    ∃ L : Set (List Bool), IsNPSCode 2 L ∧ [] ∉ L ∧
      ¬∃ P S : Set (List Bool), P ∪ S = L ∧ IsPrefixFree P ∧ IsSuffixFree S :=
  ⟨zeroPlusOnePlus, isNPSCode_two_zeroPlusOnePlus,
    fun ⟨m, _, hm, _, h⟩ => by simp [hm.ne'] at h,
    not_exists_prefix_suffix_decomposition_zeroPlusOnePlus⟩

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** There exists a binary `2`-ps-code of nonempty
words (witnessed by `0⁺1⁺`) that is not a `3`-ps-code, so `𝓛_{3-ps} ⊊ 𝓛_{2-ps}`. -/
theorem exists_isNPSCode_two_not_three :
    ∃ L : Set (List Bool), IsNPSCode 2 L ∧ [] ∉ L ∧ ¬IsNPSCode 3 L := by
  obtain ⟨L, h2, hε, hdec⟩ := exists_isNPSCode_two_not_prefix_union_suffix
  exact ⟨L, h2, hε, fun h3 => by
    obtain ⟨P, S, -, hPS, hP, hS⟩ := h3.exists_prefix_suffix_decomposition
    exact hdec ⟨P, S, hPS, hP, hS⟩⟩

/-- The language `{00, 001, 11, 011}`: one prefix pair and one disjoint suffix pair. -/
private def psExample : Set (List Bool) :=
  {[false, false], [false, false, true], [true, true], [false, true, true]}

private theorem psExample_prefix : ∀ x ∈ psExample, ∀ y ∈ psExample, x <+: y →
    x = y ∨ (x = [false, false] ∧ y = [false, false, true]) := by
  simp only [psExample, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide

private theorem psExample_suffix : ∀ x ∈ psExample, ∀ y ∈ psExample, x <:+ y →
    x = y ∨ (x = [true, true] ∧ y = [false, true, true]) := by
  simp only [psExample, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide

/-- **[JurgensenKonstantinidis1997, Fig. 7.2, p. 561]** There exists a binary `3`-ps-code of
nonempty words that is not a `4`-ps-code, so `𝓛_{4-ps} ⊊ 𝓛_{3-ps}`. The explicit witness
`{00, 001, 11, 011}` is this formalization's own; it is not taken from the source. -/
theorem exists_isNPSCode_three_not_four :
    ∃ L : Set (List Bool), IsNPSCode 3 L ∧ [] ∉ L ∧ ¬IsNPSCode 4 L := by
  classical
  refine ⟨psExample, fun F hF hc => ?_, by simp [psExample], fun h => ?_⟩
  · by_cases hp : [false, false] ∈ F ∧ [false, false, true] ∈ F
    · refine Or.inr fun x hx y hy hxy => ?_
      rcases psExample_suffix x (hF hx) y (hF hy) hxy with h | ⟨rfl, rfl⟩
      · exact h
      · have hsub : ({[false, false], [false, false, true], [true, true],
            [false, true, true]} : Finset (List Bool)) ⊆ F := by
          simp [Finset.insert_subset_iff, hp.1, hp.2, Finset.mem_coe.mp hx, Finset.mem_coe.mp hy]
        have := (Finset.card_le_card hsub).trans hc
        simp at this
    · refine Or.inl fun x hx y hy hxy => ?_
      rcases psExample_prefix x (hF hx) y (hF hy) hxy with h | ⟨rfl, rfl⟩
      · exact h
      · exact absurd ⟨hx, hy⟩ hp
  · rcases (isNPSCode_iff_of_four_le le_rfl).mp h with hp | hs
    · have := hp [false, false] (by simp [psExample]) [false, false, true]
        (by simp [psExample]) (by decide)
      simp at this
    · have := hs [true, true] (by simp [psExample]) [false, true, true]
        (by simp [psExample]) (by decide)
      simp at this

/-- The language `{0, 01, 11, 1011}`: a prefix pair and a suffix pair with no common word, yet
`0 · 1011 = 01 · 0 · 11`. -/
private def threePSNonCode : Finset (List Bool) :=
  {[false], [false, true], [true, true], [true, false, true, true]}

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** The `3`-ps-codes and the codes are
incomparable: `{0, 01, 11, 1011}` is a `3`-ps-code of nonempty words that is not a code, and
`{01, 011, 0011}` is a code that is not a `3`-ps-code. Together with `IsNPSCode.isNCode`, the second
witness (three words) gives `𝓛_{3-ps} ⊊ 𝓛_{3-code}`. Both witnesses are this formalization's own;
the source gives none. -/
theorem isNPSCode_three_incomparable_isUniquelyDecodable :
    (∃ L : Set (List Bool), IsNPSCode 3 L ∧ [] ∉ L ∧ ¬IsUniquelyDecodable L) ∧
    ∃ F : Finset (List Bool), F.card = 3 ∧ IsUniquelyDecodable (F : Set (List Bool)) ∧
      ¬IsNPSCode 3 (F : Set (List Bool)) := by
  refine ⟨⟨threePSNonCode, isNPSCode_three_iff.mpr ⟨isNPSCode_two_iff.mpr ?_, ?_⟩,
    by decide, by decide⟩, ⟨{[false, true], [false, true, true], [false, false, true, true]},
      by decide, by decide, fun h => ?_⟩⟩
  · simp only [threePSNonCode, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro u (rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl) <;> decide
  · simp only [threePSNonCode, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro u (rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl) w (rfl | rfl | rfl | rfl) <;>
      decide
  · rcases h _ subset_rfl (by decide) with hp | hs
    · exact absurd (hp [false, true] (by decide) [false, true, true] (by decide) ⟨[true], rfl⟩)
        (by decide)
    · exact absurd (hs [false, true, true] (by decide) [false, false, true, true] (by decide)
        ⟨[false], rfl⟩) (by decide)

end Cslib.Language
