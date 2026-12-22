/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.BifixMaximal
public import CslibFrontier.Computability.Languages.Code.NCodes
public import CslibFrontier.Computability.Languages.Code.PSCodes

/-!
# Maximal `n`-ps-codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §10, Theorem 10.3, p. 583] list
several facts about maximal `n`-ps-codes, citing [49] for the proofs. This file proves items
(a)–(e). The proofs are our own.

* (e) A maximal prefix code that is also a maximal suffix code is a maximal `3`-ps-code. A new
  nonempty word `w` is prefix-comparable with some `u ∈ L` and suffix-comparable with some
  `v ∈ L`, so `{u, v, w}` is neither prefix-free nor suffix-free.
* (a) A left dense language is a maximal `3`-ps-code iff it is a maximal prefix code (and
  dually). The source states this for prefix codes; here prefix-freeness is derived, since a left
  dense `3`-ps-code is prefix-free. The proof is the one for (e): left density supplies the word
  `v`.
* (b) A maximal prefix code that is suffix-free is a maximal suffix code iff it is a maximal
  `3`-ps-code (and dually). One direction is (e), the other is Lemma 10.1.
* (c) No `3`-ps-code is a maximal `2`-ps-code. Take two distinct words `u, v` of `L` with
  `|u| ≤ |v|`. Then `u` is not both a prefix and a suffix of `v`. If `u` is not a suffix of `v`,
  add `u c v`; otherwise add `v c u`, choosing the letter `c` so that the first word is not a
  suffix and the second is not a prefix of the new word. A word that is a proper prefix and a
  proper suffix of another one would then form a forbidden triple with `u` and `v`.
* (d) No `2`-ps-code is a maximal `2`-code. If some power `aᵉ` of a letter `a` lies in `L`, the
  primitive word `aᵉbaᵉ` can be added, because each of its positive powers has `aᵉ` as a proper
  prefix and suffix. Otherwise the letter `a` can be added.
* (d) Every maximal `2`-ps-code is dense. If no word of `L` contains `z` as a factor, an unbordered
  word containing `z` can be added.

Maximality is taken among sets of nonempty words, as in the source (languages are subsets of
`X⁺`), and is expressed by insertion of one nonempty word, as for `IsMaximalPrefixCode`. The source
defines density and right density on p. 582 but not left density. We take left density to be the
mirror image of right density: every word is a suffix of a word of `L`.

The source assumes a finite alphabet with at least two letters throughout (p. 522). Items (a),
(b) and (e) hold over any alphabet. Items (c) and (d) use two distinct letters, and fail over a
one-letter alphabet: there `{a}` is a `3`-ps-code, a maximal `2`-code and a maximal `2`-ps-code
that is not dense (checked below). Finiteness of the alphabet is never used.

## Main definitions

* `Cslib.Language.IsMaximalNPSCode`: an `n`-ps-code without `[]` that admits no strict
  `n`-ps-code superset of nonempty words.
* `Cslib.Language.IsMaximalNCode`: an `n`-code without `[]` that admits no strict `n`-code
  superset of nonempty words.
* `Cslib.Language.IsDenseLanguage`, `Cslib.Language.IsLeftDenseLanguage`,
  `Cslib.Language.IsRightDenseLanguage`: every word is a factor (suffix, prefix) of a word of the
  language.

## Main results

* `Cslib.Language.IsLeftDenseLanguage.isPrefixFree`,
  `Cslib.Language.IsRightDenseLanguage.isSuffixFree`: a left (right) dense `3`-ps-code is
  prefix-free (suffix-free).
* `Cslib.Language.IsLeftDenseLanguage.isMaximalNPSCode_three_iff`,
  `Cslib.Language.IsRightDenseLanguage.isMaximalNPSCode_three_iff`: Theorem 10.3(a).
* `Cslib.Language.IsMaximalPrefixCode.isMaximalSuffixCode_iff_isMaximalNPSCode_three`,
  `Cslib.Language.IsMaximalSuffixCode.isMaximalPrefixCode_iff_isMaximalNPSCode_three`:
  Theorem 10.3(b).
* `Cslib.Language.IsNPSCode.not_isMaximalNPSCode_two`: Theorem 10.3(c).
* `Cslib.Language.IsNPSCode.not_isMaximalNCode_two`,
  `Cslib.Language.IsMaximalNPSCode.isDenseLanguage`: Theorem 10.3(d).
* `Cslib.Language.IsMaximalPrefixCode.isMaximalNPSCode_three`: Theorem 10.3(e).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory Cslib.Combinatorics.Words

variable {α : Type*} {L : Set (List α)} {n : ℕ}

/-- An `n`-ps-code `L` (not containing `[]`) is *maximal* if no nonempty word outside `L` can be
added while keeping it an `n`-ps-code [JurgensenKonstantinidis1997, §10, p. 582]. -/
@[expose] def IsMaximalNPSCode (n : ℕ) (L : Set (List α)) : Prop :=
  IsNPSCode n L ∧ [] ∉ L ∧ ∀ w ∉ L, w ≠ [] → ¬IsNPSCode n (insert w L)

/-- An `n`-code `L` (not containing `[]`) is *maximal* if no nonempty word outside `L` can be
added while keeping it an `n`-code [JurgensenKonstantinidis1997, §10, p. 582]. -/
@[expose] def IsMaximalNCode (n : ℕ) (L : Set (List α)) : Prop :=
  IsNCode n L ∧ [] ∉ L ∧ ∀ w ∉ L, w ≠ [] → ¬IsNCode n (insert w L)

/-- A language is *dense* if every word is a factor of one of its words
[JurgensenKonstantinidis1997, §10, p. 582]. -/
@[expose] def IsDenseLanguage (L : Set (List α)) : Prop :=
  ∀ z : List α, ∃ w ∈ L, z <:+: w

/-- A language is *left dense* if every word is a suffix of one of its words. This mirrors the
right density of [JurgensenKonstantinidis1997, §10, p. 582]; the source does not define it. -/
@[expose] def IsLeftDenseLanguage (L : Set (List α)) : Prop :=
  ∀ z : List α, ∃ w ∈ L, z <:+ w

/-- A language is *right dense* if every word is a prefix of one of its words
[JurgensenKonstantinidis1997, §10, p. 582]. -/
@[expose] def IsRightDenseLanguage (L : Set (List α)) : Prop :=
  ∀ z : List α, ∃ w ∈ L, z <+: w

/-- If inserting `w` breaks the `r`-freeness of `L`, then `w` is `r`-comparable with a word of
`L`. With `r` the prefix (suffix) relation this covers prefix (suffix) codes. -/
private theorem exists_comparable_of_not_insert {r : List α → List α → Prop} {w : List α}
    (hL : ∀ x ∈ L, ∀ y ∈ L, r x y → x = y)
    (hw : ¬∀ x ∈ insert w L, ∀ y ∈ insert w L, r x y → x = y) :
    ∃ u ∈ L, r u w ∨ r w u := by
  simp only [not_forall] at hw
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hw
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hne
  · exact ⟨y, hy, Or.inr hxy⟩
  · exact ⟨x, hx, Or.inl hxy⟩
  · exact absurd (hL x hx y hy hxy) hne

/-- A `3`-ps-code without `[]` is maximal if every new nonempty word is prefix-comparable with
one of its words and suffix-comparable with one of its words. -/
private theorem isMaximalNPSCode_three_of_forall (hL : IsNPSCode 3 L) (h0 : [] ∉ L)
    (hp : ∀ w ∉ L, w ≠ [] → ∃ u ∈ L, u <+: w ∨ w <+: u)
    (hs : ∀ w ∉ L, w ≠ [] → ∃ v ∈ L, v <:+ w ∨ w <:+ v) : IsMaximalNPSCode 3 L := by
  classical
  refine ⟨hL, h0, fun w hw hw0 h => ?_⟩
  obtain ⟨u, hu, hpu⟩ := hp w hw hw0
  obtain ⟨v, hv, hsv⟩ := hs w hw hw0
  have huw : u ≠ w := fun e => hw (e ▸ hu)
  have hvw : v ≠ w := fun e => hw (e ▸ hv)
  rcases h {w, u, v} (by simp [Set.insert_subset_iff, hu, hv]) Finset.card_le_three with
    hpf | hsf
  · rcases hpu with h' | h'
    · exact huw (hpf u (by simp) w (by simp) h')
    · exact huw (hpf w (by simp) u (by simp) h').symm
  · rcases hsv with h' | h'
    · exact hvw (hsf v (by simp) w (by simp) h')
    · exact hvw (hsf w (by simp) v (by simp) h').symm

/-- A left dense `3`-ps-code is prefix-free: if `x ++ a :: t ∈ L` for some `x ∈ L`, then left
density gives a word of `L` with suffix `a :: x`, and these three words violate `IsNPSCode 3`. -/
theorem IsLeftDenseLanguage.isPrefixFree (hd : IsLeftDenseLanguage L) (h : IsNPSCode 3 L) :
    IsPrefixFree L := by
  classical
  rintro x hx _ hy ⟨_ | ⟨a, t⟩, rfl⟩
  · simp
  obtain ⟨w, hw, hxw⟩ := hd (a :: x)
  have hne : x ≠ w := fun e => by simpa [e] using hxw.length_le
  rcases h {x, x ++ a :: t, w} (by simp [Set.insert_subset_iff, hx, hy, hw])
    Finset.card_le_three with hpf | hsf
  · exact hpf x (by simp) _ (by simp) (List.prefix_append _ _)
  · exact absurd (hsf x (by simp) w (by simp) ((List.suffix_cons a x).trans hxw)) hne

/-- A right dense `3`-ps-code is suffix-free: if `a :: t ++ x ∈ L` for some `x ∈ L`, then right
density gives a word of `L` with prefix `x ++ [a]`, and these three words violate `IsNPSCode 3`. -/
theorem IsRightDenseLanguage.isSuffixFree (hd : IsRightDenseLanguage L) (h : IsNPSCode 3 L) :
    IsSuffixFree L := by
  classical
  rintro x hx _ hy ⟨_ | ⟨a, t⟩, rfl⟩
  · simp
  obtain ⟨w, hw, hxw⟩ := hd (x ++ [a])
  have hne : x ≠ w := fun e => by simpa [e] using hxw.length_le
  rcases h {x, a :: t ++ x, w} (by simpa [Set.insert_subset_iff, hx, hw] using hy)
    Finset.card_le_three with hpf | hsf
  · exact absurd (hpf x (by simp) w (by simp) ((List.prefix_append x [a]).trans hxw)) hne
  · exact hsf x (by simp) _ (by simp) (List.suffix_append (a :: t) x)

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A prefix-free maximal `n`-ps-code is a maximal
prefix code. -/
theorem IsMaximalNPSCode.isMaximalPrefixCode (h : IsMaximalNPSCode n L) (hp : IsPrefixFree L) :
    IsMaximalPrefixCode L :=
  ⟨hp, h.2.1, fun w hw hw0 hpf => h.2.2 w hw hw0 (isNPSCode_of_isPrefixFree hpf)⟩

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A suffix-free maximal `n`-ps-code is a maximal
suffix code. -/
theorem IsMaximalNPSCode.isMaximalSuffixCode (h : IsMaximalNPSCode n L) (hs : IsSuffixFree L) :
    IsMaximalSuffixCode L :=
  ⟨hs, h.2.1, fun w hw hw0 hsf => h.2.2 w hw hw0 (isNPSCode_of_isSuffixFree hsf)⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(e)]** A language that is both a maximal prefix
code and a maximal suffix code is a maximal `3`-ps-code. -/
theorem IsMaximalPrefixCode.isMaximalNPSCode_three (hp : IsMaximalPrefixCode L)
    (hs : IsMaximalSuffixCode L) : IsMaximalNPSCode 3 L :=
  isMaximalNPSCode_three_of_forall (isNPSCode_of_isPrefixFree hp.1) hp.2.1
    (fun w hw hw0 => exists_comparable_of_not_insert hp.1 (hp.2.2 w hw hw0))
    (fun w hw hw0 => exists_comparable_of_not_insert hs.1 (hs.2.2 w hw hw0))

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(a)]** A left dense language is a maximal
`3`-ps-code iff it is a maximal prefix code. The source states this for prefix codes; both sides
imply prefix-freeness (`IsLeftDenseLanguage.isPrefixFree`). -/
theorem IsLeftDenseLanguage.isMaximalNPSCode_three_iff (hd : IsLeftDenseLanguage L) :
    IsMaximalNPSCode 3 L ↔ IsMaximalPrefixCode L :=
  ⟨fun h => h.isMaximalPrefixCode (hd.isPrefixFree h.1), fun h => isMaximalNPSCode_three_of_forall
    (isNPSCode_of_isPrefixFree h.1) h.2.1
    (fun w hw hw0 => exists_comparable_of_not_insert h.1 (h.2.2 w hw hw0))
    (fun w _ _ => (hd w).imp fun _ hv => ⟨hv.1, Or.inr hv.2⟩)⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(a)]** A right dense language is a maximal
`3`-ps-code iff it is a maximal suffix code. The source states this for suffix codes; both sides
imply suffix-freeness (`IsRightDenseLanguage.isSuffixFree`). -/
theorem IsRightDenseLanguage.isMaximalNPSCode_three_iff (hd : IsRightDenseLanguage L) :
    IsMaximalNPSCode 3 L ↔ IsMaximalSuffixCode L :=
  ⟨fun h => h.isMaximalSuffixCode (hd.isSuffixFree h.1), fun h => isMaximalNPSCode_three_of_forall
    (isNPSCode_of_isSuffixFree h.1) h.2.1
    (fun w _ _ => (hd w).imp fun _ hu => ⟨hu.1, Or.inr hu.2⟩)
    (fun w hw hw0 => exists_comparable_of_not_insert h.1 (h.2.2 w hw hw0))⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(b)]** A suffix code that is a maximal prefix
code is a maximal suffix code iff it is a maximal `3`-ps-code. -/
theorem IsMaximalPrefixCode.isMaximalSuffixCode_iff_isMaximalNPSCode_three
    (hp : IsMaximalPrefixCode L) (hs : IsSuffixFree L) :
    IsMaximalSuffixCode L ↔ IsMaximalNPSCode 3 L :=
  ⟨hp.isMaximalNPSCode_three, fun h => h.isMaximalSuffixCode hs⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(b)]** A prefix code that is a maximal suffix
code is a maximal prefix code iff it is a maximal `3`-ps-code. -/
theorem IsMaximalSuffixCode.isMaximalPrefixCode_iff_isMaximalNPSCode_three
    (hs : IsMaximalSuffixCode L) (hp : IsPrefixFree L) :
    IsMaximalPrefixCode L ↔ IsMaximalNPSCode 3 L :=
  ⟨fun h => h.isMaximalNPSCode_three hs, fun h => h.isMaximalPrefixCode hp⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(d)]** Over an alphabet with two distinct
letters, no `2`-ps-code is a maximal `2`-code. -/
theorem IsNPSCode.not_isMaximalNCode_two [Nontrivial α] (h : IsNPSCode 2 L) :
    ¬IsMaximalNCode 2 L := by
  classical
  rintro ⟨h2, h0, hmax⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨w, hwp, hpow⟩ : ∃ w, IsPrimitive w ∧ ∀ i, wordPow w (i + 1) ∉ L := by
    by_cases hA : ∃ e, wordPow [a] e ∈ L
    · obtain ⟨e, he⟩ := hA
      have hcnt : ∀ i, (wordPow (wordPow [a] e ++ b :: wordPow [a] e) i).count b = i := by
        simp [wordPow_count, hab]
      refine ⟨wordPow [a] e ++ b :: wordPow [a] e, isPrimitive_of_count_eq_one (a := b) ?_,
        fun i hi => ?_⟩
      · rw [← wordPow_one (wordPow [a] e ++ b :: wordPow [a] e)]
        exact hcnt 1
      have hpre : wordPow [a] e <+: wordPow (wordPow [a] e ++ b :: wordPow [a] e) (i + 1) := by
        rw [wordPow_succ']
        exact (List.prefix_append _ _).trans (List.prefix_append _ _)
      have hsuf : wordPow [a] e <:+ wordPow (wordPow [a] e ++ b :: wordPow [a] e) (i + 1) := by
        rw [wordPow_succ]
        exact ((List.suffix_cons _ _).trans (List.suffix_append _ _)).trans (List.suffix_append _ _)
      have heq := isNPSCode_two_iff.mp h _ he _ hi hpre hsuf
      have := congrArg (List.count b) heq
      rw [hcnt, wordPow_count] at this
      simp [hab] at this
    · simp only [not_exists] at hA
      exact ⟨[a], isPrimitive_of_count_eq_one (a := a) (by simp), fun i => hA _⟩
  have hwL : w ∉ L := by simpa [wordPow_one] using hpow 0
  have hw0 : w ≠ [] := List.ne_nil_of_length_pos hwp.1
  refine hmax w hwL hw0 (isNCode_two_iff_primitive.mpr ⟨?_, fun p hp m k hm hk => ?_⟩)
  · rintro (h' | h')
    exacts [hw0 h'.symm, h0 h']
  -- A power of a primitive word `p` equals the primitive word `w` only as `p ^ 1` with `p = w`.
  have key : ∀ j, wordPow p j ∈ insert w L → wordPow p j ∈ L ∨ (j = 1 ∧ p = w) := by
    rintro j (hj | hj)
    · obtain rfl := (isPrimitive_iff_forall_wordPow.mp hwp).2 p j hj
      exact Or.inr ⟨rfl, by simpa [wordPow_one] using hj⟩
    · exact Or.inl hj
  have hnot : p = w → ∀ j, wordPow p j ∉ L := by
    rintro rfl (_ | j) hj
    exacts [h0 hj, hpow j hj]
  rcases key m hm with hm | ⟨rfl, hpw⟩ <;> rcases key k hk with hk | ⟨rfl, hpw'⟩
  · exact (isNCode_two_iff_primitive.mp h2).2 p hp m k hm hk
  · exact absurd hm (hnot hpw' m)
  · exact absurd hk (hnot hpw k)
  · rfl

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(d)]** Over an alphabet with two distinct
letters, every maximal `2`-ps-code is dense. -/
theorem IsMaximalNPSCode.isDenseLanguage [Nontrivial α] (h : IsMaximalNPSCode 2 L) :
    IsDenseLanguage L := by
  intro z
  by_contra hz
  simp only [not_exists, not_and] at hz
  obtain ⟨u, hu0, hzu, hub⟩ := exists_unbordered_extension z
  have hps := isNPSCode_two_iff.mp h.1
  refine h.2.2 u (fun hu => hz u hu hzu) hu0 (isNPSCode_two_iff.mpr ?_)
  rintro x (rfl | hx) y (rfl | hy) hp hs
  · rfl
  · exact absurd (hzu.trans hp.isInfix) (hz y hy)
  · by_contra hne
    refine hub x (fun e => h.2.1 (e ▸ hx)) ?_ hp hs
    exact lt_of_le_of_ne hp.length_le fun e => hne (hp.eq_of_length e)
  · exact hps x hx y hy hp hs

/-- Over a one-letter alphabet `{a}` is a `2`-ps-code and a maximal `2`-code, so
`IsNPSCode.not_isMaximalNCode_two` needs two distinct letters. -/
private example : IsNPSCode 2 ({[()]} : Set (List Unit)) ∧
    IsMaximalNCode 2 ({[()]} : Set (List Unit)) := by
  refine ⟨isNPSCode_of_isPrefixFree fun x hx y hy _ => hx.trans hy.symm,
    isNCode_two_iff.mpr ⟨by simp, fun u hu v hv huv => absurd (hu.trans hv.symm) huv⟩, by simp,
    fun w hw hw0 h => ?_⟩
  exact (isNCode_two_iff.mp h).2 w (by simp) [()] (by simp) hw
    (List.ext_getElem (by simp) fun _ _ _ => rfl)

/-- Over a one-letter alphabet `{a}` is a maximal `2`-ps-code. -/
private theorem isMaximalNPSCode_two_unit : IsMaximalNPSCode 2 ({[()]} : Set (List Unit)) := by
  refine ⟨isNPSCode_of_isPrefixFree fun x hx y hy _ => hx.trans hy.symm, by simp,
    fun w hw hw0 h => hw ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, w = () :: t := ⟨w.tail, by cases w <;> simp_all⟩
  have := isNPSCode_two_iff.mp h [()] (by simp) _ (by simp) ⟨t, rfl⟩
    ⟨(() :: t).dropLast, List.dropLast_append_getLast (List.cons_ne_nil () t)⟩
  rw [List.singleton_append] at this
  rw [← this]
  rfl

/-- Over a one-letter alphabet `{a}` is a maximal `2`-ps-code that is not dense, so
`IsMaximalNPSCode.isDenseLanguage` needs two distinct letters. -/
private example : IsMaximalNPSCode 2 ({[()]} : Set (List Unit)) ∧
    ¬IsDenseLanguage ({[()]} : Set (List Unit)) := by
  refine ⟨isMaximalNPSCode_two_unit, fun hd => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hd [(), ()]
  rw [Set.mem_singleton_iff] at hw
  simpa [hw] using hzw.length_le

/-- A word `w` with a prefix `p ∈ L` that is not a suffix of `w`, and a suffix `s ∈ L` that is
not a prefix of `w`, can be added to a `3`-ps-code `L` keeping a `2`-ps-code: a word of
`insert w L` that is a proper prefix and a proper suffix of another one would be
prefix-comparable with `p` and suffix-comparable with `s`. -/
private theorem IsNPSCode.notMem_and_isNPSCode_two_insert (h : IsNPSCode 3 L) {p s w : List α}
    (hp : p ∈ L) (hs : s ∈ L) (hpw : p <+: w) (hsw : s <:+ w) (hpw' : ¬p <:+ w)
    (hsw' : ¬s <+: w) : w ∉ L ∧ IsNPSCode 2 (insert w L) := by
  obtain ⟨h2, h3⟩ := isNPSCode_three_iff.mp h
  have key : ∀ y ∈ L, (p <+: y ∨ y <+: p) → (y <:+ s ∨ s <:+ y) → y = p ∨ y = s := by
    intro y hy hpy hsy
    by_contra hne
    simp only [not_or] at hne
    exact h3 p hp y hy s hs (Ne.symm hne.1) hne.2 (fun e => hpw' (e ▸ hsw)) hpy hsy
  refine ⟨fun hw => ?_, isNPSCode_two_iff.mpr ?_⟩
  · rcases key w hw (Or.inl hpw) (Or.inr hsw) with rfl | rfl
    exacts [hpw' List.suffix_rfl, hsw' List.prefix_rfl]
  rintro x (rfl | hx) y (rfl | hy) hxy hxy'
  · rfl
  · rcases key y hy (Or.inl (hpw.trans hxy)) (Or.inr (hsw.trans hxy')) with rfl | rfl
    · exact (hpw.eq_of_length (le_antisymm hpw.length_le hxy.length_le)).symm
    · exact (hsw.eq_of_length (le_antisymm hsw.length_le hxy'.length_le)).symm
  · rcases key x hx (List.prefix_or_prefix_of_prefix hpw hxy)
      (List.suffix_or_suffix_of_suffix hxy' hsw) with rfl | rfl
    exacts [absurd hxy' hpw', absurd hxy hsw']
  · exact isNPSCode_two_iff.mp h2 x hx y hy hxy hxy'

/-- If `|u| ≤ |v|` and `u ≠ v`, then over an alphabet with two distinct letters some letter `c`
makes `v` not a prefix of `u ++ c :: v`. -/
private theorem exists_not_prefix_append_cons [Nontrivial α] {u v : List α}
    (hle : u.length ≤ v.length) (hne : u ≠ v) : ∃ c, ¬v <+: u ++ c :: v := by
  obtain ⟨a, -⟩ := exists_pair_ne α
  by_cases huv : u <+: v
  · obtain ⟨_ | ⟨d, t⟩, rfl⟩ := huv
    · simp at hne
    obtain ⟨c, hc⟩ := exists_ne d
    exact ⟨c, by simp [List.cons_prefix_cons, Ne.symm hc]⟩
  · exact ⟨a, fun hv => huv (List.prefix_of_prefix_length_le (List.prefix_append u _) hv hle)⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(c)]** Over an alphabet with two distinct
letters, no `3`-ps-code is a maximal `2`-ps-code.

If `L` has two distinct words `u, v` with `|u| ≤ |v|`, then `v` cannot have `u` as both a prefix
and a suffix. If `u` is not a suffix of `v`, the word `u c v` can be added, for a letter `c` making
`v` not a prefix of it; otherwise `u` is not a prefix of `v`, and the word `v c u` can be added,
for a letter `c` making `v` not a suffix of it. If `L` has at most one word, a one-letter word not
starting a word of `L` can be added. -/
theorem IsNPSCode.not_isMaximalNPSCode_two [Nontrivial α] (h : IsNPSCode 3 L) :
    ¬IsMaximalNPSCode 2 L := by
  rintro ⟨-, h0, hmax⟩
  by_cases hsub : L.Subsingleton
  · obtain ⟨c, hc⟩ : ∃ c, ∀ x ∈ L, x.head? ≠ some c := by
      rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · obtain ⟨a, -⟩ := exists_pair_ne α
        exact ⟨a, by simp⟩
      · obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil (l := x) fun e => h0 (by simp [e])
        obtain ⟨c, hc⟩ := exists_ne d
        exact ⟨c, by simp [Ne.symm hc]⟩
    refine hmax [c] (fun hw => hc _ hw rfl) (List.cons_ne_nil _ _) (isNPSCode_two_iff.mpr ?_)
    rintro x (rfl | hx) y (rfl | hy) hp -
    · rfl
    · obtain ⟨t, rfl⟩ := hp
      exact absurd rfl (hc _ hy)
    · obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil fun e => h0 (e ▸ hx)
      obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hp
      exact absurd rfl (hc _ hx)
    · exact hsub hx hy
  simp only [Set.Subsingleton, not_forall] at hsub
  obtain ⟨u, hu, v, hv, huv⟩ := hsub
  wlog hle : u.length ≤ v.length generalizing u v
  · exact this v hv u hu (Ne.symm huv) (by omega)
  by_cases hs : u <:+ v
  · have hp : ¬u <+: v := fun hp =>
      huv (isNPSCode_two_iff.mp (h.of_le (by omega)) u hu v hv hp hs)
    obtain ⟨c, hc⟩ := exists_not_prefix_append_cons (u := u.reverse) (v := v.reverse)
      (by simpa using hle) (by simpa using huv)
    obtain ⟨hw, h2⟩ := h.notMem_and_isNPSCode_two_insert hv hu (List.prefix_append v (c :: u))
      ((List.suffix_cons c u).trans (List.suffix_append v _))
      (fun h' => hc (by simpa using List.reverse_prefix.mpr h'))
      (fun h' => hp (List.prefix_of_prefix_length_le h' (List.prefix_append _ _) hle))
    exact hmax _ hw (by simp) h2
  · obtain ⟨c, hc⟩ := exists_not_prefix_append_cons hle huv
    have hvw : v <:+ u ++ c :: v := (List.suffix_cons c v).trans (List.suffix_append u _)
    obtain ⟨hw, h2⟩ := h.notMem_and_isNPSCode_two_insert hu hv (List.prefix_append u (c :: v))
      hvw (fun h' => hs (List.suffix_of_suffix_length_le h' hvw hle)) hc
    exact hmax _ hw (by simp) h2

/-- Over a one-letter alphabet `{a}` is a `3`-ps-code and a maximal `2`-ps-code, so
`IsNPSCode.not_isMaximalNPSCode_two` needs two distinct letters. -/
private example : IsNPSCode 3 ({[()]} : Set (List Unit)) ∧
    IsMaximalNPSCode 2 ({[()]} : Set (List Unit)) :=
  ⟨isNPSCode_of_isPrefixFree fun _ hx _ hy _ => hx.trans hy.symm, isMaximalNPSCode_two_unit⟩

end Cslib.Language
