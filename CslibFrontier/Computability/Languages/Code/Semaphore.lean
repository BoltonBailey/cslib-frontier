/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy

/-!
# Semaphore codes, p-infix codes and infix codes

A *right semaphore code* is a prefix code `K` of nonempty words with `X* K ⊆ K X*`: every word
that ends with a codeword starts with one. Dually, a *left semaphore code* is a suffix code with
`K X* ⊆ X* K`. A language is *p-infix* if a word of it occurs inside another word of it only as
a suffix, and *s-infix* if only as a prefix.

Following Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 556–558], this
module proves:

* the right semaphore codes are exactly the languages `X* S \ X* S X⁺` with `S ⊆ X⁺`
  (`isRightSemaphore_iff_exists`), and dually for left semaphore codes;
* **Theorem 6.4**: a language of nonempty words is p-infix iff it is contained in a right
  semaphore code (`isPInfix_iff_exists_isRightSemaphore`), and s-infix iff it is contained in a
  left semaphore code (`isSInfix_iff_exists_isLeftSemaphore`);
* the infix codes are the languages that are both p-infix and s-infix
  (`isInfixFree_iff_isPInfix_and_isSInfix`);
* **Theorem 6.5**: a language of nonempty words is an infix code iff it is the intersection of a
  right and a left semaphore code (`isInfixFree_iff_exists_inter`).

The chapter requires the set `S` in `X* S \ X* S X⁺` to be nonempty; here `S = ∅` is allowed
and gives the right semaphore code `∅`.

## Main definitions

* `Cslib.Language.IsPInfix`, `Cslib.Language.IsSInfix`: p-infix and s-infix languages.
* `Cslib.Language.IsRightSemaphore`, `Cslib.Language.IsLeftSemaphore`: semaphore codes.
* `Cslib.Language.rightSemaphoreOf`, `Cslib.Language.leftSemaphoreOf`: the languages
  `X* S \ X* S X⁺` and `S X* \ X⁺ S X*`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*} {K L S : Set (List α)}

/-- A language is *p-infix* if a word of it occurs inside another of its words only as a
suffix. -/
def IsPInfix (L : Set (List α)) : Prop :=
  ∀ v ∈ L, ∀ u₁ u₂ : List α, u₁ ++ v ++ u₂ ∈ L → u₂ = []

/-- A language is *s-infix* if a word of it occurs inside another of its words only as a
prefix. -/
def IsSInfix (L : Set (List α)) : Prop :=
  ∀ v ∈ L, ∀ u₁ u₂ : List α, u₁ ++ v ++ u₂ ∈ L → u₁ = []

/-- A *right semaphore code*: a prefix code of nonempty words such that every word ending with a
codeword starts with a codeword (`X* K ⊆ K X*`). -/
def IsRightSemaphore (K : Set (List α)) : Prop :=
  [] ∉ K ∧ IsPrefixFree K ∧ ∀ u k, k ∈ K → ∃ k' ∈ K, ∃ x, u ++ k = k' ++ x

/-- A *left semaphore code*: a suffix code of nonempty words such that every word starting with a
codeword ends with a codeword (`K X* ⊆ X* K`). -/
def IsLeftSemaphore (K : Set (List α)) : Prop :=
  [] ∉ K ∧ IsSuffixFree K ∧ ∀ k u, k ∈ K → ∃ k' ∈ K, ∃ x, k ++ u = x ++ k'

/-- The language `X* S \ X* S X⁺` of words that end with a word of `S` and contain no earlier
ending occurrence of one. -/
def rightSemaphoreOf (S : Set (List α)) : Set (List α) :=
  {w | (∃ u v, v ∈ S ∧ w = u ++ v) ∧ ¬∃ u v x, v ∈ S ∧ x ≠ [] ∧ w = u ++ v ++ x}

/-- The language `S X* \ X⁺ S X*` of words that start with a word of `S` and contain no later
starting occurrence of one. -/
def leftSemaphoreOf (S : Set (List α)) : Set (List α) :=
  {w | (∃ v x, v ∈ S ∧ w = v ++ x) ∧ ¬∃ u v x, v ∈ S ∧ u ≠ [] ∧ w = u ++ v ++ x}

theorem IsPInfix.anti (hL : IsPInfix L) (hKL : K ⊆ L) : IsPInfix K :=
  fun v hv u₁ u₂ h => hL v (hKL hv) u₁ u₂ (hKL h)

theorem IsSInfix.anti (hL : IsSInfix L) (hKL : K ⊆ L) : IsSInfix K :=
  fun v hv u₁ u₂ h => hL v (hKL hv) u₁ u₂ (hKL h)

/-- Every p-infix code is a prefix code. -/
theorem IsPInfix.isPrefixFree (hL : IsPInfix L) : IsPrefixFree L := by
  rintro v hv w hw ⟨t, rfl⟩
  have := hL v hv [] t (by simpa using hw)
  simp [this]

/-- Every s-infix code is a suffix code. -/
theorem IsSInfix.isSuffixFree (hL : IsSInfix L) : IsSuffixFree L := by
  rintro v hv w hw ⟨t, rfl⟩
  have := hL v hv t [] (by simpa using hw)
  simp [this]

/-- Every word ending with a word of `S` has a prefix in `X* S \ X* S X⁺`. -/
theorem exists_prefix_mem_rightSemaphoreOf {w : List α} (hw : ∃ u v, v ∈ S ∧ w = u ++ v) :
    ∃ p ∈ rightSemaphoreOf S, ∃ x, w = p ++ x := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hmem : w ∈ rightSemaphoreOf S
    · exact ⟨w, hmem, [], by simp⟩
    obtain ⟨u, v, x, hv, hx, rfl⟩ : ∃ u v x, v ∈ S ∧ x ≠ [] ∧ w = u ++ v ++ x := by
      by_contra h
      exact hmem ⟨hw, h⟩
    have hlt : (u ++ v).length < n := by
      have := List.length_pos_of_ne_nil hx
      simp only [List.length_append] at hn ⊢
      omega
    obtain ⟨p, hp, y, hy⟩ := ih _ hlt ⟨u, v, hv, rfl⟩ rfl
    exact ⟨p, hp, y ++ x, by rw [hy, List.append_assoc]⟩

/-- Every word starting with a word of `S` has a suffix in `S X* \ X⁺ S X*`. -/
theorem exists_suffix_mem_leftSemaphoreOf {w : List α} (hw : ∃ v x, v ∈ S ∧ w = v ++ x) :
    ∃ p ∈ leftSemaphoreOf S, ∃ x, w = x ++ p := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hmem : w ∈ leftSemaphoreOf S
    · exact ⟨w, hmem, [], by simp⟩
    obtain ⟨u, v, x, hv, hu, rfl⟩ : ∃ u v x, v ∈ S ∧ u ≠ [] ∧ w = u ++ v ++ x := by
      by_contra h
      exact hmem ⟨hw, h⟩
    have hlt : (v ++ x).length < n := by
      have := List.length_pos_of_ne_nil hu
      simp only [List.length_append] at hn ⊢
      omega
    obtain ⟨p, hp, y, hy⟩ := ih _ hlt ⟨v, x, hv, rfl⟩ rfl
    exact ⟨p, hp, u ++ y, by rw [List.append_assoc, hy, List.append_assoc]⟩

theorem isRightSemaphore_rightSemaphoreOf (hS : [] ∉ S) :
    IsRightSemaphore (rightSemaphoreOf S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨u, v, hv, h⟩, -⟩
    exact hS ((List.append_eq_nil_iff.mp h.symm).2 ▸ hv)
  · rintro x ⟨⟨u, v, hv, rfl⟩, -⟩ y ⟨-, hy⟩ ⟨t, rfl⟩
    by_contra hne
    exact hy ⟨u, v, t, hv, fun ht => hne (by simp [ht]), rfl⟩
  · rintro u k ⟨⟨u', v, hv, rfl⟩, -⟩
    exact exists_prefix_mem_rightSemaphoreOf ⟨u ++ u', v, hv, by simp⟩

theorem isLeftSemaphore_leftSemaphoreOf (hS : [] ∉ S) :
    IsLeftSemaphore (leftSemaphoreOf S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨v, x, hv, h⟩, -⟩
    exact hS ((List.append_eq_nil_iff.mp h.symm).1 ▸ hv)
  · rintro x ⟨⟨v, x', hv, rfl⟩, -⟩ y ⟨-, hy⟩ ⟨t, rfl⟩
    by_contra hne
    exact hy ⟨t, v, x', hv, fun ht => hne (by simp [ht]), by simp⟩
  · rintro k u ⟨⟨v, x, hv, rfl⟩, -⟩
    exact exists_suffix_mem_leftSemaphoreOf ⟨v, x ++ u, hv, by simp⟩

theorem IsRightSemaphore.isPInfix (hK : IsRightSemaphore K) : IsPInfix K := by
  intro v hv u₁ u₂ h
  obtain ⟨k, hk, y, hy⟩ := hK.2.2 u₁ v hv
  have hpre : k <+: u₁ ++ v ++ u₂ := ⟨y ++ u₂, by rw [hy, List.append_assoc]⟩
  have heq := hK.2.1 k hk _ h hpre
  have hlen := congrArg List.length hy
  rw [heq] at hlen
  simp only [List.length_append] at hlen
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem IsLeftSemaphore.isSInfix (hK : IsLeftSemaphore K) : IsSInfix K := by
  intro v hv u₁ u₂ h
  obtain ⟨k, hk, y, hy⟩ := hK.2.2 v u₂ hv
  have hsuf : k <:+ u₁ ++ v ++ u₂ := ⟨u₁ ++ y, by rw [List.append_assoc, ← hy, List.append_assoc]⟩
  have heq := hK.2.1 k hk _ h hsuf
  have hlen := congrArg List.length hy
  rw [heq] at hlen
  simp only [List.length_append] at hlen
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem subset_rightSemaphoreOf (hL : IsPInfix L) : L ⊆ rightSemaphoreOf L := by
  refine fun v hv => ⟨⟨[], v, hv, rfl⟩, ?_⟩
  rintro ⟨u, w, x, hw, hx, rfl⟩
  exact hx (hL w hw u x hv)

theorem subset_leftSemaphoreOf (hL : IsSInfix L) : L ⊆ leftSemaphoreOf L := by
  refine fun v hv => ⟨⟨v, [], hv, by simp⟩, ?_⟩
  rintro ⟨u, w, x, hw, hu, rfl⟩
  exact hu (hL w hw u x hv)

theorem IsRightSemaphore.rightSemaphoreOf_eq (hK : IsRightSemaphore K) :
    rightSemaphoreOf K = K := by
  refine Set.Subset.antisymm ?_ (subset_rightSemaphoreOf hK.isPInfix)
  rintro w ⟨⟨u, k, hk, rfl⟩, hw⟩
  obtain ⟨k', hk', x, hx⟩ := hK.2.2 u k hk
  rcases eq_or_ne x [] with rfl | hne
  · simpa [hx] using hk'
  · exact absurd ⟨[], k', x, hk', hne, by simp [hx]⟩ hw

theorem IsLeftSemaphore.leftSemaphoreOf_eq (hK : IsLeftSemaphore K) :
    leftSemaphoreOf K = K := by
  refine Set.Subset.antisymm ?_ (subset_leftSemaphoreOf hK.isSInfix)
  rintro w ⟨⟨k, u, hk, rfl⟩, hw⟩
  obtain ⟨k', hk', x, hx⟩ := hK.2.2 k u hk
  rcases eq_or_ne x [] with rfl | hne
  · simpa [hx] using hk'
  · exact absurd ⟨x, k', [], hk', hne, by simp [hx]⟩ hw

/-- The right semaphore codes are exactly the languages `X* S \ X* S X⁺` with `S ⊆ X⁺`. -/
theorem isRightSemaphore_iff_exists :
    IsRightSemaphore K ↔ ∃ S : Set (List α), [] ∉ S ∧ rightSemaphoreOf S = K :=
  ⟨fun hK => ⟨K, hK.1, hK.rightSemaphoreOf_eq⟩,
    fun ⟨_, hS, h⟩ => h ▸ isRightSemaphore_rightSemaphoreOf hS⟩

/-- The left semaphore codes are exactly the languages `S X* \ X⁺ S X*` with `S ⊆ X⁺`. -/
theorem isLeftSemaphore_iff_exists :
    IsLeftSemaphore K ↔ ∃ S : Set (List α), [] ∉ S ∧ leftSemaphoreOf S = K :=
  ⟨fun hK => ⟨K, hK.1, hK.leftSemaphoreOf_eq⟩,
    fun ⟨_, hS, h⟩ => h ▸ isLeftSemaphore_leftSemaphoreOf hS⟩

/-- **Jürgensen–Konstantinidis, Theorem 6.4 (p-infix part).** A language of nonempty words is
p-infix iff it is contained in a right semaphore code. -/
theorem isPInfix_iff_exists_isRightSemaphore (hL : [] ∉ L) :
    IsPInfix L ↔ ∃ K, IsRightSemaphore K ∧ L ⊆ K :=
  ⟨fun h => ⟨_, isRightSemaphore_rightSemaphoreOf hL, subset_rightSemaphoreOf h⟩,
    fun ⟨_, hK, hLK⟩ => hK.isPInfix.anti hLK⟩

/-- **Jürgensen–Konstantinidis, Theorem 6.4 (s-infix part).** A language of nonempty words is
s-infix iff it is contained in a left semaphore code. -/
theorem isSInfix_iff_exists_isLeftSemaphore (hL : [] ∉ L) :
    IsSInfix L ↔ ∃ K, IsLeftSemaphore K ∧ L ⊆ K :=
  ⟨fun h => ⟨_, isLeftSemaphore_leftSemaphoreOf hL, subset_leftSemaphoreOf h⟩,
    fun ⟨_, hK, hLK⟩ => hK.isSInfix.anti hLK⟩

/-- The infix codes are the languages that are both p-infix and s-infix. -/
theorem isInfixFree_iff_isPInfix_and_isSInfix : IsInfixFree L ↔ IsPInfix L ∧ IsSInfix L := by
  constructor
  · intro h
    have key : ∀ v ∈ L, ∀ u₁ u₂ : List α, u₁ ++ v ++ u₂ ∈ L → u₁ = [] ∧ u₂ = [] := by
      intro v hv u₁ u₂ hw
      have hlen := congrArg List.length (h v hv _ hw ⟨u₁, u₂, rfl⟩)
      simp only [List.length_append] at hlen
      exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    exact ⟨fun v hv u₁ u₂ hw => (key v hv u₁ u₂ hw).2, fun v hv u₁ u₂ hw => (key v hv u₁ u₂ hw).1⟩
  · rintro ⟨hp, hs⟩ x hx y hy ⟨u₁, u₂, rfl⟩
    rw [hs x hx u₁ u₂ hy, hp x hx u₁ u₂ hy]
    simp

/-- **Jürgensen–Konstantinidis, Theorem 6.5.** A language of nonempty words is an infix code iff
it is the intersection of a right semaphore code and a left semaphore code. -/
theorem isInfixFree_iff_exists_inter (hL : [] ∉ L) :
    IsInfixFree L ↔ ∃ R L', IsRightSemaphore R ∧ IsLeftSemaphore L' ∧ L = R ∩ L' := by
  rw [isInfixFree_iff_isPInfix_and_isSInfix]
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨_, _, isRightSemaphore_rightSemaphoreOf hL, isLeftSemaphore_leftSemaphoreOf hL, ?_⟩
    refine Set.Subset.antisymm (Set.subset_inter (subset_rightSemaphoreOf hp)
      (subset_leftSemaphoreOf hs)) ?_
    rintro w ⟨⟨-, hw⟩, ⟨v, x, hv, rfl⟩, -⟩
    rcases eq_or_ne x [] with rfl | hx
    · simpa using hv
    · exact absurd ⟨[], v, x, hv, hx, by simp⟩ hw
  · rintro ⟨R, L', hR, hL', rfl⟩
    exact ⟨hR.isPInfix.anti Set.inter_subset_left, hL'.isSInfix.anti Set.inter_subset_right⟩

end Cslib.Language
