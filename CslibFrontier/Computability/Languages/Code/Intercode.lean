/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.CommaFree
public import CslibFrontier.Computability.Languages.Code.DependenceHierarchy
public import CslibFrontier.Computability.Languages.Code.Synchronization

import Mathlib.Tactic.IntervalCases

/-!
# Intercodes of index `n` and the `m`-intercode hierarchy

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 554–556] call a language
`K ⊆ X⁺` an *intercode of index `n`* if no product `u₁ ⋯ uₙ₊₁` of `n + 1` words of `K` equals
`w₁ v₁ ⋯ vₙ w₂` with `v₁, …, vₙ ∈ K` and `w₁, w₂ ∈ X⁺` (condition `C_{inter_n}`). The intercodes
of index `1` are the comma-free codes (`IsCommaFree`).

The chapter takes `n, m ∈ ℕ = {1, 2, …}` (p. 516) and languages in `X⁺`. Here `n, m` range over
all natural numbers and `IsIntercode n K` includes `[] ∉ K`; the intercodes of index `0` are the
languages of one-letter words.

## Main definitions

* `Cslib.Language.IsIntercode`: intercodes of index `n`.
* `Cslib.Language.intercodeDependent`: the dependence system `D_{inter_n}`.
* `Cslib.Language.IsMIntercodeOfIndex`, `Cslib.Language.IsMIntercode`: `m`-intercodes of index `n`
  and `m`-intercodes.

The separating witnesses `{00}` and `{01, 10}` are not given in the chapter, which states the
separations of p. 555 without proof.

## Main results

* `isIntercode_one_iff`: the intercodes of index `1` are the comma-free languages (p. 554).
* `IsIntercode.succ`, `IsIntercode.mono`: `𝓛_{inter_n} ⊆ 𝓛_{inter_{n+1}}` (p. 554).
* `isNDependenceSystem_intercodeDependent`: `D_{inter_n}` is a `(2n + 2)`-dependence system
  (p. 554).
* `IsIntercode.isPrefixFree`, `IsIntercode.isSuffixFree`, `IsIntercode.isPrimitive`,
  `IsIntercode.isUniformlySynchronous`: an intercode of index `n` is a bifix code of primitive
  words that is uniformly synchronous with delay `n`; this is the inclusion
  `𝓛_{inter} ⊆ 𝓛_b ∩ 𝓛_{unif-synch} ∩ Q` of p. 555 (its properness is not formalized here).
* `isIntercode_singleton_iff`: for `n ≥ 1`, `{w}` is an intercode of index `n` iff `w` is
  primitive.
* `isIntercode_two_not_isInfixFree`: `{0, 1101011}` is an intercode of index `2` that is not an
  infix code (p. 555), for any two distinct letters `0, 1`; hence it is not comma-free, and
  `𝓛_{inter_1} ⊊ 𝓛_{inter_2}`.
* `isMIntercode_one_iff`: `𝓛_{1-inter} = Q` (p. 555).
* `IsMIntercode.isNCode_two`, `isNCode_two_not_isMIntercode_one`: `𝓛_{1-inter} ⊊ 𝓛_{2-code}`,
  witnessed by `{00}` (p. 555).
* `IsMIntercode.isBiprefix`, `isBiprefix_not_isMIntercode_two`: `𝓛_{2-inter} ⊊ 𝓛_b ∩ Q`,
  witnessed by `{01, 10}` (p. 555).
* `isNDependenceSystem_setOf_not_isMIntercodeOfIndex`, `isNDependenceSystem_setOf_not_isMIntercode`:
  `D_{m-inter_n}` and `D_{m-inter}` are `(m + 1)`-dependence systems (p. 555).
* `IsIntercode.isMIntercodeOfIndex`, `IsMIntercodeOfIndex.of_le`, `IsMIntercodeOfIndex.mono`,
  `IsMIntercodeOfIndex.isMIntercode`, `IsMIntercode.of_le`: the inclusions drawn in Fig. 6.2.
  Their properness is not formalized, except for the cases above and
  `isIntercode_two_not_isInfixFree`; the chapter gives no witness family for
  `𝓛_{inter_n} ⊊ 𝓛_{inter_{n+1}}` with `n ≥ 2`.
* `isMIntercodeOfIndex_iff_isMIndependent` and `isMIntercodeOfIndex_iff`: `𝓛_{m-inter_n}` is
  `𝓛_{m+1,{D_{inter_n}}}`, and by Theorem 7.5(b) the hierarchy `𝓛_{m-inter_n}` collapses to
  `𝓛_{inter_n}` at `m = 2n + 1` (pp. 566–567, Fig. 6.2).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open Cslib.Combinatorics.Words (IsPrimitive isPrimitive_of_count_eq_one)
open InformationTheory

variable {α : Type*} {K L : Set (List α)} {n : ℕ}

/-- Condition `C_{inter_n}` [JurgensenKonstantinidis1997, §6, p. 554]: `K` is an *intercode of
index `n`* if it consists of nonempty words and no product of `n + 1` words of `K` equals
`w₁ v₁ ⋯ vₙ w₂` with `v₁, …, vₙ ∈ K` and nonempty `w₁, w₂`. -/
@[expose] def IsIntercode (n : ℕ) (K : Set (List α)) : Prop :=
  [] ∉ K ∧ ∀ us vs : List (List α), us.length = n + 1 → vs.length = n →
    (∀ u ∈ us, u ∈ K) → (∀ v ∈ vs, v ∈ K) → ∀ w₁ w₂ : List α, w₁ ≠ [] → w₂ ≠ [] →
      us.flatten ≠ w₁ ++ vs.flatten ++ w₂

/-- Subsets of intercodes of index `n` are intercodes of index `n`. -/
theorem IsIntercode.anti (hK : IsIntercode n K) (hLK : L ⊆ K) : IsIntercode n L :=
  ⟨fun h => hK.1 (hLK h), fun us vs hus hvs huL hvL =>
    hK.2 us vs hus hvs (fun u hu => hLK (huL u hu)) (fun v hv => hLK (hvL v hv))⟩

/-- The empty language is an intercode of every index. -/
theorem isIntercode_empty (n : ℕ) : IsIntercode n (∅ : Set (List α)) :=
  ⟨by simp, fun us _ hus _ huK => by
    obtain ⟨u, _, rfl⟩ := List.exists_cons_of_length_eq_add_one hus
    exact absurd (huK u (by simp)) (by simp)⟩

/-- [JurgensenKonstantinidis1997, §6, p. 554]: the intercodes of index `1` are the comma-free
codes. -/
theorem isIntercode_one_iff : IsIntercode 1 K ↔ IsCommaFree K := by
  refine and_congr_right fun _ => ⟨fun h u₁ hu₁ u₂ hu₂ v hv w₁ w₂ h₁ h₂ heq => ?_, ?_⟩
  · exact h [u₁, u₂] [v] rfl rfl (by simp [hu₁, hu₂]) (by simp [hv]) w₁ w₂ h₁ h₂ (by simp [heq])
  · intro h us vs hus hvs huK hvK w₁ w₂ h₁ h₂ heq
    obtain ⟨u₁, u₂, rfl⟩ := List.length_eq_two.mp hus
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hvs
    exact h u₁ (huK _ (by simp)) u₂ (huK _ (by simp)) v (hvK _ (by simp)) w₁ w₂ h₁ h₂
      (by simpa using heq)

/-- [JurgensenKonstantinidis1997, §6, p. 554]: `D_{inter_{n+1}} ⊆ D_{inter_n}`, that is, every
intercode of index `n` is an intercode of index `n + 1`. If `u₀ ⋯ uₙ₊₁ = w₁ v₀ ⋯ vₙ w₂`, either
dropping `u₀` and `v₀`, or dropping `uₙ₊₁` and `vₙ`, gives a violation of index `n`; otherwise
`u₁ ⋯ uₙ` lies strictly inside `v₀ ⋯ vₙ`. The source states the inclusion is proper; here that
is shown only for `n = 1` (`isIntercode_two_not_isInfixFree`). -/
theorem IsIntercode.succ (hK : IsIntercode n K) : IsIntercode (n + 1) K := by
  refine ⟨hK.1, fun us vs hus hvs huK hvK w₁ w₂ h₁ h₂ heq => ?_⟩
  obtain ⟨u, us', rfl⟩ := List.exists_cons_of_length_eq_add_one hus
  obtain ⟨us'', ul, rfl⟩ : ∃ l a, us' = l ++ [a] := by
    rcases List.eq_nil_or_concat us' with rfl | ⟨l, a, rfl⟩
    · simp at hus
    · exact ⟨l, a, by simp⟩
  obtain ⟨vs'', vl, hvs''⟩ : ∃ l a, vs = l ++ [a] := by
    rcases List.eq_nil_or_concat vs with rfl | ⟨l, a, rfl⟩
    · simp at hvs
    · exact ⟨l, a, by simp⟩
  obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_length_eq_add_one hvs
  simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add,
    Nat.add_right_cancel_iff] at hus hvs
  have hvs₂ : vs''.length = n := by
    have := congrArg List.length hvs''
    simp only [List.length_cons, List.length_append, List.length_nil] at this
    omega
  have hnil : ∀ x ∈ K, x ≠ [] := fun x hx h => hK.1 (h ▸ hx)
  have hv := hnil v (hvK v (by simp))
  have hvl := hnil vl (hvK vl (by simp [hvs'']))
  -- the left end: `u` ends before `w₁ v` does, or `u = w₁ v c`
  obtain ⟨c, rfl⟩ : ∃ c, u = w₁ ++ v ++ c := by
    have h' : u ++ (us'' ++ [ul]).flatten = (w₁ ++ v) ++ (vs'.flatten ++ w₂) := by
      simpa [List.append_assoc] using heq
    rcases List.append_eq_append_iff.mp h' with ⟨r, hr, hr'⟩ | ⟨c, hc, -⟩
    · by_cases hr0 : r = []
      · exact ⟨[], by simp_all⟩
      exact (hK.2 (us'' ++ [ul]) vs' (by simp [hus]) hvs (fun x hx => huK x (by simp [hx]))
        (fun x hx => hvK x (by simp [hx])) r w₂ hr0 h₂ (by rw [hr', List.append_assoc])).elim
    · exact ⟨c, hc⟩
  -- the right end: `ul` starts after `vl w₂` does, or `ul = d vl w₂`
  obtain ⟨d, rfl⟩ : ∃ d, ul = d ++ vl ++ w₂ := by
    have h' : ((w₁ ++ v ++ c) :: us'').flatten ++ ul = (w₁ ++ vs''.flatten) ++ (vl ++ w₂) := by
      simpa [hvs'', List.append_assoc] using heq
    rcases List.append_eq_append_iff.mp h' with ⟨r, -, hr'⟩ | ⟨r, hr, hr'⟩
    · exact ⟨r, by simp [hr']⟩
    · by_cases hr0 : r = []
      · exact ⟨[], by simp_all⟩
      exact (hK.2 ((w₁ ++ v ++ c) :: us'') vs'' (by simp [hus]) hvs₂
        (fun x hx => huK x (by
          simp only [List.mem_cons, List.mem_append] at hx ⊢
          tauto))
        (fun x hx => hvK x (by simp [hvs'', hx])) w₁ r h₁ hr0
        (by simpa [List.append_assoc] using hr)).elim
  -- the middle: `u₁ ⋯ uₙ` lies strictly inside `v₀ ⋯ vₙ`
  have hmid : vs'.flatten = c ++ us''.flatten ++ (d ++ vl) := by
    have h := heq.symm
    simp only [List.flatten_cons, List.flatten_append, List.append_assoc,
      List.append_cancel_left_eq] at h
    exact List.append_cancel_right (by simpa [List.append_assoc] using h)
  exact hK.2 (v :: vs') us'' (by simp [hvs]) hus hvK (fun x hx => huK x (by simp [hx]))
    (v ++ c) (d ++ vl) (by simp [hv]) (by simp [hvl]) (by simp [hmid, List.append_assoc])

/-- [JurgensenKonstantinidis1997, §6, p. 554]: `𝓛_{inter_n} ⊆ 𝓛_{inter_m}` for `n ≤ m`. -/
theorem IsIntercode.mono {m : ℕ} (hK : IsIntercode n K) (hnm : n ≤ m) : IsIntercode m K := by
  induction hnm with
  | refl => exact hK
  | step _ ih => exact ih.succ

/-- Condition `C_{inter_n}` [JurgensenKonstantinidis1997, §6, p. 554]: a language is
`D_{inter_n}`-dependent iff it is not an intercode of index `n`. -/
@[expose] def intercodeDependent (n : ℕ) : Set (Set (List α)) :=
  {L | ¬ IsIntercode n L}

/-- [JurgensenKonstantinidis1997, §6, p. 554]: `D_{inter_n}` is a `(2n + 2)`-dependence system;
a violation involves at most `2n + 1` words. -/
theorem isNDependenceSystem_intercodeDependent (n : ℕ) :
    IsNDependenceSystem (2 * n + 2) (intercodeDependent (α := α) n) := by
  classical
  intro L
  refine ⟨fun hL => ?_, fun ⟨L', hL', _, _, hD⟩ h => hD (h.anti hL')⟩
  simp only [intercodeDependent, IsIntercode, Set.mem_ofPred_eq, not_and_or, not_not,
    not_forall] at hL
  rcases hL with hε | ⟨us, vs, hus, hvs, huL, hvL, w₁, w₂, h₁, h₂, heq⟩
  · refine ⟨{[]}, by simpa using hε, ?_, by simp, fun h => h.1 rfl⟩
    rw [Set.encard_singleton]
    exact_mod_cast (show 1 < 2 * n + 2 by omega)
  · refine ⟨{x | x ∈ us ∨ x ∈ vs}, fun x hx => hx.elim (huL x) (hvL x), ?_, ?_, ?_⟩
    · have : {x | x ∈ us ∨ x ∈ vs} = ((us ++ vs).toFinset : Set (List α)) := by
        ext; simp
      rw [this, Set.encard_coe_eq_coe_finsetCard]
      have := (us ++ vs).toFinset_card_le
      simp only [List.length_append, hus, hvs] at this
      exact_mod_cast (show (us ++ vs).toFinset.card < 2 * n + 2 by omega)
    · obtain ⟨u, us', rfl⟩ := List.exists_cons_of_length_eq_add_one hus
      exact ⟨u, by simp⟩
    · exact fun h => h.2 us vs hus hvs (fun u hu => Or.inl hu) (fun v hv => Or.inr hv) w₁ w₂
        h₁ h₂ heq

/-- [JurgensenKonstantinidis1997, §6, p. 555]: intercodes are prefix codes. -/
theorem IsIntercode.isPrefixFree (hK : IsIntercode n K) : IsPrefixFree K := by
  rintro x hx y hy ⟨t, rfl⟩
  by_contra ht
  have ht : t ≠ [] := fun h => ht (by simp [h])
  refine hK.2 (List.replicate n x ++ [x ++ t]) (List.replicate n x) (by simp) (by simp)
    (fun u hu => by
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hu
      rcases hu with ⟨-, rfl⟩ | rfl <;> assumption)
    (fun u hu => (List.eq_of_mem_replicate hu) ▸ hx) x t
    (fun h => hK.1 (h ▸ hx)) ht ?_
  simp only [List.flatten_append, List.flatten_singleton, ← List.append_assoc]
  congr 1
  rw [← List.flatten_concat, ← List.replicate_succ', List.replicate_succ, List.flatten_cons]

/-- [JurgensenKonstantinidis1997, §6, p. 555]: intercodes are suffix codes. -/
theorem IsIntercode.isSuffixFree (hK : IsIntercode n K) : IsSuffixFree K := by
  rintro x hx y hy ⟨t, rfl⟩
  by_contra ht
  have ht : t ≠ [] := fun h => ht (by simp [h])
  refine hK.2 ((t ++ x) :: List.replicate n x) (List.replicate n x) (by simp) (by simp)
    (fun u hu => by
      simp only [List.mem_cons, List.mem_replicate] at hu
      rcases hu with rfl | ⟨-, rfl⟩ <;> assumption)
    (fun u hu => (List.eq_of_mem_replicate hu) ▸ hx) t x ht
    (fun h => hK.1 (h ▸ hx)) ?_
  simp only [List.flatten_cons, List.append_assoc]
  congr 1
  rw [← List.flatten_cons, ← List.replicate_succ, List.replicate_succ', List.flatten_append,
    List.flatten_singleton]

/-- `(ab)ⁿ⁺¹ = a (ba)ⁿ b`. -/
private theorem flatten_replicate_succ_append (a b : List α) (n : ℕ) :
    (List.replicate (n + 1) (a ++ b)).flatten = a ++ (List.replicate n (b ++ a)).flatten ++ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ, List.flatten_cons]
    simp

/-- [JurgensenKonstantinidis1997, §6, p. 555]: every word of an intercode is primitive. -/
theorem IsIntercode.isPrimitive (hK : IsIntercode n K) {w : List α} (hw : w ∈ K) :
    IsPrimitive w := by
  refine ⟨List.length_pos_of_ne_nil fun h => hK.1 (h ▸ hw), fun k hk hkl hrot => ?_⟩
  rw [List.rotate_eq_drop_append_take hkl.le] at hrot
  have hx : w.take k ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
  have hy : w.drop k ≠ [] := by rw [Ne, List.drop_eq_nil_iff]; omega
  refine hK.2 (List.replicate (n + 1) w) (List.replicate n w) (by simp) (by simp)
    (fun u hu => (List.eq_of_mem_replicate hu) ▸ hw)
    (fun u hu => (List.eq_of_mem_replicate hu) ▸ hw) _ _ hx hy ?_
  conv_lhs => rw [← List.take_append_drop k w, flatten_replicate_succ_append, hrot]

/-- If a codeword `m = u s` with `u, s` nonempty is followed by at least `n` codewords `Ms`, the
product `X` of `n` codewords cannot start right after `u`: either `X` covers `s` and the first
`n` words of `Ms`, or `m` and the first `n` words of `Ms` strictly contain `X`. -/
private theorem false_of_mem_strictly_inside (hK : IsIntercode n K) {L Ms : List (List α)}
    (hL : L.length = n) (hLK : ∀ x ∈ L, x ∈ K) (hMs : ∀ x ∈ Ms, x ∈ K) (hlen : n ≤ Ms.length)
    {m u s v : List α} (hm : m ∈ K) (hu : u ≠ []) (hs : s ≠ []) (hmus : m = u ++ s)
    (h : s ++ Ms.flatten = L.flatten ++ v) : False := by
  have hT : (Ms.take n).length = n := by simp [hlen]
  have hTK : ∀ x ∈ Ms.take n, x ∈ K := fun x hx => hMs x (List.mem_of_mem_take hx)
  have ha (a : List α) (hX : L.flatten = s ++ (Ms.take n).flatten ++ a) : False := by
    obtain ⟨r, L', rfl⟩ := List.exists_cons_of_length_eq_add_one
      (show L.length = n - 1 + 1 by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp_all [List.length_eq_zero_iff]
        · omega)
    have hr : r ∈ K := hLK r (by simp)
    have hr0 : r ≠ [] := fun h => hK.1 (h ▸ hr)
    refine hK.2 (r :: L' ++ [r]) (Ms.take n) (by simp_all) hT
      (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        exacts [hLK x hx, hr]) hTK s (a ++ r) hs (by simp [hr0]) ?_
    rw [List.flatten_append, hX]
    simp
  rw [← List.take_append_drop n Ms, List.flatten_append, ← List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨a, hX, -⟩ | ⟨c, hc, -⟩
  · exact ha a hX
  · by_cases hc0 : c = []
    · exact ha [] (by simp_all)
    refine hK.2 (m :: Ms.take n) L (by simp [hT]) hL
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        exacts [hm, hTK x hx]) hLK u c hu hc0 ?_
    rw [List.flatten_cons, hmus, List.append_assoc, hc, List.append_assoc]

/-- [JurgensenKonstantinidis1997, §6, pp. 554–555]: an intercode of index `n` is uniformly
synchronous with delay `n` (for index `1`, comma-free codes have synchronization delay `1`). If
`n` codewords occur in a message, every factorization of the message cuts right before them. -/
theorem IsIntercode.isUniformlySynchronous (hK : IsIntercode n K) : IsUniformlySynchronous K n := by
  intro L hL hLK u v huv
  obtain ⟨Ms, hMs, hMsK⟩ := Language.mem_kstar.mp huv
  suffices ∃ j, (Ms.take j).flatten = u by
    obtain ⟨j, hj⟩ := this
    have hdrop : L.flatten ++ v = (Ms.drop j).flatten := by
      rw [← List.take_append_drop j Ms, List.flatten_append, hj, List.append_assoc] at hMs
      exact List.append_cancel_left hMs
    refine ⟨?_, hdrop ▸ Language.join_mem_kstar fun x hx => hMsK x (List.mem_of_mem_drop hx)⟩
    rw [← hj, ← List.flatten_append]
    exact Language.join_mem_kstar fun x hx => (List.mem_append.mp hx).elim
      (fun hx => hMsK x (List.mem_of_mem_take hx)) (hLK x)
  clear huv
  induction Ms generalizing u with
  | nil => exact ⟨0, by simp_all⟩
  | cons m Ms ih =>
    rw [List.flatten_cons, List.append_assoc] at hMs
    rcases List.append_eq_append_iff.mp hMs with ⟨s, hm, hs⟩ | ⟨c, hu, hc⟩
    · by_cases hs0 : s = []
      · exact ⟨1, by simp [hm, hs0]⟩
      by_cases hu0 : u = []
      · exact ⟨0, by simp [hu0]⟩
      exact (false_of_mem_strictly_inside hK hL hLK (Ms := Ms ++ L)
        (fun x hx => (List.mem_append.mp hx).elim (fun hx => hMsK x (by simp [hx])) (hLK x))
        (by simp [hL]) (v := v ++ L.flatten) (hMsK m (by simp)) hu0 hs0 hm
        (by rw [List.flatten_append, ← List.append_assoc, ← hs, List.append_assoc])).elim
    · obtain ⟨j, hj⟩ := ih c (by rw [hc, List.append_assoc])
        (fun x hx => hMsK x (by simp [hx]))
      exact ⟨j + 1, by simp [hu, hj]⟩

/-- A primitive word `w` does not occur strictly inside `ww`. -/
private theorem ne_append_of_isPrimitive {w w₁ w₂ : List α} (hw : IsPrimitive w)
    (h₁ : w₁ ≠ []) (h₂ : w₂ ≠ []) : w ++ w ≠ w₁ ++ w ++ w₂ := by
  intro heq
  have hlen := congrArg List.length heq
  simp only [List.length_append] at hlen
  have h₁' := List.length_pos_of_ne_nil h₁
  have h₂' := List.length_pos_of_ne_nil h₂
  rw [List.append_assoc] at heq
  rcases List.append_eq_append_iff.mp heq with ⟨a, rfl, -⟩ | ⟨z, rfl, hz⟩
  · simp only [List.length_append] at hlen
    omega
  simp only [List.length_append] at hlen
  refine hw.2 w₁.length h₁' (by simp; omega) ?_
  have hzw : w₁ ++ z = z ++ w₁ := by
    have h3 : (w₁ ++ z) ++ w₂ = (z ++ w₁) ++ z := by simpa [List.append_assoc] using hz
    have := congrArg (List.take (w₁ ++ z).length) h3
    rwa [List.take_left' rfl, List.take_left' (by simp [Nat.add_comm])] at this
  rw [List.rotate_append_length_eq, hzw]

/-- [JurgensenKonstantinidis1997, §6, p. 555]: for `n ≥ 1`, a single word is an intercode of
index `n` iff it is primitive. -/
theorem isIntercode_singleton_iff (hn : n ≠ 0) {w : List α} :
    IsIntercode n {w} ↔ IsPrimitive w := by
  refine ⟨fun h => h.isPrimitive rfl, fun hw => (IsIntercode.mono ?_ (by omega : 1 ≤ n))⟩
  refine isIntercode_one_iff.mpr ⟨fun h => (List.length_pos_iff.mp hw.1) h.symm, ?_⟩
  rintro u₁ rfl u₂ rfl v rfl w₁ w₂ h₁ h₂
  exact ne_append_of_isPrimitive hw h₁ h₂

/-- An occurrence `U = w₁ V w₂` with nonempty `w₁, w₂` is at an offset `0 < i` with
`i + |V| < |U|`. -/
private theorem exists_offset_of_eq_append {U V w₁ w₂ : List α} (h₁ : w₁ ≠ []) (h₂ : w₂ ≠ [])
    (h : U = w₁ ++ V ++ w₂) :
    ∃ i, 0 < i ∧ i + V.length < U.length ∧ (U.drop i).take V.length = V := by
  subst h
  refine ⟨w₁.length, List.length_pos_of_ne_nil h₁, ?_, by simp [List.append_assoc]⟩
  simp only [List.length_append]
  have := List.length_pos_of_ne_nil h₂
  omega

/-- [JurgensenKonstantinidis1997, §6, p. 555]: `{0, 1101011}` is an intercode of index `2` but
neither an infix code nor an intercode of index `1`, for any two distinct letters `0 = a` and
`1 = b`. In particular `𝓛_{inter_1} ⊊ 𝓛_{inter_2}`. -/
theorem isIntercode_two_not_isInfixFree {a b : α} (hab : a ≠ b) :
    IsIntercode 2 ({[a], [b, b, a, b, a, b, b]} : Set (List α)) ∧
      ¬ IsInfixFree ({[a], [b, b, a, b, a, b, b]} : Set (List α)) ∧
      ¬ IsIntercode 1 ({[a], [b, b, a, b, a, b, b]} : Set (List α)) := by
  have hinf : ¬ IsInfixFree ({[a], [b, b, a, b, a, b, b]} : Set (List α)) := fun h => by
    simpa using h [a] (by simp) _ (by simp) ⟨[b, b], [b, a, b, b], rfl⟩
  refine ⟨⟨by simp, fun us vs hus hvs huK hvK w₁ w₂ h₁ h₂ heq => ?_⟩, hinf,
    fun h => hinf (isIntercode_one_iff.mp h).isInfixFree⟩
  obtain ⟨i, hi0, hilen, hi⟩ := exists_offset_of_eq_append h₁ h₂ heq
  obtain ⟨u₁, u₂, u₃, rfl⟩ := List.length_eq_three.mp hus
  obtain ⟨v₁, v₂, rfl⟩ := List.length_eq_two.mp hvs
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff] at huK hvK
  obtain ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ := huK <;> obtain ⟨rfl | rfl, rfl | rfl⟩ := hvK <;>
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.append_nil, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd] at hilen hi <;>
    (have := Nat.lt_sub_of_add_lt hilen; interval_cases i) <;> simp [hab, hab.symm] at hi

/-- An `m`-*intercode of index `n`* (condition `C_{m-inter_n}`) [JurgensenKonstantinidis1997, §6,
p. 555]: every subset with at most `m` elements is an intercode of index `n`. -/
@[expose] def IsMIntercodeOfIndex (m n : ℕ) (K : Set (List α)) : Prop :=
  ∀ L ⊆ K, L.encard ≤ m → IsIntercode n L

/-- An `m`-*intercode* (condition `C_{m-inter}`) [JurgensenKonstantinidis1997, §6, p. 555]: every
subset with at most `m` elements is an intercode of some index. -/
@[expose] def IsMIntercode (m : ℕ) (K : Set (List α)) : Prop :=
  ∀ L ⊆ K, L.encard ≤ m → ∃ n, IsIntercode n L

/-- [JurgensenKonstantinidis1997, §6, p. 555]: `𝓛_{1-inter} = Q`, the languages of primitive
words. -/
theorem isMIntercode_one_iff : IsMIntercode 1 K ↔ ∀ w ∈ K, IsPrimitive w := by
  refine ⟨fun h w hw => ?_, fun h L hLK hL => ?_⟩
  · obtain ⟨n, hn⟩ := h {w} (by simpa using hw) (by simp)
    exact hn.isPrimitive rfl
  · refine ⟨1, ?_⟩
    rcases Set.encard_le_one_iff_eq.mp hL with rfl | ⟨w, rfl⟩
    · exact isIntercode_empty 1
    · exact (isIntercode_singleton_iff one_ne_zero).mpr (h w (by simpa using hLK))

/-- [JurgensenKonstantinidis1997, §7, p. 566]: `𝓛_{m-inter_n} = 𝓛_{m+1,{D_{inter_n}}}`. -/
theorem isMIntercodeOfIndex_iff_isMIndependent {m : ℕ} :
    IsMIntercodeOfIndex m n K ↔
      IsMIndependent (m + 1) (fun _ : Unit => intercodeDependent (α := α) n) K := by
  simp only [IsMIntercodeOfIndex, IsMIndependent, intercodeDependent, Set.mem_ofPred_eq, not_not,
    exists_const]
  refine forall₂_congr fun L _ => imp_congr_left ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact (ENat.lt_add_one_iff (by simp)).symm

/-- [JurgensenKonstantinidis1997, §7, pp. 566–567, and Fig. 6.2]: by Theorem 7.5(b), the
hierarchy of `m`-intercodes of index `n` collapses at `m = 2n + 1`: for `m ≥ 2n + 1` the
`m`-intercodes of index `n` are the intercodes of index `n`. -/
theorem isMIntercodeOfIndex_iff {m : ℕ} (hm : 2 * n + 1 ≤ m) :
    IsMIntercodeOfIndex m n K ↔ IsIntercode n K := by
  rw [isMIntercodeOfIndex_iff_isMIndependent,
    isMIndependent_iff_exists_notMem (n := fun _ => 2 * n + 2)
      (fun _ => isNDependenceSystem_intercodeDependent n) (by simp; omega)]
  simp [intercodeDependent]

/-- `𝓛_{m-inter} = 𝓛_{m+1,𝔻}` for the family `𝔻 = (D_{inter_n})_{n ∈ ℕ}`. This is the analogue
for `m`-intercodes of the identity `𝓛_{m-inter_n} = 𝓛_{m+1,{D_{inter_n}}}` that
[JurgensenKonstantinidis1997, §7, p. 566] states for a fixed index; the chapter does not state
it. -/
theorem isMIntercode_iff_isMIndependent {m : ℕ} :
    IsMIntercode m K ↔ IsMIndependent (m + 1) (fun n => intercodeDependent (α := α) n) K := by
  simp only [IsMIntercode, IsMIndependent, intercodeDependent, Set.mem_ofPred_eq, not_not]
  refine forall₂_congr fun L _ => imp_congr_left ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact (ENat.lt_add_one_iff (by simp)).symm

/-- [JurgensenKonstantinidis1997, §6, p. 555]: `D_{m-inter_n}` is an `(m + 1)`-dependence
system. -/
theorem isNDependenceSystem_setOf_not_isMIntercodeOfIndex (m n : ℕ) :
    IsNDependenceSystem (m + 1) {L : Set (List α) | ¬ IsMIntercodeOfIndex m n L} := by
  simp_rw [isMIntercodeOfIndex_iff_isMIndependent]
  exact isNDependenceSystem_setOf_not_isMIndependent ⟨(), fun h => h (isIntercode_empty n)⟩

/-- [JurgensenKonstantinidis1997, §6, p. 555]: `D_{m-inter}` is an `(m + 1)`-dependence
system. -/
theorem isNDependenceSystem_setOf_not_isMIntercode (m : ℕ) :
    IsNDependenceSystem (m + 1) {L : Set (List α) | ¬ IsMIntercode m L} := by
  simp_rw [isMIntercode_iff_isMIndependent]
  exact isNDependenceSystem_setOf_not_isMIndependent ⟨0, fun h => h (isIntercode_empty 0)⟩

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: `𝓛_{inter_n} ⊆ 𝓛_{m-inter_n}`. -/
theorem IsIntercode.isMIntercodeOfIndex {m : ℕ} (hK : IsIntercode n K) :
    IsMIntercodeOfIndex m n K :=
  fun _ hL _ => hK.anti hL

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: `𝓛_{m-inter_n} ⊆ 𝓛_{m'-inter_n}` for `m' ≤ m`. -/
theorem IsMIntercodeOfIndex.of_le {m m' : ℕ} (h : IsMIntercodeOfIndex m n K) (hm : m' ≤ m) :
    IsMIntercodeOfIndex m' n K :=
  fun L hL hc => h L hL (hc.trans (by exact_mod_cast hm))

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: `𝓛_{m-inter_n} ⊆ 𝓛_{m-inter_{n'}}` for `n ≤ n'`. -/
theorem IsMIntercodeOfIndex.mono {m n' : ℕ} (h : IsMIntercodeOfIndex m n K) (hn : n ≤ n') :
    IsMIntercodeOfIndex m n' K :=
  fun L hL hc => (h L hL hc).mono hn

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: `𝓛_{m-inter_n} ⊆ 𝓛_{m-inter}`. -/
theorem IsMIntercodeOfIndex.isMIntercode {m : ℕ} (h : IsMIntercodeOfIndex m n K) :
    IsMIntercode m K :=
  fun L hL hc => ⟨n, h L hL hc⟩

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: `𝓛_{m-inter} ⊆ 𝓛_{m'-inter}` for `m' ≤ m`. -/
theorem IsMIntercode.of_le {m m' : ℕ} (h : IsMIntercode m K) (hm : m' ≤ m) : IsMIntercode m' K :=
  fun L hL hc => h L hL (hc.trans (by exact_mod_cast hm))

/-- [JurgensenKonstantinidis1997, §6, p. 555, and Fig. 6.2]: `𝓛_{1-inter} ⊆ 𝓛_{2-code}`, since
`𝓛_{1-inter} = Q` (`isMIntercode_one_iff`). The inclusion is proper by
`isNCode_two_not_isMIntercode_one`. -/
theorem IsMIntercode.isNCode_two (h : IsMIntercode 1 K) : IsNCode 2 K :=
  isNCode_two_setOf_isPrimitive.anti fun w hw => isMIntercode_one_iff.mp h w hw

/-- [JurgensenKonstantinidis1997, §6, p. 555]: `𝓛_{1-inter} ⊊ 𝓛_{2-code}`, witnessed by `{00}`
for any letter `0`. -/
theorem isNCode_two_not_isMIntercode_one (a : α) :
    IsNCode 2 ({[a, a]} : Set (List α)) ∧ ¬ IsMIntercode 1 ({[a, a]} : Set (List α)) := by
  refine ⟨isNCode_two_iff.mpr ⟨by simp, by simp⟩, fun h => ?_⟩
  exact (isMIntercode_one_iff.mp h _ rfl).2 1 (by simp) (by simp) (by simp)

/-- [JurgensenKonstantinidis1997, §6, p. 555, and Fig. 6.2]: `𝓛_{2-inter} ⊆ 𝓛_b ∩ Q`: every
`2`-intercode is a bifix code of primitive words. For distinct `x, y ∈ K`, the intercode `{x, y}`
is prefix- and suffix-free. The inclusion is proper by `isBiprefix_not_isMIntercode_two`. -/
theorem IsMIntercode.isBiprefix (h : IsMIntercode 2 K) :
    IsBiprefix K ∧ ∀ w ∈ K, IsPrimitive w := by
  have hpair {x y : List α} (hx : x ∈ K) (hy : y ∈ K) : ∃ n, IsIntercode n {x, y} :=
    h {x, y} (Set.insert_subset_iff.mpr ⟨hx, by simpa using hy⟩)
      ((Set.encard_insert_le _ _).trans (by simp; norm_num))
  refine ⟨⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩,
    isMIntercode_one_iff.mp (h.of_le one_le_two)⟩
  · obtain ⟨n, hn⟩ := hpair hx hy
    exact hn.isPrefixFree x (by simp) y (by simp) hxy
  · obtain ⟨n, hn⟩ := hpair hx hy
    exact hn.isSuffixFree x (by simp) y (by simp) hxy

/-- [JurgensenKonstantinidis1997, §6, p. 555]: `𝓛_{2-inter} ⊊ 𝓛_b ∩ Q`, witnessed by `{01, 10}`
for any two distinct letters `0 = a` and `1 = b`: it is a bifix code of primitive words, but
`(01)ⁿ⁺¹ = 0 (10)ⁿ 1` shows that it is not an intercode of any index. -/
theorem isBiprefix_not_isMIntercode_two {a b : α} (hab : a ≠ b) :
    IsBiprefix ({[a, b], [b, a]} : Set (List α)) ∧
      (∀ w ∈ ({[a, b], [b, a]} : Set (List α)), IsPrimitive w) ∧
      ¬ IsMIntercode 2 ({[a, b], [b, a]} : Set (List α)) := by
  classical
  have hlen : ∀ w ∈ ({[a, b], [b, a]} : Set (List α)), w.length = 2 := by simp
  refine ⟨⟨fun x hx y hy hxy => hxy.eq_of_length (by rw [hlen x hx, hlen y hy]),
    fun x hx y hy hxy => hxy.eq_of_length (by rw [hlen x hx, hlen y hy])⟩, ?_, fun h => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨isPrimitive_of_count_eq_one (a := a) (by simp [hab.symm]),
      isPrimitive_of_count_eq_one (a := a) (by simp [hab.symm])⟩
  obtain ⟨n, hn⟩ := h _ subset_rfl ((Set.encard_insert_le _ _).trans (by simp; norm_num))
  exact hn.2 (List.replicate (n + 1) [a, b]) (List.replicate n [b, a]) (by simp) (by simp)
    (fun u hu => by simp [List.eq_of_mem_replicate hu])
    (fun u hu => by simp [List.eq_of_mem_replicate hu]) [a] [b] (by simp) (by simp)
    (flatten_replicate_succ_append [a] [b] n)

end Cslib.Language
