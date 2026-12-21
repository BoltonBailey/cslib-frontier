/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.BifixSemaphore
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Bounds.Basic
import Mathlib.Data.List.SplitLengths
import Mathlib.Data.Set.Card

/-!
# Infix and outfix codes that are maximal prefix codes are full uniform codes

A *uniform code* (block code) is a language `K ⊆ Xⁿ` for some `n ≥ 1`
[JurgensenKonstantinidis1997, p. 554]. It is maximal among uniform codes exactly when it is
the full uniform code `Xⁿ`. Jürgensen and Konstantinidis [JurgensenKonstantinidis1997,
Theorem 10.3, p. 584] relate maximality among infix, outfix and p-infix codes to maximality
among uniform codes:

* (l) an infix code which is a maximal prefix code or a maximal suffix code is a maximal uniform
  code, hence of the form `Xⁿ`;
* (m) an outfix code which is a maximal prefix code or a maximal suffix code is a maximal uniform
  code;
* (n) an infix code or outfix code is a maximal code iff it is a maximal prefix code, iff it is a
  maximal uniform code;
* (o) a p-infix code is a maximal suffix code iff it is a maximal uniform code, and dually an
  s-infix code is a maximal prefix code iff it is a maximal uniform code.

The proof of (l) uses Theorem 10.3(g), (i): an infix code that is a maximal prefix code is a
right semaphore code, so for any codeword `u` and nonempty word `f` some prefix `f ++ t` of
`f ++ u` is a codeword. Running this along the suffixes of a codeword `c` with its last letter
removed shows `c.length ≤ u.length`, so all codewords have the same length. For (o), a p-infix
suffix code is an infix code.

For (m) and the outfix half of (n), let `L` be an outfix code that is a maximal prefix code. If
`P ++ w ∈ L` with `|w| = k`, then every `P ++ w'` with `|w'| = k` is in `L`; this is proved by
induction on `k`. In the inductive step, `P ++ c :: X^k ⊆ L` and we must find a codeword
`P ++ d :: s` with `|s| = k`. Otherwise, deleting factors from codewords shows that the letter at
distance `k + 1` from the end of a codeword below `P ++ [d]` avoids `c`; descending along such
codewords enlarges this set of avoided letters by one at every step, which is impossible over a
finite alphabet. Taking `P = []` gives `L = X^n`.

The finiteness of the alphabet is needed: over `ℕ`, the words `v ++ [|v|]` with `v[i] ≠ i` for all
`i` form an outfix code that is a maximal prefix code containing `[0]` and `[1, 1]` (checked at
the end of this file). Over arbitrary alphabets, (m) and (n) for outfix codes still hold for
languages of bounded word length, proved by induction on the bound.

The source works over finite alphabets with at least two letters [JurgensenKonstantinidis1997,
p. 522]. The statements for (l), (o) and the bounded variants allow any alphabet; those for (m)
and the outfix half of (n) assume `[Finite α]` and allow one-letter and empty alphabets.

## Main definitions

* `Cslib.Language.IsUniformCode`: a language of words of one common positive length.
* `Cslib.Language.IsMaximalUniformCode`: a uniform code admitting no strict uniform superset.

## Main results

* `Cslib.Language.isMaximalUniformCode_iff`: the maximal uniform codes are the languages `Xⁿ`
  with `n ≥ 1`.
* `Cslib.Language.IsMaximalUniformCode.isMaximalPrefixCode`,
  `Cslib.Language.IsMaximalUniformCode.isMaximalSuffixCode`,
  `Cslib.Language.IsMaximalUniformCode.isMaximalCode`: `Xⁿ` is a maximal prefix, suffix and
  general code.
* `Cslib.Language.IsInfixFree.isMaximalUniformCode_of_isMaximalPrefixCode`,
  `Cslib.Language.IsInfixFree.isMaximalUniformCode_of_isMaximalSuffixCode`: Theorem 10.3(l).
* `Cslib.Language.IsInfixFree.tfae_maximal`: Theorem 10.3(n) for infix codes.
* `Cslib.Language.IsPInfix.isMaximalSuffixCode_iff`,
  `Cslib.Language.IsSInfix.isMaximalPrefixCode_iff`: Theorem 10.3(o).
* `Cslib.Language.IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode`,
  `Cslib.Language.IsOutfixFree.isMaximalUniformCode_of_isMaximalSuffixCode`: Theorem 10.3(m) over
  finite alphabets.
* `Cslib.Language.IsOutfixFree.tfae_maximal`: Theorem 10.3(n) for outfix codes over finite
  alphabets.
* `Cslib.Language.IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode_of_bddAbove`,
  `Cslib.Language.IsOutfixFree.isMaximalUniformCode_of_isMaximalSuffixCode_of_bddAbove`,
  `Cslib.Language.IsOutfixFree.tfae_maximal_of_bddAbove`: Theorem 10.3(m), (n) for outfix codes
  of bounded word length over arbitrary alphabets.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*} {L : Set (List α)}

/-- A *uniform code* (block code): a language of words of one common length `n ≥ 1`. -/
@[expose] def IsUniformCode (L : Set (List α)) : Prop :=
  ∃ n, 0 < n ∧ ∀ w ∈ L, w.length = n

/-- A *maximal uniform code*: a uniform code to which no nonempty word can be added without
losing uniformity. -/
@[expose] def IsMaximalUniformCode (L : Set (List α)) : Prop :=
  IsUniformCode L ∧ ∀ w ∉ L, w ≠ [] → ¬IsUniformCode (insert w L)

/-- The maximal uniform codes are exactly the full uniform codes `Xⁿ` with `n ≥ 1`. -/
theorem isMaximalUniformCode_iff :
    IsMaximalUniformCode L ↔ ∃ n, 0 < n ∧ L = {w | w.length = n} := by
  constructor
  · rintro ⟨⟨n, hn, hL⟩, hmax⟩
    refine ⟨n, hn, Set.Subset.antisymm hL fun w (hw : w.length = n) => ?_⟩
    by_contra hwL
    refine hmax w hwL (fun h => by simp [h] at hw; omega) ⟨n, hn, ?_⟩
    rintro x (rfl | hx)
    exacts [hw, hL x hx]
  · rintro ⟨n, hn, rfl⟩
    refine ⟨⟨n, hn, fun _ h => h⟩, fun w hw hw0 ⟨m, _, hm⟩ => hw ?_⟩
    have h1 := hm (List.replicate n (w.head hw0)) (by simp)
    have h2 := hm w (Set.mem_insert _ _)
    simp only [List.length_replicate] at h1
    exact h2.trans h1.symm

/-- A maximal prefix code whose words all have length `n ≥ 1` is the full uniform code `Xⁿ`. -/
private theorem IsMaximalPrefixCode.eq_setOf_length_eq {n : ℕ} (h : IsMaximalPrefixCode L)
    (hn : 0 < n) (hL : ∀ w ∈ L, w.length = n) : L = {w | w.length = n} := by
  refine Set.Subset.antisymm hL fun w (hw : w.length = n) => ?_
  by_contra hwL
  refine h.2.2 w hwL (fun h => by simp [h] at hw; omega) ?_
  have hlen : ∀ x ∈ insert w L, x.length = n := by
    rintro x (rfl | hx)
    exacts [hw, hL x hx]
  exact fun x hx y hy hxy => hxy.eq_of_length ((hlen x hx).trans (hlen y hy).symm)

/-- A maximal prefix code whose words all have the same length is a maximal uniform code. -/
private theorem IsMaximalPrefixCode.isMaximalUniformCode_of_length_eq
    (h : IsMaximalPrefixCode L) (hL : ∀ x ∈ L, ∀ y ∈ L, x.length = y.length) :
    IsMaximalUniformCode L := by
  refine isMaximalUniformCode_iff.mpr ?_
  rcases L.eq_empty_or_nonempty with hE | ⟨v, hv⟩
  · exact ⟨1, one_pos, h.eq_setOf_length_eq one_pos (by simp [hE])⟩
  · have hv0 : 0 < v.length := List.length_pos_of_ne_nil fun h0 => h.2.1 (h0 ▸ hv)
    exact ⟨_, hv0, h.eq_setOf_length_eq hv0 fun w hw => hL w hw v hv⟩

private theorem reverse_setOf_length_eq (n : ℕ) :
    _root_.Language.reverse ({w | w.length = n} : _root_.Language α) = {w | w.length = n} := by
  ext w
  change w.reverse.length = n ↔ w.length = n
  simp

/-- Reversal preserves maximality among uniform codes. -/
theorem isMaximalUniformCode_reverse_iff (L : _root_.Language α) :
    IsMaximalUniformCode L.reverse ↔ IsMaximalUniformCode L := by
  have key (K : _root_.Language α) (h : IsMaximalUniformCode K) :
      IsMaximalUniformCode K.reverse := by
    obtain ⟨n, hn, hK⟩ := isMaximalUniformCode_iff.mp h
    subst hK
    exact isMaximalUniformCode_iff.mpr ⟨n, hn, reverse_setOf_length_eq n⟩
  refine ⟨fun h => ?_, key L⟩
  simpa [_root_.Language.reverse_reverse] using key _ h

/-- A full uniform code `Xⁿ` is a maximal prefix code. -/
theorem IsMaximalUniformCode.isMaximalPrefixCode (h : IsMaximalUniformCode L) :
    IsMaximalPrefixCode L := by
  obtain ⟨n, hn, rfl⟩ := isMaximalUniformCode_iff.mp h
  refine ⟨fun x (hx : _ = n) y (hy : _ = n) hxy => hxy.eq_of_length (hx.trans hy.symm),
    fun (h0 : [].length = n) => by simp at h0; omega, fun w (hw : w.length ≠ n) hw0 hpf => ?_⟩
  rcases Nat.lt_or_gt_of_ne hw with hlt | hlt
  · have hmem : w ++ List.replicate (n - w.length) (w.head hw0) ∈ insert w {w | w.length = n} :=
      Or.inr (by simp; omega)
    have := hpf w (Set.mem_insert _ _) _ hmem (List.prefix_append _ _)
    have := congrArg List.length this
    simp at this
    omega
  · have := hpf (w.take n) (Or.inr (by simp; omega)) w (Set.mem_insert _ _) (List.take_prefix _ _)
    have := congrArg List.length this
    simp at this
    omega

/-- A full uniform code `Xⁿ` is a maximal suffix code. -/
theorem IsMaximalUniformCode.isMaximalSuffixCode (h : IsMaximalUniformCode L) :
    IsMaximalSuffixCode L := by
  exact (isMaximalSuffixCode_iff_isMaximalPrefixCode_reverse L).mpr
    ((isMaximalUniformCode_reverse_iff L).mpr h).isMaximalPrefixCode

/-- A full uniform code `Xⁿ` is a maximal code: for a nonempty word `w` of length other than
`n`, the word `wⁿ` factors both into `n` copies of `w` and into `w.length` blocks of length
`n`. -/
theorem IsMaximalUniformCode.isMaximalCode (h : IsMaximalUniformCode L) : IsMaximalCode L := by
  have hp := h.isMaximalPrefixCode
  refine ⟨hp.1.isUniquelyDecodable hp.2.1, fun w hw hud => ?_⟩
  obtain ⟨n, hn, rfl⟩ := isMaximalUniformCode_iff.mp h
  have hw0 : w ≠ [] := fun h0 => hud.epsilon_notMem (h0 ▸ Set.mem_insert _ _)
  set z := (List.replicate n w).flatten
  have hz : z.length = (List.replicate w.length n).sum := by
    simp [z, Nat.mul_comm]
  have hmap := List.map_splitLengths_length z _ hz.ge
  have hblock : ∀ b ∈ (List.replicate w.length n).splitLengths z, b.length = n := fun b hb =>
    List.eq_of_mem_replicate (hmap ▸ List.mem_map_of_mem hb)
  have heq := hud (List.replicate n w) _ (fun x hx => List.eq_of_mem_replicate hx ▸ Or.inl rfl)
    (fun b hb => Or.inr (hblock b hb)) (List.flatten_splitLengths z _ hz.le).symm
  exact hw (hblock w (heq ▸ List.mem_replicate.mpr ⟨hn.ne', rfl⟩))

/-- Along the suffixes `f` of a word free of codewords, the codewords `f ++ t` given by the
right semaphore property with `t` a prefix of `u` satisfy `f.length + t.length ≤ u.length`. -/
private theorem exists_prefix_append_mem_of_isRightSemaphore (hi : IsInfixFree L)
    (hR : IsRightSemaphore L) {u : List α} (hu : u ∈ L) :
    ∀ f : List α, f ≠ [] → (∀ v ∈ L, ¬v <:+: f) →
      ∃ t, t <+: u ∧ t ≠ [] ∧ f ++ t ∈ L ∧ f.length + t.length ≤ u.length := by
  intro f
  induction f with
  | nil => exact fun h => absurd rfl h
  | cons g f' ih =>
    intro _ hf
    obtain ⟨k, hk, x, hx⟩ := hR.2.2 (g :: f') u hu
    rcases List.prefix_or_prefix_of_prefix ⟨x, hx.symm⟩ (List.prefix_append (g :: f') u)
      with h | ⟨t, rfl⟩
    · exact absurd h.isInfix (hf k hk)
    have hux : u = t ++ x := by simpa [List.append_assoc] using hx
    have ht0 : t ≠ [] := fun h0 => hf _ hk (by simp [h0])
    have hx0 : x ≠ [] := by
      rintro rfl
      have := hi u hu _ hk ⟨g :: f', [], by simp [hux]⟩
      have := congrArg List.length this
      simp [hux] at this
      omega
    have htu : t.length < u.length := by
      simp [hux, List.length_pos_of_ne_nil hx0]
    refine ⟨t, ⟨x, hux.symm⟩, ht0, hk, ?_⟩
    by_cases hf'0 : f' = []
    · subst hf'0
      simp only [List.length_cons, List.length_nil]
      omega
    obtain ⟨t', ht'u, -, ht'L, ht'len⟩ :=
      ih hf'0 fun v hv hvf => hf v hv (hvf.trans (List.suffix_cons g f').isInfix)
    by_contra hlen
    have ht't : t' <+: t := List.prefix_of_prefix_length_le ht'u ⟨x, hux.symm⟩ (by
      simp only [List.length_cons] at hlen; omega)
    obtain ⟨s, rfl⟩ := ht't
    have := hi _ ht'L _ hk ⟨[g], s, by simp⟩
    have := congrArg List.length this
    simp at this
    omega

/-- In an infix code that is a maximal prefix code, all words have the same length. -/
private theorem IsInfixFree.length_eq_of_isMaximalPrefixCode (hi : IsInfixFree L)
    (hmp : IsMaximalPrefixCode L) : ∀ x ∈ L, ∀ y ∈ L, x.length = y.length := by
  have hR := (isInfixFree_iff_isPInfix_and_isSInfix.mp hi).1.isRightSemaphore_of_isMaximalPrefixCode
    hmp
  suffices hle : ∀ c ∈ L, ∀ u ∈ L, c.length ≤ u.length from
    fun x hx y hy => le_antisymm (hle x hx y hy) (hle y hy x hx)
  intro c hc u hu
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil fun h => hmp.2.1 (h ▸ hu)
  by_cases hc1 : c.length ≤ 1
  · omega
  have hf0 : c.dropLast ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hfree : ∀ v ∈ L, ¬v <:+: c.dropLast := fun v hv hvf => by
    obtain rfl := hi v hv c hc (hvf.trans (List.dropLast_prefix c).isInfix)
    have := hvf.length_le
    simp at this
    omega
  obtain ⟨t, -, ht0, -, hlen⟩ :=
    exists_prefix_append_mem_of_isRightSemaphore hi hR hu _ hf0 hfree
  have := List.length_pos_of_ne_nil ht0
  simp at hlen
  omega

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(l)]** An infix code which is a maximal prefix
code is a maximal uniform code, hence of the form `Xⁿ` (`isMaximalUniformCode_iff`). -/
theorem IsInfixFree.isMaximalUniformCode_of_isMaximalPrefixCode (hi : IsInfixFree L)
    (hmp : IsMaximalPrefixCode L) : IsMaximalUniformCode L :=
  hmp.isMaximalUniformCode_of_length_eq (hi.length_eq_of_isMaximalPrefixCode hmp)

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(l)]** An infix code which is a maximal suffix
code is a maximal uniform code, hence of the form `Xⁿ` (`isMaximalUniformCode_iff`). -/
theorem IsInfixFree.isMaximalUniformCode_of_isMaximalSuffixCode (hi : IsInfixFree L)
    (hms : IsMaximalSuffixCode L) : IsMaximalUniformCode L := by
  refine (isMaximalUniformCode_reverse_iff L).mp ?_
  exact ((isInfixFree_reverse_iff L).mpr hi).isMaximalUniformCode_of_isMaximalPrefixCode
    ((isMaximalSuffixCode_iff_isMaximalPrefixCode_reverse L).mp hms)

/-- A code that is a maximal code and a prefix code is a maximal prefix code. -/
private theorem IsMaximalCode.isMaximalPrefixCode_of_isPrefixFree (h : IsMaximalCode L)
    (hp : IsPrefixFree L) : IsMaximalPrefixCode L :=
  ⟨hp, h.1.epsilon_notMem, fun w hw hw0 hpf =>
    h.2 w hw (hpf.isUniquelyDecodable (by
      rintro (h0 | h0)
      exacts [hw0 h0.symm, h.1.epsilon_notMem h0]))⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(n)]** For an infix code, being a maximal code,
a maximal prefix code and a maximal uniform code are equivalent. -/
theorem IsInfixFree.tfae_maximal (hi : IsInfixFree L) :
    List.TFAE [IsMaximalCode L, IsMaximalPrefixCode L, IsMaximalUniformCode L] := by
  tfae_have 1 → 2 := fun h => h.isMaximalPrefixCode_of_isPrefixFree hi.isBiprefix.1
  tfae_have 2 → 3 := hi.isMaximalUniformCode_of_isMaximalPrefixCode
  tfae_have 3 → 1 := IsMaximalUniformCode.isMaximalCode
  tfae_finish

/-- A p-infix suffix code is an infix code. -/
private theorem IsPInfix.isInfixFree_of_isSuffixFree (hpi : IsPInfix L) (hs : IsSuffixFree L) :
    IsInfixFree L := by
  rintro x hx y hy ⟨s, t, rfl⟩
  obtain rfl := hpi x hx s t hy
  exact hs x hx _ hy ⟨s, by simp⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(o)]** A p-infix code is a maximal suffix code
iff it is a maximal uniform code. -/
theorem IsPInfix.isMaximalSuffixCode_iff (hpi : IsPInfix L) :
    IsMaximalSuffixCode L ↔ IsMaximalUniformCode L :=
  ⟨fun h => (hpi.isInfixFree_of_isSuffixFree h.1).isMaximalUniformCode_of_isMaximalSuffixCode h,
    IsMaximalUniformCode.isMaximalSuffixCode⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(o)]** An s-infix code is a maximal prefix code
iff it is a maximal uniform code. -/
theorem IsSInfix.isMaximalPrefixCode_iff (hsi : IsSInfix L) :
    IsMaximalPrefixCode L ↔ IsMaximalUniformCode L := by
  refine ⟨fun h => IsInfixFree.isMaximalUniformCode_of_isMaximalPrefixCode ?_ h,
    IsMaximalUniformCode.isMaximalPrefixCode⟩
  rintro x hx y hy ⟨s, t, rfl⟩
  obtain rfl := hsi x hx s t hy
  exact h.1 x hx _ hy ⟨t, by simp⟩

/-- The words of a maximal prefix code that start with the letter `b`, with `b` removed, form a
maximal prefix code, provided `[b]` is not a codeword. -/
private theorem IsMaximalPrefixCode.cons_quotient {b : α} (h : IsMaximalPrefixCode L)
    (hb : [b] ∉ L) : IsMaximalPrefixCode {s | b :: s ∈ L} := by
  refine ⟨fun x hx y hy hxy => List.cons_injective
      (h.1 _ hx _ hy ((List.prefix_cons_inj b).mpr hxy)), hb, fun w hw hw0 hpf => ?_⟩
  refine h.2.2 (b :: w) hw (List.cons_ne_nil _ _) ?_
  have key : ∀ z ∈ L, z <+: b :: w ∨ b :: w <+: z → z = b :: w := by
    intro z hz hcomp
    obtain ⟨z', rfl⟩ : ∃ z', z = b :: z' := by
      rcases z with _ | ⟨c, z'⟩
      · exact absurd hz h.2.1
      rcases hcomp with ⟨r, hr⟩ | ⟨r, hr⟩ <;> simp only [List.cons_append, List.cons.injEq] at hr
      exacts [⟨z', by rw [hr.1]⟩, ⟨z', by rw [hr.1]⟩]
    have hz' : z' ∈ insert w {s | b :: s ∈ L} := Or.inr hz
    rcases hcomp with hp | hp
    · rw [hpf _ hz' w (Set.mem_insert _ _) ((List.prefix_cons_inj b).mp hp)]
    · rw [hpf w (Set.mem_insert _ _) _ hz' ((List.prefix_cons_inj b).mp hp)]
  rintro x (rfl | hx) y (rfl | hy) hxy
  · rfl
  · exact (key y hy (Or.inr hxy)).symm
  · exact key x hx (Or.inl hxy)
  · exact h.1 x hx y hy hxy

/-- In an outfix code that is a maximal prefix code with all word lengths at most `M`, all
words have the same length. -/
private theorem IsOutfixFree.length_le_of_isMaximalPrefixCode (M : ℕ) :
    ∀ L : Set (List α), IsOutfixFree L → IsMaximalPrefixCode L → (∀ w ∈ L, w.length ≤ M) →
      ∀ x ∈ L, ∀ y ∈ L, x.length ≤ y.length := by
  induction M with
  | zero =>
    intro L _ hmp hM x hx
    exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hM x hx)) ▸ hx) hmp.2.1
  | succ M ih =>
    intro L ho hmp hM x hx y hy
    by_contra hlt
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil fun h => hmp.2.1 (h ▸ hx)
    have hy0 : 0 < y.length := List.length_pos_of_ne_nil fun h => hmp.2.1 (h ▸ hy)
    simp only [List.length_cons, not_le] at hlt
    have hb : [b] ∉ L := fun hb => by
      have := hmp.1 _ hb _ hx ⟨t, rfl⟩
      simp only [List.cons.injEq, true_and] at this
      simp only [← this, List.length_nil] at hlt
      omega
    set Lb := {s | b :: s ∈ L}
    have hmpb : IsMaximalPrefixCode Lb := hmp.cons_quotient hb
    have hob : IsOutfixFree Lb := fun u hu v hv ⟨p, q, r, hu', hv'⟩ => List.cons_injective
      (ho _ hu _ hv ⟨b :: p, q, r, by simp [hu'], by simp [hv']⟩)
    have hlen : ∀ z ∈ Lb, z.length = t.length := fun z hz =>
      le_antisymm (ih Lb hob hmpb (fun w hw => by simpa using hM _ hw) z hz t hx)
        (ih Lb hob hmpb (fun w hw => by simpa using hM _ hw) t hx z hz)
    have hLb := hmpb.eq_setOf_length_eq (by omega) hlen
    have hmem : b :: (List.replicate (t.length - y.length) b ++ y) ∈ L := by
      change _ ∈ Lb
      rw [hLb]
      simp only [Set.mem_ofPred_eq, List.length_append, List.length_replicate]
      omega
    have := ho y hy _ hmem
      (isOutfix_of_suffix ⟨b :: List.replicate (t.length - y.length) b, by simp⟩)
    have := congrArg List.length this
    simp at this
    omega

/-- [JurgensenKonstantinidis1997, Theorem 10.3(m)] for languages of bounded word length over an
arbitrary alphabet: an outfix code of bounded word length which is a maximal prefix code is a
maximal uniform code. Over finite alphabets the bound is not needed
(`IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode`). -/
theorem IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode_of_bddAbove
    (ho : IsOutfixFree L) (hmp : IsMaximalPrefixCode L) (hbdd : BddAbove (List.length '' L)) :
    IsMaximalUniformCode L := by
  obtain ⟨M, hM⟩ := hbdd
  have hle := IsOutfixFree.length_le_of_isMaximalPrefixCode M L ho hmp
    fun w hw => hM ⟨w, hw, rfl⟩
  exact hmp.isMaximalUniformCode_of_length_eq fun x hx y hy =>
    le_antisymm (hle x hx y hy) (hle y hy x hx)

/-- [JurgensenKonstantinidis1997, Theorem 10.3(m)] for languages of bounded word length over an
arbitrary alphabet: an outfix code of bounded word length which is a maximal suffix code is a
maximal uniform code. Over finite alphabets the bound is not needed
(`IsOutfixFree.isMaximalUniformCode_of_isMaximalSuffixCode`). -/
theorem IsOutfixFree.isMaximalUniformCode_of_isMaximalSuffixCode_of_bddAbove
    (ho : IsOutfixFree L) (hms : IsMaximalSuffixCode L) (hbdd : BddAbove (List.length '' L)) :
    IsMaximalUniformCode L := by
  refine (isMaximalUniformCode_reverse_iff L).mp ?_
  refine IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode_of_bddAbove
    ((isOutfixFree_reverse_iff L).mpr ho)
    ((isMaximalSuffixCode_iff_isMaximalPrefixCode_reverse L).mp hms) ?_
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  simpa using hM ⟨w.reverse, hw, rfl⟩

/-- [JurgensenKonstantinidis1997, Theorem 10.3(n)] for outfix codes of bounded word length over
an arbitrary alphabet: for an outfix code of bounded word length, being a maximal code, a maximal
prefix code and a maximal uniform code are equivalent. Over finite alphabets the bound is not
needed (`IsOutfixFree.tfae_maximal`). -/
theorem IsOutfixFree.tfae_maximal_of_bddAbove (ho : IsOutfixFree L)
    (hbdd : BddAbove (List.length '' L)) :
    List.TFAE [IsMaximalCode L, IsMaximalPrefixCode L, IsMaximalUniformCode L] := by
  tfae_have 1 → 2 := fun h => h.isMaximalPrefixCode_of_isPrefixFree ho.isBiprefix.1
  tfae_have 2 → 3 := fun h => ho.isMaximalUniformCode_of_isMaximalPrefixCode_of_bddAbove h hbdd
  tfae_have 3 → 1 := IsMaximalUniformCode.isMaximalCode
  tfae_finish

/-! ### Outfix codes over a finite alphabet -/

/-- Deleting a nonempty factor from a word of an outfix code never yields another of its words. -/
private theorem IsOutfixFree.append_append_notMem (ho : IsOutfixFree L) {u m w : List α}
    (hm : m ≠ []) (huw : u ++ w ∈ L) : u ++ m ++ w ∉ L := fun h => by
  have := congrArg List.length (ho _ huw _ h ⟨u, m, w, rfl, rfl⟩)
  simp only [List.length_append] at this
  exact hm (List.eq_nil_of_length_eq_zero (by omega))

/-- In a maximal prefix code, a nonempty word none of whose prefixes is a codeword is a prefix of
a codeword. -/
private theorem IsMaximalPrefixCode.exists_append_mem (hmp : IsMaximalPrefixCode L) {v : List α}
    (hv0 : v ≠ []) (hv : ∀ q, q <+: v → q ∉ L) : ∃ s, v ++ s ∈ L := by
  by_contra hs
  push Not at hs
  refine hmp.2.2 v (hv v (List.prefix_refl v)) hv0 ?_
  rintro x (rfl | hx) y (rfl | hy) hxy
  · rfl
  · obtain ⟨s, rfl⟩ := hxy
    exact absurd hy (hs s)
  · exact absurd hx (hv x hxy)
  · exact hmp.1 x hx y hy hxy

/-- If an outfix code contains every word `P ++ g :: x` with `|x| = k`, it contains no word
`P ++ d :: s` with `|s| < k`. -/
private theorem IsOutfixFree.append_cons_notMem_of_length_lt (ho : IsOutfixFree L) {k : ℕ}
    {P s : List α} {g : α} (hP : ∀ x : List α, x.length = k → P ++ g :: x ∈ L) (d : α)
    (hs : s.length < k) : P ++ d :: s ∉ L := by
  have h := hP (List.replicate (k - 1 - s.length) d ++ d :: s) (by simp; omega)
  exact fun hmem => ho.append_append_notMem (m := g :: List.replicate (k - 1 - s.length) d)
    (List.cons_ne_nil _ _) hmem (by simpa using h)

/-- Proof-internal invariant for an outfix code `L`: `v` is a nonempty word none of whose
prefixes is a codeword, every codeword `v ++ s` has `k < |s|`, and the letter of `s` at distance
`k + 1` from its end is not in `E`. -/
private def Excluded (L : Set (List α)) (k : ℕ) (v : List α) (E : Set α) : Prop :=
  v ≠ [] ∧ (∀ q, q <+: v → q ∉ L) ∧ (∀ s, v ++ s ∈ L → k < s.length) ∧
    ∀ s₁ e s₂, v ++ (s₁ ++ e :: s₂) ∈ L → s₂.length = k → e ∉ E

/-- One step of the exclusion argument: from `Excluded L k v E` with `E` nonempty, a codeword
`v ++ s₁ ++ g :: s₂` with `|s₂| = k` has `g ∉ E`, and `v ++ s₁ ++ [c]` (for `c ∈ E`) satisfies
the invariant with `E ∪ {g}`. -/
private theorem IsOutfixFree.excluded_step (ho : IsOutfixFree L) (hmp : IsMaximalPrefixCode L)
    {k : ℕ} (hH : ∀ P w w', P ++ w ∈ L → w.length = k → w'.length = k → P ++ w' ∈ L)
    {v : List α} {E : Set α} {c : α} (hc : c ∈ E) (h : Excluded L k v E) :
    ∃ v' g, g ∉ E ∧ Excluded L k v' (insert g E) := by
  obtain ⟨hv0, hfree, hlen, hexcl⟩ := h
  obtain ⟨s, hs⟩ := hmp.exists_append_mem hv0 hfree
  obtain ⟨g, s₂, hd⟩ := List.exists_cons_of_length_eq_add_one
    (show (s.drop (s.length - (k + 1))).length = k + 1 by have := hlen s hs; simp; omega)
  have hs₂ : s₂.length = k := by
    have h1 := congrArg List.length hd
    have := hlen s hs
    simp only [List.length_drop, List.length_cons] at h1
    omega
  set s₁ := s.take (s.length - (k + 1))
  have hs' : v ++ (s₁ ++ g :: s₂) ∈ L := by rwa [← hd, List.take_append_drop]
  have hP : ∀ x : List α, x.length = k → (v ++ s₁) ++ g :: x ∈ L := fun x hx => by
    simpa using hH (v ++ s₁ ++ [g]) s₂ x (by simpa using hs') hs₂ hx
  have hlong : ∀ t, (v ++ s₁) ++ c :: t ∈ L → k < t.length := by
    intro t ht
    rcases lt_trichotomy t.length k with hlt | heq | hgt
    · exact absurd ht (ho.append_cons_notMem_of_length_lt hP c hlt)
    · exact absurd hc (hexcl s₁ c t (by simpa using ht) heq)
    · exact hgt
  refine ⟨v ++ s₁ ++ [c], g, hexcl s₁ g s₂ hs' hs₂, by simp, ?_, ?_, ?_⟩
  · intro q hq hqL
    rcases List.prefix_concat_iff.mp hq with rfl | hq'
    · exact absurd (hlong [] (by simpa using hqL)) (Nat.not_lt_zero k)
    · have := congrArg List.length
        (hmp.1 q hqL _ hs' (hq'.trans (by simp)))
      have := hq'.length_le
      simp only [List.length_append, List.length_cons] at *
      omega
  · exact fun t ht => hlong t (by simpa using ht)
  · intro t₁ e t₂ ht ht₂ he
    rcases Set.mem_insert_iff.mp he with rfl | heE
    · exact ho.append_append_notMem (m := c :: t₁) (List.cons_ne_nil _ _) (hP t₂ ht₂)
        (by simpa using ht)
    · exact hexcl (s₁ ++ c :: t₁) e t₂ (by simpa using ht) ht₂ heE

/-- Over a finite alphabet, the exclusion invariant with a nonempty letter set is contradictory:
each step adds a new letter, which cannot go on forever. -/
private theorem IsOutfixFree.not_excluded [Finite α] (ho : IsOutfixFree L)
    (hmp : IsMaximalPrefixCode L) {k : ℕ}
    (hH : ∀ P w w', P ++ w ∈ L → w.length = k → w'.length = k → P ++ w' ∈ L) :
    ∀ n (v : List α) (E : Set α), Eᶜ.ncard ≤ n → E.Nonempty → ¬Excluded L k v E := by
  intro n
  induction n with
  | zero =>
    rintro v E hn ⟨c, hc⟩ h
    obtain ⟨_, g, hg, _⟩ := ho.excluded_step hmp hH hc h
    have := (Set.ncard_pos (Set.toFinite Eᶜ)).mpr ⟨g, hg⟩
    omega
  | succ n ih =>
    rintro v E hn ⟨c, hc⟩ h
    obtain ⟨v', g, hg, h'⟩ := ho.excluded_step hmp hH hc h
    refine ih v' (insert g E) ?_ ⟨g, Set.mem_insert _ _⟩ h'
    have := Set.ncard_lt_ncard (t := Eᶜ) ⟨Set.compl_subset_compl.mpr (Set.subset_insert g E),
      fun h => h hg (Set.mem_insert g E)⟩
    omega

/-- Over a finite alphabet, if an outfix code that is a maximal prefix code contains a word
`P ++ w` with `|w| = k`, it contains every word `P ++ w'` with `|w'| = k`. -/
private theorem IsOutfixFree.append_mem_of_length_eq [Finite α] (ho : IsOutfixFree L)
    (hmp : IsMaximalPrefixCode L) :
    ∀ k P w w', P ++ w ∈ L → w.length = k → w'.length = k → P ++ w' ∈ L := by
  intro k
  induction k with
  | zero =>
    intro P w w' hw h h'
    rwa [List.eq_nil_of_length_eq_zero h', ← List.eq_nil_of_length_eq_zero h]
  | succ k hH =>
    intro P w w' hw hwl hw'l
    obtain ⟨c, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hwl
    obtain ⟨d, v', rfl⟩ := List.exists_cons_of_length_eq_add_one hw'l
    have hP : ∀ x : List α, x.length = k → P ++ c :: x ∈ L := fun x hx => by
      simpa using hH (P ++ [c]) v x (by simpa using hw) (by simpa using hwl) hx
    suffices ∃ s, s.length = k ∧ P ++ d :: s ∈ L by
      obtain ⟨s, hs, hsL⟩ := this
      simpa using hH (P ++ [d]) s v' (by simpa using hsL) hs (by simpa using hw'l)
    by_contra hne
    push Not at hne
    have hlong : ∀ s, P ++ d :: s ∈ L → k < s.length := by
      intro s hs
      rcases lt_trichotomy s.length k with hlt | heq | hgt
      · exact absurd hs (ho.append_cons_notMem_of_length_lt hP d hlt)
      · exact absurd hs (hne s heq)
      · exact hgt
    refine ho.not_excluded hmp hH _ (P ++ [d]) {c} le_rfl ⟨c, rfl⟩
      ⟨by simp, ?_, fun s hs => hlong s (by simpa using hs), ?_⟩
    · intro q hq hqL
      rcases List.prefix_concat_iff.mp hq with rfl | hq'
      · exact absurd (hlong [] (by simpa using hqL)) (Nat.not_lt_zero k)
      · have hc := hP (List.replicate k c) (by simp)
        have := congrArg List.length (hmp.1 q hqL _ hc (hq'.trans (List.prefix_append _ _)))
        have := hq'.length_le
        simp only [List.length_append, List.length_cons, List.length_replicate] at *
        omega
    · intro s₁ e s₂ hs hs₂ he
      rw [Set.mem_singleton_iff] at he
      subst he
      exact ho.append_append_notMem (m := d :: s₁) (List.cons_ne_nil _ _) (hP s₂ hs₂)
        (by simpa using hs)

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(m)]** Over a finite alphabet, an outfix code
which is a maximal prefix code is a maximal uniform code, hence of the form `Xⁿ`
(`isMaximalUniformCode_iff`). -/
theorem IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode [Finite α]
    (ho : IsOutfixFree L) (hmp : IsMaximalPrefixCode L) : IsMaximalUniformCode L := by
  have hle : ∀ x ∈ L, ∀ y ∈ L, x.length ≤ y.length := by
    intro x hx y hy
    by_contra hlt
    have hmem := ho.append_mem_of_length_eq hmp y.length [] y (x.take y.length)
      (by simpa using hy) rfl (by simp; omega)
    have := congrArg List.length (hmp.1 _ (by simpa using hmem) x hx (List.take_prefix _ _))
    simp at this
    omega
  exact hmp.isMaximalUniformCode_of_length_eq fun x hx y hy =>
    le_antisymm (hle x hx y hy) (hle y hy x hx)

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(m)]** Over a finite alphabet, an outfix code
which is a maximal suffix code is a maximal uniform code, hence of the form `Xⁿ`
(`isMaximalUniformCode_iff`). -/
theorem IsOutfixFree.isMaximalUniformCode_of_isMaximalSuffixCode [Finite α]
    (ho : IsOutfixFree L) (hms : IsMaximalSuffixCode L) : IsMaximalUniformCode L := by
  refine (isMaximalUniformCode_reverse_iff L).mp ?_
  exact ((isOutfixFree_reverse_iff L).mpr ho).isMaximalUniformCode_of_isMaximalPrefixCode
    ((isMaximalSuffixCode_iff_isMaximalPrefixCode_reverse L).mp hms)

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(n)]** Over a finite alphabet, for an outfix code,
being a maximal code, a maximal prefix code and a maximal uniform code are equivalent. -/
theorem IsOutfixFree.tfae_maximal [Finite α] (ho : IsOutfixFree L) :
    List.TFAE [IsMaximalCode L, IsMaximalPrefixCode L, IsMaximalUniformCode L] := by
  tfae_have 1 → 2 := fun h => h.isMaximalPrefixCode_of_isPrefixFree ho.isBiprefix.1
  tfae_have 2 → 3 := ho.isMaximalUniformCode_of_isMaximalPrefixCode
  tfae_have 3 → 1 := IsMaximalUniformCode.isMaximalCode
  tfae_finish

/-! ### The finiteness hypothesis cannot be dropped

Over the infinite alphabet `ℕ`, the words `v ++ [|v|]` with `v[i] ≠ i` for all positions `i` of
`v` (the first position `i` carrying the letter `i` is the last one) form an outfix code which is
a maximal prefix code but not a uniform code: it contains `[0]` and `[1, 1]`. -/

/-- The words over `ℕ` whose first position `i` carrying the letter `i` is their last one. -/
private abbrev diagonalCode : Set (List ℕ) :=
  {w | ∃ v : List ℕ, w = v ++ [v.length] ∧ ∀ i : ℕ, v[i]? ≠ some i}

private theorem diagonalCode_isPrefixFree : IsPrefixFree diagonalCode := by
  rintro _ ⟨v, rfl, -⟩ _ ⟨v', rfl, hv'⟩ hp
  rcases le_or_gt v'.length v.length with hle | hlt
  · exact hp.eq_of_length_le (by simp; omega)
  · obtain ⟨t, ht⟩ := hp
    have := congrArg (·[v.length]?) ht
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
      List.length_cons, lt_add_iff_pos_right, Order.lt_add_one_iff, zero_le, getElem?_pos,
      Std.le_refl, List.getElem_append_right, tsub_self, List.getElem_cons_zero,
      List.getElem?_append_left hlt] at this
    exact absurd this.symm (hv' v.length)

private theorem diagonalCode_isOutfixFree : IsOutfixFree diagonalCode := by
  rintro _ ⟨v, rfl, hv⟩ _ ⟨v', rfl, hv'⟩ ⟨u, m, w, hx, hy⟩
  rcases List.eq_nil_or_concat' w with rfl | ⟨w', a, rfl⟩
  · exact diagonalCode_isPrefixFree _ ⟨v, rfl, hv⟩ _ ⟨v', rfl, hv'⟩ ⟨m, by simp [hx, hy]⟩
  · have h1 := congrArg List.getLast? hx
    have h2 := congrArg List.getLast? hy
    have l1 := congrArg List.length hx
    have l2 := congrArg List.length hy
    simp only [← List.append_assoc, List.getLast?_concat, Option.some.injEq] at h1 h2
    simp only [List.length_append, List.length_singleton] at l1 l2
    obtain rfl : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hx, hy, List.append_nil]

private theorem diagonalCode_isMaximalPrefixCode : IsMaximalPrefixCode diagonalCode := by
  refine ⟨diagonalCode_isPrefixFree, fun ⟨v, h, _⟩ => by simp at h, fun w hw hw0 hpf => ?_⟩
  by_cases h : ∃ i : ℕ, w[i]? = some i
  · classical
    have hi := Nat.find_spec h
    have hlt : Nat.find h < w.length := by
      by_contra hge
      simp [List.getElem?_eq_none (by omega : w.length ≤ Nat.find h)] at hi
    have hmem : w.take (Nat.find h + 1) ∈ diagonalCode := by
      refine ⟨w.take (Nat.find h), by simp [List.take_add_one, hi, Nat.min_eq_left hlt.le], ?_⟩
      intro j
      rw [List.getElem?_take]
      split_ifs with hj
      exacts [Nat.find_min h hj, by simp]
    exact hw (hpf _ (Or.inr hmem) w (Or.inl rfl) (List.take_prefix _ _) ▸ hmem)
  · push Not at h
    have := congrArg List.length
      (hpf w (Or.inl rfl) _ (Or.inr ⟨w, rfl, h⟩) (List.prefix_append _ _))
    simp at this

/-- `[Finite α]` cannot be dropped from
`IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode`. -/
private example : IsOutfixFree diagonalCode ∧ IsMaximalPrefixCode diagonalCode ∧
    ¬IsMaximalUniformCode diagonalCode := by
  refine ⟨diagonalCode_isOutfixFree, diagonalCode_isMaximalPrefixCode, ?_⟩
  rintro ⟨⟨n, -, hn⟩, -⟩
  have h1 := hn [0] ⟨[], rfl, by simp⟩
  have h2 := hn [1, 1] ⟨[1], rfl, fun i => by rcases i with _ | _ | i <;> simp⟩
  simp at h1 h2
  omega

end Cslib.Language
