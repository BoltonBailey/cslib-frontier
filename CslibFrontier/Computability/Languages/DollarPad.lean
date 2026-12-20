/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextPumping
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Computability.Languages.RegularityConditions
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Yu's Example 4.3 fails: `L$` need not pump in context

Yu's Example 4.3 [Yu1997, §4.1, p. 85] defines, for a language `L ⊆ Σ*` and a fresh letter `$`,
```
L$ = {$⁺a₁$⁺a₂$⁺ ⋯ $⁺aₘ$⁺ | a₁a₂ ⋯ aₘ ∈ L, aᵢ ∈ Σ, m ≥ 0}
   ∪ {$⁺x₁$⁺x₂ ⋯ $⁺xₙ$⁺ | xᵢ ∈ Σ*, n ≥ 0, |xᵢ| ≠ 1 for some i},
```
and claims that for every nonregular `L` the language `L$` is nonregular and satisfies the
pumping-in-context condition of Lemma 4.2 with constant `3`.

The nonregularity is correct (`Cslib.ForMathlib.Language.IsRegular.of_dollarPad`), but the pumping
claim is not. Lemma 4.2 asks that `u x yᵗ z v ∈ L$ ↔ u w v ∈ L$` for all `t`, and Yu only argues
the direction from `u w v ∈ L$`. For the nonregular unary language `L₀` of words of nonprime length
(`Cslib.ForMathlib.Language.nonPrimeLength`), `L₀$` violates Lemma 4.2 for every constant
(`Cslib.ForMathlib.Language.not_pumping_in_context_dollarPad_nonPrimeLength`): in the word
`$a$a ⋯ $a$` with a prime number `p` of letters, which is not in `L₀$`, every nonempty factor `y`
either creates two equal adjacent symbols when pumped (a factor of length `0` or `≥ 2` between
dollars, so the word lies in `L₀$`), or has even length with `c ≥ 1` letters, and then pumping it
`p + 1` times gives `p (1 + c)` letters, a composite number.

## Main definitions

* `Cslib.ForMathlib.Language.dollarBlocks ns xs k`: the word `$^{n₁+1} x₁ ⋯ $^{nₘ+1} xₘ $^{k+1}`.
* `Cslib.ForMathlib.Language.dollarSep xs`: the word `$x₁$x₂ ⋯ $xₙ$` with single dollars.
* `Cslib.ForMathlib.Language.dollarPad L`: Yu's `L$`, over `Option α` with `none` as `$`.
* `Cslib.ForMathlib.Language.nonPrimeLength`: the unary words whose length is not prime.

## Main results

* `Cslib.ForMathlib.Language.mem_dollarPad_dollarSep_iff`: membership of `$x₁$ ⋯ $xₙ$` in `L$`.
* `Cslib.ForMathlib.Language.IsRegular.of_dollarPad` [Yu1997, §4.1, Example 4.3]: if `L$` is
  regular, so is `L`.
* `Cslib.ForMathlib.Language.not_isRegular_nonPrimeLength`: `L₀` is not regular.
* `Cslib.ForMathlib.Language.not_pumping_in_context_dollarPad_nonPrimeLength`: `L₀$` violates the
  condition of [Yu1997, §4.1, Lemma 4.2] for every constant, contradicting Example 4.3.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.1][Yu1997]
-/

@[expose] public section

namespace Cslib.ForMathlib.Language

variable {α : Type*}

/-- The word `$^{n₁+1} x₁ $^{n₂+1} x₂ ⋯ $^{nₘ+1} xₘ $^{k+1}`, with `none` as `$`: a word of Yu's
form `$⁺x₁$⁺ ⋯ $⁺xₘ$⁺`. -/
def dollarBlocks (ns : List ℕ) (xs : List (List α)) (k : ℕ) : List (Option α) :=
  (List.zipWith (fun n x => List.replicate (n + 1) none ++ x.map some) ns xs).flatten ++
    List.replicate (k + 1) none

/-- Yu's `L$` [Yu1997, §4.1, Example 4.3], over `Option α` with `none` as `$`: the words
`$⁺a₁$⁺ ⋯ $⁺aₘ$⁺` with `a₁ ⋯ aₘ ∈ L`, and the words `$⁺x₁$⁺ ⋯ $⁺xₙ$⁺` with some `|xᵢ| ≠ 1`. -/
def dollarPad (L : Language α) : Language (Option α) :=
  {w | (∃ ns : List ℕ, ∃ as ∈ L, ∃ k : ℕ, ns.length = as.length ∧
      w = dollarBlocks ns (as.map fun a => [a]) k) ∨
    ∃ ns : List ℕ, ∃ xs : List (List α), ∃ k : ℕ, ns.length = xs.length ∧
      (∃ x ∈ xs, x.length ≠ 1) ∧ w = dollarBlocks ns xs k}

/-- The word `$x₁$x₂ ⋯ $xₙ$` with single dollars. -/
def dollarSep (xs : List (List α)) : List (Option α) :=
  none :: (xs.map fun x => x.map some ++ [none]).flatten

/-- The unary words whose length is not prime. -/
def nonPrimeLength : Language Unit :=
  {s | ¬ s.length.Prime}

end Cslib.ForMathlib.Language

end

public section

namespace Cslib.ForMathlib.Language

variable {α : Type*}

theorem dollarSep_cons (x : List α) (xs : List (List α)) :
    dollarSep (x :: xs) = none :: (x.map some ++ dollarSep xs) := by
  simp [dollarSep]

theorem dollarSep_eq_dollarBlocks (xs : List (List α)) :
    dollarSep xs = dollarBlocks (List.replicate xs.length 0) xs 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [dollarSep_cons, ih]
    simp [dollarBlocks, List.replicate_succ]

private theorem dollarBlocks_cons (n : ℕ) (ns : List ℕ) (x : List α) (xs : List (List α))
    (k : ℕ) : dollarBlocks (n :: ns) (x :: xs) k =
      List.replicate (n + 1) none ++ (x.map some ++ dollarBlocks ns xs k) := by
  simp [dollarBlocks]

private theorem dollarBlocks_eq_cons {ns : List ℕ} {xs : List (List α)} {k : ℕ}
    (h : ns.length = xs.length) : ∃ t, dollarBlocks ns xs k = none :: t := by
  cases xs with
  | nil =>
    obtain rfl : ns = [] := List.eq_nil_of_length_eq_zero h
    exact ⟨List.replicate k none, by simp [dollarBlocks, List.replicate_succ]⟩
  | cons x xs =>
    obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_length_eq_add_one h
    exact ⟨_, by rw [dollarBlocks_cons, List.replicate_succ]; rfl⟩

/-- A word `$⁺x₁$⁺ ⋯ $⁺xₘ$⁺` equal to `$a₁$a₂ ⋯ $aₙ$` has blocks `xᵢ = aᵢ`. -/
private theorem eq_of_dollarBlocks_eq_dollarSep {ns : List ℕ} {xs : List (List α)} {k : ℕ}
    {s : List α} (hn : ns.length = xs.length)
    (h : dollarBlocks ns xs k = dollarSep (s.map fun a => [a])) :
    xs = s.map fun a => [a] := by
  induction xs generalizing ns s with
  | nil =>
    obtain rfl : ns = [] := List.eq_nil_of_length_eq_zero hn
    cases s with
    | nil => rfl
    | cons a s =>
      have : some a ∈ dollarBlocks [] ([] : List (List α)) k := by
        rw [h, List.map_cons, dollarSep_cons]; simp
      simp [dollarBlocks, List.mem_replicate] at this
  | cons x xs ih =>
    obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    obtain ⟨t, ht⟩ := dollarBlocks_eq_cons (k := k) (Nat.succ.inj hn)
    rw [dollarBlocks_cons, ht] at h
    cases s with
    | nil =>
      have := congrArg List.length h
      simp [dollarSep] at this
      omega
    | cons a s =>
      rw [List.map_cons, dollarSep_cons] at h
      cases n with
      | succ n => simp [List.replicate_succ] at h
      | zero =>
        simp only [Nat.zero_add, List.replicate_one, List.cons.injEq,
          true_and, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
        rcases x with _ | ⟨b, _ | ⟨c, x⟩⟩
        · simp at h
        · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.cons.injEq, Option.some.injEq] at h
          obtain ⟨rfl, h⟩ := h
          rw [List.map_cons, ih (Nat.succ.inj hn) (by rw [ht]; exact h)]
        · obtain ⟨-, h⟩ := List.cons.inj h
          obtain ⟨t', ht'⟩ : ∃ t', dollarSep (s.map fun a => [a]) = none :: t' := ⟨_, rfl⟩
          rw [ht'] at h
          simp at h

private theorem exists_eq_dollarSep_aux :
    ∀ w : List (Option α), (w = [] ∨ w.getLast? = some none) →
      ∃ xs : List (List α), w = (xs.map fun x => x.map some ++ [none]).flatten
  | [], _ => ⟨[], rfl⟩
  | none :: t, h => by
    obtain ⟨xs, hxs⟩ := exists_eq_dollarSep_aux t (by
      rcases t with _ | ⟨d, t⟩
      · exact Or.inl rfl
      · rcases h with h | h
        · simp at h
        · exact Or.inr (by rwa [List.getLast?_cons_cons] at h))
    exact ⟨[] :: xs, by simp [hxs]⟩
  | some a :: t, h => by
    rcases t with _ | ⟨d, t⟩
    · rcases h with h | h <;> simp at h
    · have h' : (d :: t).getLast? = some none := by
        rcases h with h | h
        · simp at h
        · rwa [List.getLast?_cons_cons] at h
      obtain ⟨xs, hxs⟩ := exists_eq_dollarSep_aux (d :: t) (Or.inr h')
      rcases xs with _ | ⟨x, xs⟩
      · simp at hxs
      · exact ⟨(a :: x) :: xs, by simp [hxs]⟩

/-- Every word that starts and ends with `$` is `$x₁$x₂ ⋯ $xₙ$` for some blocks `xᵢ ∈ Σ*`. -/
theorem exists_eq_dollarSep {w : List (Option α)} (h₁ : w.head? = some none)
    (h₂ : w.getLast? = some none) : ∃ xs : List (List α), w = dollarSep xs := by
  rcases w with _ | ⟨c, t⟩
  · simp at h₁
  · obtain rfl : c = none := by simpa using h₁
    obtain ⟨xs, hxs⟩ := exists_eq_dollarSep_aux t (by
      rcases t with _ | ⟨d, t⟩
      · exact Or.inl rfl
      · exact Or.inr (by rwa [List.getLast?_cons_cons] at h₂))
    exact ⟨xs, by rw [dollarSep, hxs]⟩

private theorem exists_eq_map_singleton {xs : List (List α)} (h : ∀ x ∈ xs, x.length = 1) :
    ∃ s : List α, xs = s.map fun a => [a] := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨s, rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    match x, h x List.mem_cons_self with
    | [a], _ => exact ⟨a :: s, rfl⟩

/-- Membership of `$x₁$x₂ ⋯ $xₙ$` in `L$`: some block has length `≠ 1`, or the blocks are the
letters of a word of `L`. -/
theorem mem_dollarPad_dollarSep_iff {L : Language α} {xs : List (List α)} :
    dollarSep xs ∈ dollarPad L ↔
      (∃ x ∈ xs, x.length ≠ 1) ∨ ∃ s ∈ L, xs = s.map fun a => [a] := by
  constructor
  · intro hmem
    by_cases hx : ∃ x ∈ xs, x.length ≠ 1
    · exact Or.inl hx
    · push Not at hx
      obtain ⟨s, rfl⟩ := exists_eq_map_singleton hx
      rcases hmem with ⟨ns, as, has, k, hn, h⟩ | ⟨ns, ys, k, hn, ⟨y, hy, hy1⟩, h⟩
      · have := eq_of_dollarBlocks_eq_dollarSep (by simpa using hn) h.symm
        obtain rfl := List.map_injective_iff.mpr (fun a b h => by simpa using h) this
        exact Or.inr ⟨as, has, rfl⟩
      · rw [eq_of_dollarBlocks_eq_dollarSep hn h.symm] at hy
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
        exact absurd rfl hy1
  · rintro (hx | ⟨s, hs, rfl⟩)
    · exact Or.inr ⟨List.replicate xs.length 0, xs, 0, List.length_replicate .., hx,
        dollarSep_eq_dollarBlocks xs⟩
    · exact Or.inl ⟨List.replicate s.length 0, s, hs, 0, List.length_replicate ..,
        by rw [dollarSep_eq_dollarBlocks, List.length_map]⟩

private theorem dollarSep_singletons_mem_iff {L : Language α} {s : List α} :
    dollarSep (s.map fun a => [a]) ∈ dollarPad L ↔ s ∈ L := by
  rw [mem_dollarPad_dollarSep_iff]
  constructor
  · rintro (⟨x, hx, hx1⟩ | ⟨s', hs', h⟩)
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact absurd rfl hx1
    · rwa [List.map_injective_iff.mpr (fun a b h => by simpa using h) h]
  · exact fun hs => Or.inr ⟨s, hs, rfl⟩

private theorem dollarSep_singletons (s : List α) :
    dollarSep (s.map fun a => [a]) = none :: (s.map fun a => [some a, none]).flatten := by
  simp [dollarSep, Function.comp_def]

/-- If `L$` is regular then so is `L` [Yu1997, §4.1, Example 4.3]: `L` is the preimage of `L$`
under `a₁ ⋯ aₘ ↦ $a₁$ ⋯ $aₘ$`. -/
theorem IsRegular.of_dollarPad {L : Language α} (h : (dollarPad L).IsRegular) :
    L.IsRegular := by
  obtain ⟨σ, _, M, hM⟩ := h
  refine ⟨σ, inferInstance,
    ⟨fun q a => M.step (M.step q (some a)) none, M.step M.start none, M.accept⟩, ?_⟩
  ext s
  have key : ∀ q, (⟨fun q a => M.step (M.step q (some a)) none, M.step M.start none,
      M.accept⟩ : DFA α σ).evalFrom q s = M.evalFrom q (s.map fun a => [some a, none]).flatten := by
    induction s with
    | nil => simp
    | cons a s ih => intro q; simp [DFA.evalFrom_cons, ih]
  change (DFA.evalFrom _ _ s) ∈ M.accept ↔ s ∈ L
  rw [key, ← dollarSep_singletons_mem_iff, dollarSep_singletons, ← hM]
  rfl

private theorem isChain_dollarSep_singletons (s : List α) :
    List.IsChain (· ≠ ·) (dollarSep (s.map fun a => [a])) := by
  induction s with
  | nil => simp [dollarSep]
  | cons a s ih =>
    rw [List.map_cons, dollarSep_cons]
    obtain ⟨t, ht⟩ : ∃ t, dollarSep (s.map fun a => [a]) = none :: t := ⟨_, rfl⟩
    rw [ht] at ih ⊢
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    exact List.isChain_cons_cons.mpr ⟨by simp, List.isChain_cons_cons.mpr ⟨by simp, ih⟩⟩

private theorem count_dollarSep_singletons (s : List Unit) :
    (dollarSep (s.map fun a => [a])).count (some ()) = s.length := by
  induction s with
  | nil => simp [dollarSep]
  | cons a s ih =>
    rw [List.map_cons, dollarSep_cons]
    simp [ih]

/-- A unary word starting and ending with `$` lies in `L₀$` if its number of letters is not
prime. -/
private theorem mem_dollarPad_nonPrimeLength {w : List (Option Unit)}
    (h₁ : w.head? = some none) (h₂ : w.getLast? = some none) (hw : ¬ (w.count (some ())).Prime) :
    w ∈ dollarPad nonPrimeLength := by
  obtain ⟨xs, rfl⟩ := exists_eq_dollarSep h₁ h₂
  rw [mem_dollarPad_dollarSep_iff]
  by_cases hx : ∃ x ∈ xs, x.length ≠ 1
  · exact Or.inl hx
  · push Not at hx
    obtain ⟨s, rfl⟩ := exists_eq_map_singleton hx
    exact Or.inr ⟨s, by rwa [count_dollarSep_singletons] at hw, rfl⟩

/-- A word starting and ending with `$` with two equal adjacent symbols lies in `L$`. -/
private theorem mem_dollarPad_of_not_isChain {L : Language α} {w : List (Option α)}
    (h₁ : w.head? = some none) (h₂ : w.getLast? = some none) (hw : ¬ List.IsChain (· ≠ ·) w) :
    w ∈ dollarPad L := by
  obtain ⟨xs, rfl⟩ := exists_eq_dollarSep h₁ h₂
  rw [mem_dollarPad_dollarSep_iff]
  by_cases hx : ∃ x ∈ xs, x.length ≠ 1
  · exact Or.inl hx
  · push Not at hx
    obtain ⟨s, rfl⟩ := exists_eq_map_singleton hx
    exact absurd (isChain_dollarSep_singletons s) hw

/-- The unary words of nonprime length are not regular: pumping a prime length `p` by a factor
of length `c` repeated `p + 1` times gives the composite length `p (1 + c)`. -/
theorem not_isRegular_nonPrimeLength : ¬ nonPrimeLength.IsRegular := by
  intro h
  obtain ⟨q, -, hq⟩ := Cslib.Language.IsRegular.hasPumpingProperty h.compl
  obtain ⟨p, hpq, hp⟩ := Nat.exists_infinite_primes q
  obtain ⟨a, b, c, habc, -, hb, hsub⟩ := hq (List.replicate p ())
    (fun h' => h' (by simpa using hp)) (by simpa using hpq)
  have hlen := congrArg List.length habc
  have hb0 := List.length_pos_of_ne_nil hb
  simp only [List.length_replicate, List.length_append] at hlen
  have hmem := hsub (Cslib.Language.mem_pumpSet_iff.mpr ⟨p + 1, rfl⟩)
  apply hmem
  simp only [nonPrimeLength, Set.mem_ofPred_eq, List.length_append, List.length_flatten,
    List.map_replicate, List.sum_replicate, smul_eq_mul]
  have : a.length + (p + 1) * b.length + c.length = p * (1 + b.length) := by
    rw [Nat.add_mul, Nat.one_mul] at *; nlinarith
  rw [this]
  exact Nat.not_prime_mul hp.one_lt.ne' (by omega)

/-- **Example 4.3 fails** [Yu1997, §4.1, p. 85]: for the nonregular unary language `L₀` of words
of nonprime length, `L₀$` violates the pumping-in-context condition of Lemma 4.2 for every
constant `k`. -/
theorem not_pumping_in_context_dollarPad_nonPrimeLength :
    ¬ (dollarPad nonPrimeLength).HasContextPumpingProperty := by
  rintro ⟨k, hk⟩
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes (k + 2)
  set W : List (Option Unit) := (List.replicate (p - 1) [some (), none]).flatten with hW
  obtain ⟨x, y, z, hw, hy, ht⟩ := hk [none] [some (), none] W (by simp [hW]; omega)
  have hnot : [none] ++ W ++ [some (), none] ∉ dollarPad nonPrimeLength := by
    have : [none] ++ W ++ [some (), none] = dollarSep ((List.replicate p ()).map fun a => [a]) := by
      rw [dollarSep_singletons, hW, List.map_replicate]
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
      simp [List.replicate_succ']
    rw [this, dollarSep_singletons_mem_iff]
    exact fun h' => h' (by simpa using hp)
  have hends : ∀ t, (([none] ++ x ++ (List.replicate t y).flatten ++ z ++ [some (), none]).head?
      = some none) ∧
      ([none] ++ x ++ (List.replicate t y).flatten ++ z ++ [some (), none]).getLast? =
        some none := fun t => ⟨by simp, by rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl⟩
  obtain ⟨h0, hl⟩ : ∃ h l, y.head? = some h ∧ y.getLast? = some l := by
    obtain ⟨h, y', rfl⟩ := List.exists_cons_of_ne_nil hy
    exact ⟨_, _, rfl, List.getLast?_eq_some_getLast (List.cons_ne_nil h y')⟩
  rcases hl with ⟨l, hh, hl⟩
  by_cases hhl : h0 = l
  · subst hhl
    refine hnot ((ht 2).mp (mem_dollarPad_of_not_isChain (hends 2).1 (hends 2).2 ?_))
    intro hc
    have hyy : List.IsChain (· ≠ ·) (y ++ y) := hc.infix
      ⟨[none] ++ x, z ++ [some (), none], by simp [List.replicate_succ, List.append_assoc]⟩
    exact (List.isChain_append.mp hyy).2.2 h0 hl h0 hh rfl
  · have hc : 0 < y.count (some ()) := by
      rw [List.count_pos_iff]
      rcases h0 with _ | ⟨⟨⟩⟩
      · rcases l with _ | ⟨⟨⟩⟩
        · exact absurd rfl hhl
        · exact List.mem_of_getLast? hl
      · exact List.mem_of_mem_head? hh
    have hcount := congrArg (List.count (some ())) hw
    simp only [hW, List.count_append, List.count_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at hcount
    refine hnot ((ht (p + 1)).mp (mem_dollarPad_nonPrimeLength (hends _).1 (hends _).2 ?_))
    simp only [List.count_append, List.count_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    have h1 : List.count (some ()) [some (), (none : Option Unit)] = 1 := by decide
    have h2 : List.count (some ()) [(none : Option Unit)] = 0 := by decide
    rw [h1, Nat.mul_one] at hcount
    have e : p = x.count (some ()) + y.count (some ()) + z.count (some ()) + 1 := by
      have := hp.one_lt; omega
    have : List.count (some ()) [none] + List.count (some ()) x +
        (p + 1) * List.count (some ()) y + List.count (some ()) z +
        List.count (some ()) [some (), none] = p * (1 + y.count (some ())) := by
      rw [h1, h2, e]; ring
    rw [this]
    exact Nat.not_prime_mul hp.one_lt.ne' (by omega)

end Cslib.ForMathlib.Language
