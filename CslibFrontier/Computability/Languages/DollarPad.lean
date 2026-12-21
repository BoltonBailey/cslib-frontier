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
  | cons x xs ih => simp [dollarSep_cons, ih, dollarBlocks, List.replicate_succ]

/-- A word `$⁺x₁$⁺ ⋯ $⁺xₘ$⁺` equal to `$a₁$a₂ ⋯ $aₙ$` has blocks `xᵢ = aᵢ`. -/
private theorem eq_of_dollarBlocks_eq_dollarSep {ns : List ℕ} {xs : List (List α)} {k : ℕ}
    {s : List α} (hn : ns.length = xs.length)
    (h : dollarBlocks ns xs k = dollarSep (s.map fun a => [a])) :
    xs = s.map fun a => [a] := by
  induction xs generalizing ns s with
  | nil =>
    cases ns <;> cases s <;> cases k <;>
      simp [dollarBlocks, dollarSep, List.replicate_succ] at hn h ⊢
  | cons x xs ih =>
    rcases ns with _ | ⟨_ | n, ns⟩
    · simp at hn
    · rcases s with _ | ⟨a, s⟩
      · simp [dollarBlocks, dollarSep, List.replicate_succ] at h
      rcases x with _ | ⟨b, _ | ⟨c, x⟩⟩
      · cases ns <;> cases xs <;> cases k <;>
          simp [dollarBlocks, dollarSep, List.replicate_succ] at h
      · obtain ⟨hb, h'⟩ := List.cons.inj (List.cons.inj h).2
        rw [List.map_cons, Option.some.inj hb, ih (Nat.succ.inj hn) h']
      · simp [dollarBlocks, dollarSep, List.replicate_succ] at h
    · cases s <;> simp [dollarBlocks, dollarSep, List.replicate_succ] at h

/-- Every word that starts and ends with `$` is `$x₁$x₂ ⋯ $xₙ$` for some blocks `xᵢ ∈ Σ*`. -/
theorem exists_eq_dollarSep {w : List (Option α)} (h₁ : w.head? = some none)
    (h₂ : w.getLast? = some none) : ∃ xs : List (List α), w = dollarSep xs := by
  let rec aux : ∀ t : List (Option α), t.getLast? = some none →
      ∃ (x : List α) (xs : List (List α)), t = x.map some ++ dollarSep xs
    | [], ht => by simp at ht
    | [_], ht => ⟨[], [], by simpa [dollarSep] using ht⟩
    | c :: d :: t, ht =>
      let ⟨x, xs, hxs⟩ := aux (d :: t) (by simpa [List.getLast?_cons_cons] using ht)
      match c with
      | none => ⟨[], x :: xs, by simp [dollarSep_cons, hxs]⟩
      | some a => ⟨a :: x, xs, by simp [hxs]⟩
  obtain ⟨_ | ⟨a, x⟩, xs, rfl⟩ := aux w h₂
  · exact ⟨xs, rfl⟩
  · simp at h₁

/-- Membership of `$x₁$x₂ ⋯ $xₙ$` in `L$`: some block has length `≠ 1`, or the blocks are the
letters of a word of `L`. -/
theorem mem_dollarPad_dollarSep_iff {L : Language α} {xs : List (List α)} :
    dollarSep xs ∈ dollarPad L ↔
      (∃ x ∈ xs, x.length ≠ 1) ∨ ∃ s ∈ L, xs = s.map fun a => [a] := by
  refine ⟨fun hmem => or_iff_not_imp_left.mpr fun hx => ?_, ?_⟩
  · have hxs : xs = xs.flatten.map ([·]) := by
      rw [List.map_flatten, List.map_congr_left (g := ([·])) fun x h => by
        rcases x with _ | ⟨a, _ | _⟩ <;> first | rfl | exact absurd ⟨_, h, by simp⟩ hx,
        ← List.flatMap_def, List.flatMap_singleton']
    rcases hmem with ⟨ns, as, has, k, hn, h⟩ | ⟨ns, ys, k, hn, ⟨y, hy, hy1⟩, h⟩
    · have heq := eq_of_dollarBlocks_eq_dollarSep (by simpa using hn) (hxs ▸ h.symm)
      exact ⟨_, List.map_injective_iff.mpr (fun _ _ h => (List.cons.inj h).1) heq ▸ has, hxs⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp (eq_of_dollarBlocks_eq_dollarSep hn (hxs ▸ h.symm) ▸ hy)
      exact absurd rfl hy1
  · rintro (hx | ⟨s, hs, rfl⟩)
    · exact Or.inr ⟨List.replicate xs.length 0, xs, 0, List.length_replicate .., hx,
        dollarSep_eq_dollarBlocks xs⟩
    · exact Or.inl ⟨List.replicate s.length 0, s, hs, 0, List.length_replicate ..,
        by rw [dollarSep_eq_dollarBlocks, List.length_map]⟩

private theorem dollarSep_singletons_mem_iff {L : Language α} {s : List α} :
    dollarSep (s.map fun a => [a]) ∈ dollarPad L ↔ s ∈ L := by
  rw [mem_dollarPad_dollarSep_iff]
  refine ⟨?_, fun hs => Or.inr ⟨s, hs, rfl⟩⟩
  rintro (⟨_, hx, hx1⟩ | ⟨s', hs', heq⟩)
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact absurd rfl hx1
  · rwa [List.map_injective_iff.mpr (fun _ _ h => (List.cons.inj h).1) heq]

private theorem dollarSep_singletons (s : List α) :
    dollarSep (s.map fun a => [a]) = none :: (s.map fun a => [some a, none]).flatten := by
  simp [dollarSep, Function.comp_def]

/-- If `L$` is regular then so is `L` [Yu1997, §4.1, Example 4.3]: `L` is the preimage of `L$`
under `a₁ ⋯ aₘ ↦ $a₁$ ⋯ $aₘ$`. -/
theorem IsRegular.of_dollarPad {L : Language α} (h : (dollarPad L).IsRegular) :
    L.IsRegular := by
  obtain ⟨σ, _, M, hM⟩ := h
  let M' : DFA α σ := ⟨fun q a => M.step (M.step q (some a)) none, M.step M.start none, M.accept⟩
  refine ⟨σ, inferInstance, M', ?_⟩
  ext s
  have key : ∀ q, M'.evalFrom q s = M.evalFrom q (s.map fun a => [some a, none]).flatten := by
    induction s with
    | nil => simp
    | cons a s ih => exact fun q => by simp [M', DFA.evalFrom_cons, ih]
  rw [← dollarSep_singletons_mem_iff (L := L), dollarSep_singletons, ← hM]
  exact iff_of_eq (congrArg (· ∈ M.accept) (key _))

/-- The unary words of nonprime length are not regular: pumping a prime length `p` by a factor
of length `c` repeated `p + 1` times gives the composite length `p (1 + c)`. -/
theorem not_isRegular_nonPrimeLength : ¬ nonPrimeLength.IsRegular := by
  intro h
  obtain ⟨q, -, hq⟩ := Cslib.Language.IsRegular.hasPumpingProperty h.compl
  obtain ⟨p, hpq, hp⟩ := Nat.exists_infinite_primes q
  obtain ⟨a, b, c, habc, -, hb, hsub⟩ := hq (List.replicate p ())
    (fun h' => h' (by simpa using hp)) (by simpa using hpq)
  have hlen : a.length + b.length + c.length = p := by
    simpa [Nat.add_assoc] using congrArg List.length habc.symm
  have hb0 := List.length_pos_of_ne_nil hb
  refine hsub (Cslib.Language.mem_pumpSet_iff.mpr ⟨p + 1, rfl⟩) (show ¬ Nat.Prime _ from ?_)
  rw [show (a ++ (List.replicate (p + 1) b).flatten ++ c).length = p * (1 + b.length) by
    simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul, Nat.add_one_mul, Nat.mul_add, Nat.mul_one]
    omega]
  exact Nat.not_prime_mul hp.one_lt.ne' (by omega)

/-- **Example 4.3 fails** [Yu1997, §4.1, p. 85]: for the nonregular unary language `L₀` of words
of nonprime length, `L₀$` violates the pumping-in-context condition of Lemma 4.2 for every
constant `k`. -/
theorem not_pumping_in_context_dollarPad_nonPrimeLength :
    ¬ (dollarPad nonPrimeLength).HasContextPumpingProperty := by
  rintro ⟨k, hk⟩
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes (k + 2)
  set W : List (Option Unit) := (List.replicate (p - 1) [some (), none]).flatten with hW
  obtain ⟨x, y, z, hw, hy, ht⟩ := hk [none] [some (), none] W
    (by simpa [hW] using (show k ≤ (p - 1) * 2 by omega))
  have hnot : [none] ++ W ++ [some (), none] ∉ dollarPad nonPrimeLength := by
    rw [show [none] ++ W ++ [some (), none] = dollarSep ((List.replicate p ()).map ([·])) by
      rw [dollarSep_singletons, hW, List.map_replicate, ← Nat.sub_add_cancel hp.one_lt.le]
      simp [List.replicate_succ'], dollarSep_singletons_mem_iff]
    exact fun h' => h' (by simpa using hp)
  let w t := [none] ++ x ++ (List.replicate t y).flatten ++ z ++ [some (), none]
  have hpump : ∀ t, ∃ s : List Unit, s.length.Prime ∧ w t = dollarSep (s.map ([·])) := fun t => by
    obtain ⟨xs, hxs⟩ := exists_eq_dollarSep (w := w t) (by simp [w])
      (List.getLast?_append_of_ne_nil _ (by simp))
    have hmem := mem_dollarPad_dollarSep_iff.not.mp
      (hxs ▸ (mt (ht t).mp hnot : w t ∉ dollarPad nonPrimeLength))
    have hxs' : xs = xs.flatten.map ([·]) := by
      rw [List.map_flatten, List.map_congr_left (g := ([·])) fun u hu => by
        rcases u with _ | ⟨a, _ | _⟩ <;> first | rfl | exact absurd (Or.inl ⟨_, hu, by simp⟩) hmem,
        ← List.flatMap_def, List.flatMap_singleton']
    exact ⟨xs.flatten, not_not.mp fun hnp => hmem (Or.inr ⟨_, hnp, hxs'⟩), hxs' ▸ hxs⟩
  obtain ⟨h0, y', rfl⟩ := List.exists_cons_of_ne_nil hy
  set l := (h0 :: y').getLast (List.cons_ne_nil _ _)
  by_cases hhl : h0 = l
  · obtain ⟨s, -, hs⟩ := hpump 2
    have hchain : ∀ s : List Unit, List.IsChain (· ≠ ·) (dollarSep (s.map ([·]))) := fun s => by
      induction s with
      | nil => simp [dollarSep]
      | cons _ s ih => cases s <;> simp_all [dollarSep]
    have hyy : List.IsChain (· ≠ ·) ((h0 :: y') ++ (h0 :: y')) := (hs ▸ hchain s).infix
      ⟨[none] ++ x, z ++ [some (), none], by simp [w, List.replicate_succ, List.append_assoc]⟩
    exact (List.isChain_append.mp hyy).2.2 l (List.getLast?_eq_some_getLast _) h0 rfl hhl.symm
  · set c := (h0 :: y').count (some ())
    have hc : 0 < c := List.count_pos_iff.mpr <| by
      have : l ∈ h0 :: y' := List.getLast_mem _
      rcases h0 with _ | ⟨⟨⟩⟩ <;> rcases l with _ | ⟨⟨⟩⟩ <;> simp_all
    obtain ⟨s, hs, heq⟩ := hpump (p + 1)
    have h1 : x.count (some ()) + c + z.count (some ()) = p - 1 := by
      rw [← List.count_append, ← List.count_append, ← hw, hW]
      simp [List.count_flatten]
    have h2 : x.count (some ()) + (p * c + c + (z.count (some ()) + 1)) = s.length := by
      simpa [w, c, dollarSep_singletons, List.count_flatten, Function.comp_def, Nat.add_assoc,
        Nat.add_one_mul] using congrArg (List.count (some ())) heq
    exact Nat.not_prime_mul hp.one_lt.ne' (by omega) ((by
      have := hp.one_lt
      rw [Nat.mul_add, Nat.mul_one]
      omega : s.length = p * (1 + c)) ▸ hs)

end Cslib.ForMathlib.Language
