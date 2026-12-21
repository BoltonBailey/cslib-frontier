/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.LSystem.Basic
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ThueMorse
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.FibonacciPalindromesAndBalance
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import Mathlib.Tactic.Linarith

/-!
# Morphic Factor Complexity Bounds

Strictly zero-`Real`, zero-`Complex`, and completely computable factor-complexity upper bounds for
iterated word endomorphisms (`Language.Hom α α`, `Cslib.Language.D0LSystem`) and uniform fixed
points, complementing the Morse–Hedlund lower-bound dichotomy in `MorseHedlund.lean`
(`[ChoffrutKarhumaki1997]`, Vol. 1, Ch. 6; `[EhrenfeuchtLeeRozenberg1975]`; `[Pansiot1984]`).

## Main definitions

* `Cslib.Combinatorics.Words.IsUniformMorphism`: every letter image `h [a]` of a word endomorphism
  `h : Language.Hom α α` has fixed length `k`.
* `Cslib.Combinatorics.Words.IsUniformFixedPoint`: infinite word `w : ℕ → α` fixed under a
  `k`-uniform morphism (`wordSlice w (k * i) k = h [w i]`).
* `Cslib.Combinatorics.Words.IsGrowingMorphism`: uniform one-step expansion
  `∀ a, 2 ≤ (h [a]).length` of a word endomorphism `h : Language.Hom α α` (the growing D0L / GD0L
  condition of `[EhrenfeuchtLeeRozenberg1975]`, strictly stronger than `[Pansiot1984]`'s asymptotic
  growing condition `lim |h^[n] [a]| = ∞`).
* `Cslib.Combinatorics.Words.thueMorseMorph`: the `2`-uniform Thue–Morse word endomorphism
  `false ↦ [false, true]`, `true ↦ [true, false]` as a `Language.Hom Bool Bool`.

## Main results

* `Cslib.Combinatorics.Words.uniform_morphic_factor_complexity_le`: every fixed point `w` of a
  `k`-uniform morphism (`k ≥ 2`) over a finite alphabet `α` has at most linear factor complexity
  `≤ k * (Fintype.card α) ^ 2 * n` for every `1 ≤ n` (`[EhrenfeuchtLeeRozenberg1975]`).
* `Cslib.Combinatorics.Words.growing_d0l_factor_complexity_le`: for any one-step growing morphism
  `h : Language.Hom α α` (`∀ a, 2 ≤ (h [a]).length ≤ L`) over a finite alphabet `α` and
  single-letter axiom `[a₀]`, all length-`n` factors (`1 ≤ n`) of the D0L language
  `({ morphism := h, axiomWord := [a₀] } : Cslib.Language.D0LSystem α).language` lie in a finite
  set of cardinality at most `2 * L * (Fintype.card α) ^ 2 * (Nat.log 2 n + 1) * n`
  (`O(n log n)`, `[EhrenfeuchtLeeRozenberg1975]`, `[Pansiot1984]`).
* `Cslib.Combinatorics.Words.thueMorse_isUniformFixedPoint` and
  `Cslib.Combinatorics.Words.thueMorse_factor_complexity_bounds`: concrete instantiation on
  `thueMorse`, combining `uniform_morphic_factor_complexity_le` with Morse–Hedlund to obtain for
  every `1 ≤ n` the exact `Finset` `S` of all length-`n` factors of `thueMorse`
  (`∀ u, u ∈ S ↔ ∃ i, wordSlice thueMorse i n = u`) with `n + 1 ≤ S.card` and `S.card ≤ 8 * n`.

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, in *Handbook of Formal Languages*,
  Vol. 1, Chapter 6][ChoffrutKarhumaki1997]
* [A. Ehrenfeucht, K. P. Lee, and G. Rozenberg, *Subword Complexities of Various Classes of
  Deterministic Developmental Languages without Interactions*][EhrenfeuchtLeeRozenberg1975]
* [J.-J. Pansiot, *Complexité des facteurs des mots infinis engendrés par morphismes
  itérés*][Pansiot1984]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.Words

universe u

section MorphismDefs

variable {α : Type u}

/-- A word endomorphism `h : Language.Hom α α` is `k`-uniform if every letter image `h [a]` has
length `k`. -/
@[expose] def IsUniformMorphism (h : _root_.Language.Hom α α) (k : ℕ) : Prop :=
  ∀ a : α, (h [a]).length = k

/-- An infinite word `w : ℕ → α` is a fixed point of a `k`-uniform morphism `h` if every
length-`k` block `wordSlice w (k * i) k` equals `h [w i]`. -/
@[expose] def IsUniformFixedPoint (h : _root_.Language.Hom α α) (k : ℕ) (w : ℕ → α) : Prop :=
  IsUniformMorphism h k ∧ ∀ i : ℕ, wordSlice w (k * i) k = h [w i]

/-- A word endomorphism `h : Language.Hom α α` satisfies uniform one-step expansion (the growing
D0L / GD0L condition of `[EhrenfeuchtLeeRozenberg1975]`) if every letter maps to a word of length
at least `2` (`∀ a, 2 ≤ (h [a]).length`). This is strictly stronger than `[Pansiot1984]`'s
asymptotic growing condition `lim_{n → ∞} (h^[n] [a]).length = ∞`, which is satisfied for example
by the Fibonacci morphism `false ↦ [false, true]`, `true ↦ [false]`. -/
@[expose] def IsGrowingMorphism (h : _root_.Language.Hom α α) : Prop :=
  ∀ a : α, 2 ≤ (h [a]).length

private theorem two_pow_le_length_iterate_of_growing {h : _root_.Language.Hom α α}
    (hgrow : IsGrowingMorphism h) (m : ℕ) (a : α) :
    2 ^ m ≤ (h^[m] [a]).length := by
  have hstep : ∀ w : List α, 2 * w.length ≤ (h w).length := by
    intro w
    induction w with
    | nil => simp
    | cons c w ih =>
      have := hgrow c
      rw [h.map_cons, List.length_append, List.length_cons]
      omega
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (Nat.mul_le_mul_left 2 ih).trans (hstep _)

end MorphismDefs

/-! ## Uniform morphic linear factor complexity -/

section UniformComplexity

variable {α : Type u}

private theorem wordSlice_append (w : ℕ → α) (start len₁ len₂ : ℕ) :
    wordSlice w start len₁ ++ wordSlice w (start + len₁) len₂ =
      wordSlice w start (len₁ + len₂) := by
  refine List.ext_getElem (by simp [wordSlice_length]) fun j hj₁ hj₂ => ?_
  rw [wordSlice_length] at hj₂
  rw [wordSlice_getElem w start (len₁ + len₂) j hj₂]
  by_cases hlt : j < len₁
  · rw [List.getElem_append_left (by rw [wordSlice_length]; exact hlt),
      wordSlice_getElem w start len₁ j hlt]
  · rw [List.getElem_append_right (by rw [wordSlice_length]; omega)]
    simp only [wordSlice_length, wordSlice_getElem w (start + len₁) len₂ (j - len₁) (by omega)]
    congr 1
    omega

private theorem wordSlice_apply_of_uniform {h : _root_.Language.Hom α α} {k : ℕ} {w : ℕ → α}
    (hfix : IsUniformFixedPoint h k w) (start len : ℕ) :
    h (wordSlice w start len) = wordSlice w (k * start) (k * len) := by
  induction len with
  | zero => simp [wordSlice]
  | succ len ih =>
    rw [wordSlice_succ, h.map_append, ih, ← hfix.2 (start + len),
      show k * (start + len) = k * start + k * len by ring,
      show k * (len + 1) = k * len + k by ring, wordSlice_append]

private theorem wordSlice_pow_of_uniform {h : _root_.Language.Hom α α} {k : ℕ} {w : ℕ → α}
    (hfix : IsUniformFixedPoint h k w) (m i : ℕ) :
    wordSlice w (k ^ m * i) (k ^ m) = h^[m] [w i] := by
  induction m with
  | zero => simp [wordSlice]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih, wordSlice_apply_of_uniform hfix,
      show k * (k ^ m * i) = k ^ (m + 1) * i by ring,
      show k * k ^ m = k ^ (m + 1) by ring]

/-- **Linear factor complexity of `k`-uniform morphic words (`[EhrenfeuchtLeeRozenberg1975]`,
`[ChoffrutKarhumaki1997]`):** if `w : ℕ → α` is a fixed point of a `k`-uniform word endomorphism
`h : Language.Hom α α` (`2 ≤ k`) over a finite alphabet `α`, then for every `1 ≤ n`, all length-`n`
factors of `w` lie in a finite set of cardinality at most `k * (Fintype.card α) ^ 2 * n`. -/
theorem uniform_morphic_factor_complexity_le [Fintype α]
    {h : _root_.Language.Hom α α} {k : ℕ} {w : ℕ → α} (hk : 2 ≤ k)
    (hfix : IsUniformFixedPoint h k w) {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset (List α), S.card ≤ k * (Fintype.card α) ^ 2 * n ∧
      ∀ i : ℕ, wordSlice w i n ∈ S := by
  classical
  let m : ℕ := if n ≤ 1 then 0 else Nat.log k (n - 1) + 1
  have hkm_pos : 0 < k ^ m := pow_pos (by omega) m
  have hn_le_km : n ≤ k ^ m := by
    dsimp only [m]
    split_ifs with h1
    · simp only [pow_zero]
      omega
    · have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < k) (n - 1)
      rw [Nat.succ_eq_add_one] at hlt
      omega
  have hkm_le_kn : k ^ m ≤ k * n := by
    dsimp only [m]
    split_ifs with h1
    · simp only [pow_zero]
      nlinarith
    · have hle := Nat.pow_log_le_self k (show n - 1 ≠ 0 by omega)
      rw [pow_succ']
      exact (Nat.mul_le_mul_left k hle).trans (Nat.mul_le_mul_left k (Nat.sub_le n 1))
  let S : Finset (List α) :=
    ((Finset.univ : Finset α) ×ˢ (Finset.univ : Finset α) ×ˢ Finset.range (k ^ m)).image
      fun ⟨a, b, r⟩ => ((h^[m] [a, b]).drop r).take n
  refine ⟨S, ?_, fun i => ?_⟩
  · have hcard : S.card ≤ (Fintype.card α) ^ 2 * k ^ m := by
      refine Finset.card_image_le.trans ?_
      simp only [Finset.card_product, Finset.card_univ, Finset.card_range]
      rw [sq, mul_assoc]
    have hbound : (Fintype.card α) ^ 2 * k ^ m ≤ (Fintype.card α) ^ 2 * (k * n) :=
      Nat.mul_le_mul_left _ hkm_le_kn
    have hcomm : (Fintype.card α) ^ 2 * (k * n) = k * (Fintype.card α) ^ 2 * n := by ring
    omega
  · set q := i / k ^ m
    set r := i % k ^ m
    have hrlt : r < k ^ m := Nat.mod_lt i hkm_pos
    refine Finset.mem_image.mpr ⟨(w q, w (q + 1), r),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hrlt⟩⟩,
      ?_⟩
    have hpair : h^[m] [w q, w (q + 1)] = wordSlice w (k ^ m * q) (2 * k ^ m) := by
      rw [show ([w q, w (q + 1)] : List α) = [w q] ++ [w (q + 1)] from rfl, h.iterate_append,
        ← wordSlice_pow_of_uniform hfix m q, ← wordSlice_pow_of_uniform hfix m (q + 1),
        show k ^ m * (q + 1) = k ^ m * q + k ^ m by ring,
        show 2 * k ^ m = k ^ m + k ^ m by ring, wordSlice_append]
    dsimp only
    rw [hpair, show 2 * k ^ m = r + (2 * k ^ m - r) by omega, wordSlice_drop,
      wordSlice_take w (k ^ m * q + r) n (2 * k ^ m - r) (by omega), Nat.div_add_mod]

end UniformComplexity

/-! ## Growing D0L `O(n log n)` factor complexity -/

section GrowingComplexity

variable {α : Type u}

private theorem flatMap_take_succ {β : Type*} (f : α → List β) (xs : List α) {p : ℕ}
    (hp : p < xs.length) :
    (xs.take (p + 1)).flatMap f = (xs.take p).flatMap f ++ f (xs[p]'hp) := by
  rw [List.take_succ_eq_append_getElem hp, List.flatMap_append, List.flatMap_singleton]

private theorem length_flatMap_take_succ {β : Type*} (f : α → List β) (xs : List α) {p : ℕ}
    (hp : p < xs.length) :
    ((xs.take (p + 1)).flatMap f).length =
      ((xs.take p).flatMap f).length + (f (xs[p]'hp)).length := by
  rw [flatMap_take_succ f xs hp, List.length_append]

private theorem infix_of_slice_within {β : Type*} {w a b c u : List β} (hw : w = a ++ b ++ c)
    {s : ℕ} (hs_lo : a.length ≤ s) (hs_hi : s + u.length ≤ a.length + b.length)
    (hu : (w.drop s).take u.length = u) :
    u <:+: b := by
  rw [← hu, hw, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hs_lo,
    List.nil_append, List.drop_append, Nat.sub_eq_zero_of_le (by omega : s - a.length ≤ b.length),
    List.drop_zero, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Any nonempty factor `u` of `xs.flatMap f` either lies inside a single block `f xs[p]`, lies
inside two adjacent blocks `f xs[p] ++ f xs[p + 1]`, or straddles at least three consecutive
blocks, covering `f xs[p + 1]` strictly inside `u` and starting `t < u.length` letters before
the end of block `p`. -/
private theorem infix_flatMap_trichotomy {β : Type*} (f : α → List β) (xs : List α) (u : List β)
    (hu : 0 < u.length) (hinf : u <:+: xs.flatMap f) :
    (∃ (p : ℕ) (hp : p < xs.length), u <:+: f (xs[p]'hp)) ∨
      (∃ (p : ℕ) (hp : p + 1 < xs.length),
        u <:+: f (xs[p]'(by omega)) ++ f (xs[p + 1]'hp)) ∨
      (∃ (p : ℕ) (hp : p + 2 < xs.length) (t : ℕ),
        t < u.length ∧ (f (xs[p + 1]'(by omega))).length < u.length ∧
          u = ((xs.flatMap f).drop (((xs.take (p + 1)).flatMap f).length - t)).take u.length) := by
  rcases hinf with ⟨s, t₀, hst⟩
  have hslen : s.length + u.length ≤ (xs.flatMap f).length := by
    simpa only [← hst, List.length_append] using Nat.le_add_right (s.length + u.length) t₀.length
  have hu_slice : ((xs.flatMap f).drop s.length).take u.length = u := by
    rw [← hst, List.append_assoc, List.drop_left, List.take_left]
  obtain ⟨p, hp, j, hj, hs_eq⟩ := List.exists_flatMap_prefix_add (index := s.length) xs f (by omega)
  have hlt {k} (hk : ((xs.take k).flatMap f).length < (xs.flatMap f).length) : k < xs.length :=
    Nat.lt_of_not_le fun hge => Nat.lt_irrefl _ (List.take_of_length_le hge ▸ hk)
  have hp_step := length_flatMap_take_succ f xs hp
  by_cases h1 : s.length + u.length ≤ ((xs.take (p + 1)).flatMap f).length
  · exact Or.inl ⟨p, hp, infix_of_slice_within (a := (xs.take p).flatMap f)
      (by rw [← flatMap_take_succ f xs hp, ← List.flatMap_append, List.take_append_drop])
      (by omega) (hp_step ▸ h1) hu_slice⟩
  · have hp1 : p + 1 < xs.length := hlt (by omega)
    have hp1_step := length_flatMap_take_succ f xs hp1
    by_cases h2 : s.length + u.length ≤ ((xs.take (p + 1 + 1)).flatMap f).length
    · exact Or.inr (Or.inl ⟨p, hp1, infix_of_slice_within (a := (xs.take p).flatMap f) (by
        rw [← List.append_assoc (xs.take p |>.flatMap f), ← flatMap_take_succ f xs hp,
          ← flatMap_take_succ f xs hp1, ← List.flatMap_append, List.take_append_drop])
        (by omega) (List.length_append.symm ▸ by omega) hu_slice⟩)
    · exact Or.inr (Or.inr ⟨p, hlt (k := p + 1 + 1) (by omega), ((xs.take (p + 1)).flatMap f).length
        - s.length, by omega, by omega, by rw [Nat.sub_sub_self (by omega), hu_slice]⟩)

/-- Minimal-ancestor straddling lemma for growing D0L languages (`[EhrenfeuchtLeeRozenberg1975]`,
`[Pansiot1984]`): every factor `u` of length `≥ 3` occurring in the D0L language generated by a
one-step growing morphism `h` (`∀ a, 2 ≤ (h [a]).length ≤ L`) from `[a₀]` is a length-`u.length`
window of `h^[r + 1] [x, y]` anchored within `t < u.length` letters of block boundary `p < 2 * L`
at depth `r < Nat.log 2 u.length + 1`. -/
private theorem exists_straddling_pair_of_growing_d0l_factor {h : _root_.Language.Hom α α}
    {L : ℕ} (hgrow : IsGrowingMorphism h) (hL : ∀ a : α, (h [a]).length ≤ L) {a₀ : α}
    {u : List α} (hu3 : 3 ≤ u.length)
    (hfac : ∃ w ∈ ({ morphism := h, axiomWord := [a₀] } : Cslib.Language.D0LSystem α).language,
      u <:+: w) :
    ∃ (x y : α) (r p t : ℕ),
      r < Nat.log 2 u.length + 1 ∧ p < 2 * L ∧ t < u.length ∧
      let B := (((h [x, y]).take (p + 1)).flatMap fun c => h^[r] [c]).length
      ((h^[r + 1] [x, y]).drop (B - t)).take u.length = u := by
  classical
  rcases hfac with ⟨_, ⟨m, rfl⟩, hm⟩
  have hpair : ∀ k (a : α), h^[k] [a] <:+: h^[k] [a, a] := fun k a =>
    (h.iterate_append k [a] [a]) ▸ (List.prefix_append _ _).isInfix
  have hex : ∃ R : ℕ, ∃ x y : α, u <:+: h^[R] [x, y] := ⟨m, a₀, a₀, hm.trans (hpair m a₀)⟩
  obtain ⟨x, y, hR⟩ := Nat.find_spec hex
  have hRpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 =>
    absurd (h0 ▸ hR).length_le (by simp; omega)
  set r := Nat.find hex - 1
  have hflat : h^[r + 1] [x, y] = (h [x, y]).flatMap fun c => h^[r] [c] :=
    (Function.iterate_succ_apply h r [x, y]).trans (h.iterate_eq_flatMap r (h [x, y]))
  rcases infix_flatMap_trichotomy (fun c => h^[r] [c]) (h [x, y]) u (by omega)
      (hflat ▸ (show Nat.find hex = r + 1 by omega) ▸ hR) with
    ⟨p, hp, h1⟩ | ⟨p, hp, h2⟩ | ⟨p, hp, t, htlt, hmid, hueq⟩
  · exact (Nat.find_min hex (by omega) ⟨_, _, h1.trans (hpair r _)⟩).elim
  · exact (Nat.find_min hex (by omega) ⟨_, _, (h.iterate_append r [_] [_]).symm ▸ h2⟩).elim
  · exact ⟨x, y, r, p, t, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide)
      ((two_pow_le_length_iterate_of_growing hgrow r _).trans hmid.le)),
      lt_of_lt_of_le (by omega) (h.length_apply_le_mul hL [x, y]), htlt, hflat.symm ▸ hueq.symm⟩

/-- **Growing D0L `O(n log n)` factor complexity (`[EhrenfeuchtLeeRozenberg1975]`, `[Pansiot1984]`,
`[ChoffrutKarhumaki1997]`):** for every word endomorphism `h : Language.Hom α α` satisfying uniform
one-step expansion (`IsGrowingMorphism h`, i.e. `∀ a, 2 ≤ (h [a]).length`) with upper bound
`∀ a, (h [a]).length ≤ L` over a finite alphabet `α`, every single-letter axiom `a₀ : α`, and every
`1 ≤ n`, all length-`n` factors occurring across the D0L language
`({ morphism := h, axiomWord := [a₀] } : Cslib.Language.D0LSystem α).language` lie in a finite set
of cardinality at most `2 * L * (Fintype.card α) ^ 2 * (Nat.log 2 n + 1) * n`.

Note that `IsGrowingMorphism` is the uniform one-step growing D0L (GD0L) hypothesis of
`[EhrenfeuchtLeeRozenberg1975]` specialized to a single-letter axiom `[a₀]`, which is strictly
stronger than `[Pansiot1984]`'s asymptotic growing hypothesis `lim_{n → ∞} (h^[n] [a]).length = ∞`
(satisfied e.g. by the Fibonacci morphism `false ↦ [false, true]`, `true ↦ [false]`). -/
theorem growing_d0l_factor_complexity_le [Fintype α]
    {h : _root_.Language.Hom α α} {L : ℕ} (hgrow : IsGrowingMorphism h)
    (hL : ∀ a : α, (h [a]).length ≤ L) (a₀ : α) {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset (List α),
      S.card ≤ 2 * L * (Fintype.card α) ^ 2 * (Nat.log 2 n + 1) * n ∧
      ∀ u : List α, u.length = n →
        (∃ w ∈ ({ morphism := h, axiomWord := [a₀] } : Cslib.Language.D0LSystem α).language,
          u <:+: w) → u ∈ S := by
  classical
  by_cases hn2 : n ≤ 2
  · refine ⟨((Finset.univ : Finset α) ×ˢ Finset.univ).image fun ⟨a, b⟩ => [a, b].take n,
      Finset.card_image_le.trans (by
        have : 0 < 2 * L * (Nat.log 2 n + 1) := by nlinarith [hgrow a₀, hL a₀]
        simp only [Finset.card_product, Finset.card_univ]; nlinarith [Nat.mul_pos this hn]),
      fun u hulen _ => match u with
      | [a] => Finset.mem_image.mpr ⟨(a, a), by simp, by simp [← hulen]⟩
      | [a, b] => Finset.mem_image.mpr ⟨(a, b), by simp, by simp [← hulen]⟩
      | [] | _ :: _ :: _ :: _ => absurd hulen (by simp; omega)⟩
  · refine ⟨((Finset.univ : Finset α) ×ˢ Finset.univ ×ˢ Finset.range (Nat.log 2 n + 1) ×ˢ
        Finset.range (2 * L) ×ˢ Finset.range n).image fun ⟨x, y, r, p, t⟩ =>
          ((h^[r + 1] [x, y]).drop
            ((((h [x, y]).take (p + 1)).flatMap fun c => h^[r] [c]).length - t)).take n,
      Finset.card_image_le.trans_eq (by simp; ring),
      fun u hulen hfac => ?_⟩
    obtain ⟨x, y, r, p, t, hr, hp, ht, hueq⟩ :=
      exists_straddling_pair_of_growing_d0l_factor hgrow hL (by omega) hfac
    exact Finset.mem_image.mpr ⟨(x, y, r, p, t), by simp [← hulen, hr, hp, ht], hulen ▸ hueq⟩

end GrowingComplexity

/-! ## Concrete instantiation: linear factor-complexity bracket for Thue–Morse -/

section ThueMorseComplexity

/-- The Thue–Morse `2`-uniform word endomorphism `false ↦ [false, true]`,
`true ↦ [true, false]`. -/
@[expose] def thueMorseMorph : _root_.Language.Hom Bool Bool :=
  _root_.Language.Hom.lift fun b => [b, !b]

/-- `thueMorse` is a fixed point of the `2`-uniform morphism `thueMorseMorph`. -/
theorem thueMorse_isUniformFixedPoint : IsUniformFixedPoint thueMorseMorph 2 thueMorse := by
  refine ⟨fun _ => rfl, fun i => ?_⟩
  rw [wordSlice_two, thueMorse_recurrence.2.1 i, thueMorse_recurrence.2.2.1 i]
  rfl

/-- **Exact length-`n` factor-complexity bracket for `thueMorse`:** combining
`uniform_morphic_factor_complexity_le` with Morse–Hedlund (`morse_hedlund_eventuallyPeriodic_iff`)
and the aperiodicity of `thueMorse` (`fibWord_not_eventuallyPeriodic_and_balanced`), for every
`1 ≤ n` the exact `Finset` `S` of all length-`n` factors of `thueMorse`
(`∀ u, u ∈ S ↔ ∃ i, wordSlice thueMorse i n = u`) satisfies `n + 1 ≤ S.card` and
`S.card ≤ 8 * n`. -/
theorem thueMorse_factor_complexity_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset (List Bool),
      (∀ u, u ∈ S ↔ ∃ i : ℕ, wordSlice thueMorse i n = u) ∧
      n + 1 ≤ S.card ∧ S.card ≤ 8 * n := by
  classical
  obtain ⟨S₀, hS₀card, hS₀mem⟩ :=
    uniform_morphic_factor_complexity_le (by decide : 2 ≤ 2) thueMorse_isUniformFixedPoint hn
  let S : Finset (List Bool) := S₀.filter fun u => ∃ i : ℕ, wordSlice thueMorse i n = u
  have hmem : ∀ u, u ∈ S ↔ ∃ i : ℕ, wordSlice thueMorse i n = u := fun u => by
    simp only [S, Finset.mem_filter]
    exact ⟨fun h => h.2, fun ⟨i, hi⟩ => ⟨hi ▸ hS₀mem i, i, hi⟩⟩
  have hlow : n + 1 ≤ S.card :=
    (morse_hedlund_eventuallyPeriodic_iff thueMorse).2
      fibWord_not_eventuallyPeriodic_and_balanced.2.1 n S fun i => (hmem _).2 ⟨i, rfl⟩
  have hhi : S.card ≤ 8 * n := by
    rw [Fintype.card_bool] at hS₀card
    exact (Finset.card_filter_le _ _).trans (by omega)
  exact ⟨S, hmem, hlow, hhi⟩

end ThueMorseComplexity

/-! ## Non-uniform growing D0L boundary witness -/

-- Non-uniform growing morphism (`false ↦ [false, true]`, `true ↦ [true, false, false]`, `L = 3`):
-- verifies `IsGrowingMorphism`, membership in `Cslib.Language.D0LSystem.language`, and a concrete
-- finite factor cover from `growing_d0l_factor_complexity_le` at `n = 3`.
private example :
    let h : _root_.Language.Hom Bool Bool :=
      _root_.Language.Hom.lift fun b => if b then [true, false, false] else [false, true]
    let G : Cslib.Language.D0LSystem Bool := { morphism := h, axiomWord := [false] }
    IsGrowingMorphism h ∧
      (∀ b, (h [b]).length ≤ 3) ∧
      (∃ w ∈ G.language, [true, false, false] <:+: w) ∧
      ∃ S : Finset (List Bool), S.card ≤ 144 ∧ [true, false, false] ∈ S := by
  intro h G
  have hgrow : IsGrowingMorphism h := fun b => by cases b <;> decide
  have hL : ∀ b, (h [b]).length ≤ 3 := fun b => by cases b <;> decide
  have hfac : ∃ w ∈ G.language, [true, false, false] <:+: w := ⟨G.word 2, ⟨2, rfl⟩, by decide⟩
  obtain ⟨S, hScard, hSmem⟩ := growing_d0l_factor_complexity_le hgrow hL false (by decide : 1 ≤ 3)
  have hbound : 2 * 3 * (Fintype.card Bool) ^ 2 * (Nat.log 2 3 + 1) * 3 = 144 := by decide
  exact ⟨hgrow, hL, hfac, S, hbound ▸ hScard, hSmem [true, false, false] rfl hfac⟩

end Cslib.Combinatorics.Words
