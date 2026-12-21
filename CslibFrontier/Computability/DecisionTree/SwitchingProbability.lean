/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Switching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Foundations.Data.BitString.Agree
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Superset
import CslibFrontier.Logics.Propositional.DNF.ModelCount
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Tactic.LinarithCast

/-!
# The switching lemma as a probability bound

Arora and Barak state Håstad's switching lemma as a probability bound (Lemma 13.2 of the web
draft dated 2007-01-08, p. 236/252): if `f` is expressible as a `k`-DNF on `n` variables and `ρ`
is a random restriction that assigns random values to `t` randomly selected input bits, then for
every `s ≥ 2`,
`Pr_ρ[f|ρ is not expressible as an s-CNF] ≤ ((n - t) k ^ 10 / n) ^ (s / 2)`.
The draft leaves "verifying the exact bound" from its counting to Exercise 3 of Chapter 13.

This file proves that bound for every `k`. For `k ≠ 1` it is derived from the counting form of the
switching lemma (`DNF.card_switching_le`): at most `#R(ℓ - s) (4k)^s` restrictions leaving
`ℓ = n - t` variables free leave decision tree complexity at least `s`, and a decision tree of depth
below `s` gives an `s`-CNF (`DecisionTree.toCNF`). The random restriction is a uniform element of
`PartialAssignment.withFree (Fin n) (n - t)`, which leaves `n - t` (truncated subtraction) variables
free and so fixes `min t n` of them: exactly `t` when `t ≤ n`, the draft's setting, and all `n` when
`t > n` (for example, `n = 1` and `t = 2` fix one bit). The theorem is stated for every `t`. The
ratio `#R(ℓ - s) / #R(ℓ)` is bounded directly with `Nat.choose_sub_mul_pow_le`, which gives
`C(n, ℓ - s) / C(n, ℓ) ≤ (ℓ / (n - ℓ + 1)) ^ s`; this is a stronger form of the corrected Exercise
13.3(a) (`Nat.choose_add_le_choose_mul_div_pow`, which this file does not use). The result is
`Pr ≤ (8 k (n - t) / (t + 1)) ^ s` for `t ≤ n`, which is at most the draft's bound when
`(n - t) k ^ 10 < n` and `k ≥ 2`; otherwise the draft's bound is at least `1`.

**The case `k = 1`.** Here the counting bound has the factor `8 ^ s`, which `k ^ 10 = 1` does not
absorb, and the draft's proof (an encoding into `{0, 1, ⋆}^{2ks}`) does not give the bound
either. A direct argument does. Under a bad restriction of a formula whose terms have at most one
literal, every fixed literal of the formula is false (otherwise the restricted function is `true`),
and more than `s` of its variables stay free (otherwise a decision tree on them gives an `s`-CNF).
Drawing the restriction as a free set `J` of size `u = n - t` and a word, the word is forced on the
fixed variables of the formula. Weighting `J` by `y ^ (#(J ∩ V) - s - 1) ≥ 1` with
`y = (n + u) / (2u)` and expanding `(2y) ^ #(J ∩ V)` over the subsets of the variables `V` of the
formula bounds the probability by `(2u / (n + u)) ^ (s + 1)`
(`Cslib.sum_powersetCard_ite_half_pow_le`), and `2u / (n + u) ≤ √(u / n)`.

## Main results

* `Cslib.Logic.PL.DNF.card_filter_not_cnf_div_card_le`: Arora–Barak, Lemma 13.2.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft 2007-01-08,
  Lemma 13.2][AroraBarak07]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
-/

public section

open Finset

namespace Cslib.Logic.PL

open BitString DecisionTree

namespace DNF

/-- Squaring a nonnegative base halves the exponent: `x ^ s ≤ y ^ (s / 2)` whenever `x ^ 2 ≤ y`. -/
private theorem pow_le_rpow_half {x y : ℝ} {s : ℕ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) :
    x ^ s ≤ y ^ ((s : ℝ) / 2) :=
  (by rw [← Real.rpow_two, ← Real.rpow_mul hx, show (2 : ℝ) * ((s : ℝ) / 2) = s by ring,
    Real.rpow_natCast] : x ^ s = (x ^ 2) ^ ((s : ℝ) / 2)).trans_le
    (Real.rpow_le_rpow (by positivity) h (by positivity))

/-! ### Terms of one literal -/

open Classical in
/-- **Lemma 13.2 for `k = 1`.** A function given by a formula in disjunctive normal form whose
terms have at most one literal fails to restrict to an `s`-CNF with probability at most
`((n - t) / n) ^ (s / 2)`.

If a fixed literal is true, the restricted function is the constant `true`; otherwise it reads
only the free variables of the formula, and a decision tree querying them gives a CNF with clauses
of at most that many literals. So under a bad restriction every fixed literal of the formula is
false, and more than `s` of its variables stay free. Drawing the restriction as a free set `J` and a
word (`PartialAssignment.sum_card_filter_outside`), the word is forced on the fixed variables of
the formula, and `Cslib.sum_powersetCard_ite_half_pow_le` bounds the probability by
`(2u / (n + u)) ^ (s + 1)` with `u = n - t`. Since `2u / (n + u) ≤ √(u / n)` and
`2u / (n + u) ≤ 1`, this is at most `(u / n) ^ (s / 2)`. -/
private theorem card_filter_not_cnf_div_card_le_of_length_le_one {n s t : ℕ}
    {f : (Fin n → Bool) → Bool}
    (hf : ∃ F : DNF (Fin n), (∀ T ∈ F, T.length ≤ 1) ∧ ∀ x, DNF.eval x F = f x) :
    (#{ρ ∈ PartialAssignment.withFree (Fin n) (n - t) |
        ¬ ∃ G : CNF (Fin n), (∀ c ∈ G, c.length ≤ s) ∧ ∀ x, CNF.eval x G = f (ρ.fill x)} : ℝ) /
      #(PartialAssignment.withFree (Fin n) (n - t)) ≤
    (((n - t : ℕ) : ℝ) / n) ^ ((s : ℝ) / 2) := by
  classical
  obtain ⟨F, hk, hF⟩ := hf
  set u := n - t
  set W := PartialAssignment.withFree (Fin n) u
  set B := {ρ ∈ W | ¬ ∃ G : CNF (Fin n), (∀ c ∈ G, c.length ≤ s) ∧
    ∀ x, CNF.eval x G = f (ρ.fill x)}
  set V : Finset (Fin n) := (CNF.vars F).toFinset
  -- a bad restriction fixes no literal of `F` to true and leaves more than `s` variables free
  set E : PartialAssignment (Fin n) → Prop :=
    fun ρ => (∀ T ∈ F, ∀ l ∈ T, ρ l.1 ≠ some l.2) ∧ s < #(ρ.free ∩ V)
  have hsub : B ⊆ W.filter E := fun ρ hρ =>
    mem_filter.2 ⟨(mem_filter.1 hρ).1, fun T hT l hlT hρl => (mem_filter.1 hρ).2 ⟨[], by simp,
        fun x => ((hF _).symm.trans <| (DNF.eval_eq_true_iff _ _).2 ⟨T, hT, by
          have := hk T hT
          rcases T with _ | ⟨a, _ | _⟩ <;> simp_all [Literal.eval]⟩).symm⟩,
      by_contra fun hle => (mem_filter.1 hρ).2 ⟨(queryAll (fun x => f (ρ.fill x))
        (ρ.free ∩ V).toList fun _ => false).toCNF,
        fun c hc => (length_le_depth_of_mem_toCNF hc).trans
          ((depth_queryAll_le _ _ _).trans ((length_toList _).le.trans (not_lt.1 hle))),
        fun x => (eval_toCNF _ x).trans <| (eval_queryAll _ _ _ x).trans <| (hF _).symm.trans <|
          (DNF.eval_congr fun v hv => by cases hρv : ρ v <;> simp [hρv, V, hv]).trans (hF _)⟩⟩
  rcases Nat.eq_zero_or_pos u with hu0 | hupos
  · -- no free variables: nothing is bad
    rw [eq_empty_of_forall_notMem fun ρ hρ =>
        ((mem_filter.1 (hsub hρ)).2.2.trans_le ((card_le_card inter_subset_left).trans_eq
          ((PartialAssignment.mem_withFree.1 (mem_filter.1 hρ).1).trans hu0))).not_ge
          (Nat.zero_le _), card_empty, Nat.cast_zero, zero_div]
    positivity
  have hun : u ≤ n := Nat.sub_le n t
  -- the probability is at most `g ^ (s + 1)` with `g = 2u / (n + u)`, `g ≤ 1`, and `g ^ 2 ≤ u / n`
  set g : ℝ := 2 * u / (n + u)
  refine ((?_ : (#B : ℝ) / #W ≤ g ^ (s + 1)).trans (pow_le_pow_of_le_one (by positivity)
    ((div_le_one (by positivity)).2 (by cast_linarith)) (Nat.le_succ s))).trans
    (pow_le_rpow_half (by positivity) <| by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by cast_linarith)]
      cast_nlinarith [sq_nonneg ((n : ℝ) - u)])
  rw [show (#W : ℝ) = n.choose u * 2 ^ (n - u) by simp [W, PartialAssignment.card_withFree],
    div_le_iff₀ (mul_pos (Nat.cast_pos.2 (Nat.choose_pos hun)) (by positivity))]
  refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ u) ?_ (by positivity)
  calc (2 : ℝ) ^ u * #B
      ≤ ∑ J ∈ (univ : Finset (Fin n)).powersetCard u,
          (#{z : Fin n → Bool | E (PartialAssignment.outside J z)} : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_left (2 ^ u) (card_le_card hsub)).trans_eq
          (PartialAssignment.sum_card_filter_outside E u).symm
    _ ≤ 2 ^ n * ∑ J ∈ (univ : Finset (Fin n)).powersetCard u,
          (if s + 1 ≤ #(J ∩ V) then ((1 : ℝ) / 2) ^ #(V \ J) else 0) := by
        rw [mul_sum]
        refine sum_le_sum fun J _ => ?_
        split_ifs with hs
        · rw [one_div, inv_pow, ← pow_sub₀ _ two_ne_zero (by simpa using card_le_univ (V \ J))]
          exact_mod_cast (card_le_of_forall_agree (F := V \ J) fun x hx y hy i hi => by
            obtain ⟨T, hT, b, hl⟩ := CNF.mem_vars.1 (List.mem_toFinset.1 (mem_sdiff.1 hi).1)
            have hv (z) (h : E (PartialAssignment.outside J z)) : z i = !b := Bool.eq_not_of_ne <|
              by simpa [PartialAssignment.outside, (mem_sdiff.1 hi).2] using h.1 T hT _ hl
            exact (hv x (mem_filter.1 hx).2).trans (hv y (mem_filter.1 hy).2).symm).trans_eq
            (by simp)
        · rw [mul_zero, Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff]
          exact fun z _ hz => hs (by simpa using hz.2 : s < #(J ∩ V))
    _ ≤ 2 ^ n * (n.choose u * g ^ (s + 1)) :=
        mul_le_mul_of_nonneg_left (sum_powersetCard_ite_half_pow_le hupos hun V) (by positivity)
    _ = 2 ^ u * (g ^ (s + 1) * (n.choose u * 2 ^ (n - u))) := by
        rw [show (2 : ℝ) ^ n = 2 ^ u * 2 ^ (n - u) by rw [← pow_add, Nat.add_sub_of_le hun]]
        ring

open Classical in
/-- **Arora–Barak, Lemma 13.2, for `k ≠ 1`** (Håstad's switching lemma; web draft 2007-01-08,
p. 236/252), from the counting form of the switching lemma. `card_filter_not_cnf_div_card_le`
combines it with the case `k = 1`. Let `f` be expressible as a `k`-DNF on
`n` variables and let `ρ` be a uniform element of `PartialAssignment.withFree (Fin n) (n - t)`:
a uniform set of `min t n` fixed positions with uniform values. For `t ≤ n`, the draft's setting,
this fixes exactly `t` variables; for `t > n` it fixes all `n`. Then the probability that the
restricted function `x ↦ f (ρ.fill x)` is not computed by a CNF with clauses of at most `s`
literals is at most `((n - t) k ^ 10 / n) ^ (s / 2)`. The draft assumes `s ≥ 2`; the bound holds
for every `s`. -/
private theorem card_filter_not_cnf_div_card_le_of_ne_one {n k s t : ℕ} (hk : k ≠ 1)
    {f : (Fin n → Bool) → Bool}
    (hf : ∃ F : DNF (Fin n), (∀ T ∈ F, T.length ≤ k) ∧ ∀ x, DNF.eval x F = f x) :
    (#{ρ ∈ PartialAssignment.withFree (Fin n) (n - t) |
        ¬ ∃ G : CNF (Fin n), (∀ c ∈ G, c.length ≤ s) ∧ ∀ x, CNF.eval x G = f (ρ.fill x)} : ℝ) /
      #(PartialAssignment.withFree (Fin n) (n - t)) ≤
    (((n - t : ℕ) : ℝ) * k ^ 10 / n) ^ ((s : ℝ) / 2) := by
  obtain ⟨F₀, hk₀, hF₀⟩ := hf
  set F := F₀.clean
  have hkF : ∀ T ∈ F, T.length ≤ k := fun T hT =>
    let ⟨T₀, h₀, h⟩ := List.mem_map.1 hT
    h ▸ (List.dedup_sublist T₀).length_le.trans (hk₀ T₀ (List.mem_filter.1 h₀).1)
  have hnd : ∀ T ∈ F, (T.map Prod.fst).Nodup := fun _ => DNF.nodup_map_fst_of_mem_clean
  set u := n - t
  set W := PartialAssignment.withFree (Fin n) u
  set B := {ρ ∈ W | ¬ ∃ G : CNF (Fin n), (∀ c ∈ G, c.length ≤ s) ∧
    ∀ x, CNF.eval x G = f (ρ.fill x)}
  -- a restriction leaving `F` with decision tree complexity at most `s` makes `f` an `s`-CNF
  have hsub : B ⊆ W.filter fun ρ => s ≤ complexity fun x => DNF.eval (ρ.fill x) F :=
    fun ρ hρ => mem_filter.2 ⟨(mem_filter.1 hρ).1, le_of_not_gt fun hlt =>
      let ⟨tr, htr, hd⟩ := exists_computes_depth_eq_complexity fun x => DNF.eval (ρ.fill x) F
      (mem_filter.1 hρ).2 ⟨tr.toCNF, fun c hc =>
        (length_le_depth_of_mem_toCNF hc).trans (by omega), fun x => by simp [htr x, F, hF₀]⟩⟩
  rcases lt_or_ge u s with hus | hsu
  · -- fewer than `s` free variables: the restricted function is always shallow
    rw [eq_empty_of_forall_notMem fun ρ hρ =>
        (mem_filter.1 (hsub hρ)).2.not_gt <| complexity_lt_of_forall_pathLength_lt fun x =>
          (pathLength_le_card_free hnd ρ x).trans_lt
            ((PartialAssignment.mem_withFree.1 (mem_filter.1 hρ).1).trans_lt hus),
      card_empty, Nat.cast_zero, zero_div]
    positivity
  have hun : u ≤ n := Nat.sub_le n t
  have hP1 : (#B : ℝ) / #W ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast card_le_card (filter_subset _ _)) (by positivity)
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simpa using hP1
  rcases le_or_gt 1 ((u : ℝ) * k ^ 10 / n) with h1 | h1
  · exact hP1.trans (Real.one_le_rpow h1 (by positivity))
  -- otherwise `u k ^ 10 < n`; bound `Pr ≤ r ^ s` via the switching lemma and `r ^ 2 ≤ u k ^ 10 / n`
  set r : ℝ := 8 * k * u / ((n - u : ℕ) + 1)
  refine le_trans (b := r ^ s) ?_ (pow_le_rpow_half (by positivity) ?_)
  · have hWpos : (0 : ℝ) < #W := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact Nat.cast_pos.2 (Nat.mul_pos (Nat.choose_pos hun) (by positivity))
    rw [div_le_iff₀ hWpos, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    norm_cast
    have hsw := Nat.mul_le_mul_right ((n - u + 1) ^ s) ((card_le_card hsub).trans
      (card_switching_le hkF hnd PartialAssignment.empty u s))
    have hch := Nat.mul_le_mul_right (2 ^ (n - u) * 2 ^ s * (4 * k) ^ s)
      (Nat.choose_sub_mul_pow_le hsu hun)
    rw [PartialAssignment.card_withFree, Fintype.card_fin,
      show 2 ^ (n - (u - s)) = 2 ^ (n - u) * 2 ^ s by
        rw [← pow_add, show n - u + s = n - (u - s) by omega]] at hsw
    rw [PartialAssignment.card_withFree, Fintype.card_fin,
      show 8 * k * u = 2 * (4 * k) * u by ring, mul_pow, mul_pow]
    ring_nf at hsw hch ⊢
    linarith
  · rw [div_lt_one (by cast_linarith)] at h1
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [r]
    rw [div_pow, div_le_div_iff₀ (by positivity) (by cast_linarith)]
    norm_cast at h1 ⊢
    have hk2 : 2 ≤ k := by omega
    have : 2 * u ≤ n := by nlinarith [Nat.pow_le_pow_left hk2 10]
    rw [show (8 * k * u) ^ 2 * n = k ^ 2 * u * (64 * n * u) by ring,
      show u * k ^ 10 * (n - u + 1) ^ 2 = k ^ 2 * u * (k ^ 8 * (n - u + 1) ^ 2) by ring]
    exact Nat.mul_le_mul_left _ (by
      nlinarith [Nat.pow_le_pow_left hk2 8, show n ≤ 2 * (n - u + 1) by omega])

open Classical in
/-- **Arora–Barak, Lemma 13.2** (Håstad's switching lemma; web draft 2007-01-08, p. 236/252). Let
`f` be expressible as a `k`-DNF on `n` variables and let `ρ` be a uniformly random restriction
fixing `t` variables, i.e. a uniform element of `PartialAssignment.withFree (Fin n) (n - t)`: a
uniform set of `t` positions with uniform values (all `n` positions when `t > n`). Then the
probability that the restricted function `x ↦ f (ρ.fill x)` is not computed by a CNF with clauses
of at most `s` literals is at most `((n - t) k ^ 10 / n) ^ (s / 2)`. The draft assumes `s ≥ 2`;
the bound holds for every `s`. -/
theorem card_filter_not_cnf_div_card_le {n k s t : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : ∃ F : DNF (Fin n), (∀ T ∈ F, T.length ≤ k) ∧ ∀ x, DNF.eval x F = f x) :
    (#{ρ ∈ PartialAssignment.withFree (Fin n) (n - t) |
        ¬ ∃ G : CNF (Fin n), (∀ c ∈ G, c.length ≤ s) ∧ ∀ x, CNF.eval x G = f (ρ.fill x)} : ℝ) /
      #(PartialAssignment.withFree (Fin n) (n - t)) ≤
    (((n - t : ℕ) : ℝ) * k ^ 10 / n) ^ ((s : ℝ) / 2) := by
  rcases eq_or_ne k 1 with rfl | hk
  · rw [Nat.cast_one, one_pow, mul_one]
    exact card_filter_not_cnf_div_card_le_of_length_le_one hf
  · exact card_filter_not_cnf_div_card_le_of_ne_one hk hf

end DNF

end Cslib.Logic.PL
