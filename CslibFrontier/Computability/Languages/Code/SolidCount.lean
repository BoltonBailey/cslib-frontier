/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An upper bound on the size of solid codes of fixed word length

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §11, Theorem 11.4, p. 590] write
`μ_solid(n)` for the maximal number of code words of a solid code in `Xⁿ`, where `|X| = r > 1`,
and state, citing Levenshtein ([77], [84] of the chapter),
`(1 - 1/n)^(n-1) rⁿ / n ≥ μ_solid(n) ≳ rⁿ ln r / (n r^(r/(r-1)))`.
This module proves the upper bound (`IsSolid.ncard_le_of_forall_length_eq`); the asymptotic
lower bound is not formalized. The chapter gives no proof. The counting argument below was
written for this formalization (neither [77] nor [84], *Maximum number of words in codes
without overlaps*, was consulted). It uses only overlap-freeness, so it is also stated for
overlap-free languages of words of length `n ≥ 1` (`IsOverlapFree.ncard_le_of_forall_length_eq`).

## Proof sketch

Let `C` be an overlap-free set of `M` words of length `n = k + 1` over an alphabet of size `r`,
and let `a L` be the number of words of length `L` with no infix in `C`. Overlap-freeness gives
the exact recurrence `a (m + k + 1) + M * a m = r * a (m + k)`: a word `x u` with `u` avoiding
`C` either avoids `C`, or is `c v` with `c ∈ C` and `v` avoiding `C`, and every such `c v` has
its tail avoiding `C`. With `b L = a L / r^L` and `p = M / rⁿ`, this is
`b (m + k + 1) = b (m + k) - p * b m` with `b ≥ 0` and `b 0 = 1`. If `p` exceeded
`max_{u ≥ 0} u^k (1 - u) = (k/(k+1))^k / (k+1)` by `ε > 0`, an eventual ratio bound
`b (L + 1) ≤ u * b L` with `0 ≤ u ≤ 1` would improve to `u - ε`, so after finitely many steps
the ratio would be negative, `b` would vanish from some point on, and then, by the recurrence,
everywhere, contradicting `b 0 = 1`.

## Main results

* `IsOverlapFree.ncard_le_of_forall_length_eq`: an overlap-free set of words of length `n ≥ 1`
  over an alphabet of size `r` has at most `(1 - 1/n)^(n-1) rⁿ / n` elements.
* `IsSolid.ncard_le_of_forall_length_eq`: the upper bound of Theorem 11.4,
  `μ_solid(n) ≤ (1 - 1/n)^(n-1) rⁿ / n`, for every `n` and every finite alphabet.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

variable {α : Type*} {C : Set (List α)}

private theorem AvoidsInfixes.of_infix {u v : List α} (hv : AvoidsInfixes C v) (huv : u <:+: v) :
    AvoidsInfixes C u :=
  fun e he h => hv e he (h.trans huv)

/-- A proper suffix `p` of a word `a ++ p` of an overlap-free language `C` of words longer than
`p`, followed by a word `v` with no infix in `C`, has no infix in `C`. -/
private theorem avoidsInfixes_append (hC : IsOverlapFree C) {n : ℕ}
    (hCn : ∀ w ∈ C, w.length = n) {a p v : List α} (ha : a ≠ []) (hd : a ++ p ∈ C)
    (hp : p.length < n) (hv : AvoidsInfixes C v) : AvoidsInfixes C (p ++ v) := by
  rintro e he ⟨s, t, hst⟩
  have hen := hCn e he
  rcases List.append_eq_append_iff.1 hst with ⟨a', rfl, -⟩ | ⟨c', hc', rfl⟩
  · simp only [List.length_append] at hp
    omega
  rcases List.append_eq_append_iff.1 hc' with ⟨a'', rfl, rfl⟩ | ⟨c'', -, rfl⟩
  · rcases eq_or_ne a'' [] with rfl | ha''
    · exact hv _ he (List.prefix_append _ _).isInfix
    rcases eq_or_ne c' [] with rfl | hc
    · simp only [List.append_nil, List.length_append] at hp hen
      omega
    exact hC (a ++ s) a'' c' (by simp [ha]) ha'' hc (by simpa using hd) he
  · exact hv _ he ⟨c'', t, by simp⟩

/-- The number of words of length `L` with no infix in `C`. -/
private noncomputable def avoidCount (C : Set (List α)) (L : ℕ) : ℕ :=
  {w : List α | w.length = L ∧ AvoidsInfixes C w}.ncard

private theorem finite_setOf_avoidsInfixes [Finite α] (C : Set (List α)) (L : ℕ) :
    {w : List α | w.length = L ∧ AvoidsInfixes C w}.Finite :=
  (List.finite_length_eq α L).subset fun _ h => h.1

/-- Levenshtein's recurrence for the number of words avoiding an overlap-free language of words of
length `k + 1`. -/
private theorem avoidCount_add [Finite α] (hC : IsOverlapFree C) {k : ℕ}
    (hCn : ∀ w ∈ C, w.length = k + 1) (m : ℕ) :
    avoidCount C (m + k + 1) + C.ncard * avoidCount C m =
      Nat.card α * avoidCount C (m + k) := by
  set S := {w : List α | w.length = m + k + 1 ∧ AvoidsInfixes C w.tail}
  have hfin := finite_setOf_avoidsInfixes (α := α) C
  have h1 : S = (fun x : α × List α => x.1 :: x.2) ''
      (Set.univ ×ˢ {u | u.length = m + k ∧ AvoidsInfixes C u}) := by
    ext (_ | ⟨x, u⟩) <;> simp [S]
  have h2 : S = {w | w.length = m + k + 1 ∧ AvoidsInfixes C w} ∪
      (fun x : List α × List α => x.1 ++ x.2) '' (C ×ˢ {v | v.length = m ∧ AvoidsInfixes C v}) := by
    ext w
    constructor
    · rintro ⟨hw, ht⟩
      by_cases ha : AvoidsInfixes C w
      · exact Or.inl ⟨hw, ha⟩
      simp only [AvoidsInfixes, not_forall, not_not] at ha
      obtain ⟨d, hd, hdw⟩ := ha
      obtain ⟨x, u, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
      rcases List.infix_cons_iff.1 hdw with ⟨t, hdt⟩ | hdu
      · obtain ⟨y, d', rfl⟩ := List.exists_cons_of_length_eq_add_one (hCn _ hd)
        have hu : u = d' ++ t := (List.cons.inj hdt).2.symm
        refine Or.inr ⟨(y :: d', t), ⟨hd, ?_, ht.of_infix ?_⟩, hdt⟩
        · have := hCn _ hd
          simp only [List.length_cons] at this hw
          simp only [hu, List.length_append] at hw
          simp only
          omega
        · rw [List.tail_cons, hu]
          exact (List.suffix_append _ _).isInfix
      · exact absurd hdu (ht d hd)
    · rintro (⟨hw, ha⟩ | ⟨⟨c, v⟩, ⟨hc, hv, hva⟩, rfl⟩)
      · exact ⟨hw, ha.of_infix (List.tail_suffix w).isInfix⟩
      obtain ⟨y, c', rfl⟩ := List.exists_cons_of_length_eq_add_one (hCn _ hc)
      refine ⟨?_, ?_⟩
      · have := hCn _ hc
        simp only [List.length_cons] at this
        simp only [List.cons_append, List.length_cons, List.length_append, hv]
        omega
      · simp only [List.cons_append, List.tail_cons]
        exact avoidsInfixes_append hC hCn (a := [y]) (List.cons_ne_nil _ _) hc
          (by have := hCn _ hc; simp only [List.length_cons] at this; omega) hva
  have hdisj : Disjoint {w : List α | w.length = m + k + 1 ∧ AvoidsInfixes C w}
      ((fun x : List α × List α => x.1 ++ x.2) ''
        (C ×ˢ {v | v.length = m ∧ AvoidsInfixes C v})) := by
    rw [Set.disjoint_left]
    rintro _ ⟨-, ha⟩ ⟨⟨c, v⟩, ⟨hc, -⟩, rfl⟩
    exact ha c hc (List.prefix_append c v).isInfix
  have hinj : Set.InjOn (fun x : List α × List α => x.1 ++ x.2)
      (C ×ˢ {v | v.length = m ∧ AvoidsInfixes C v}) := by
    rintro ⟨c₁, v₁⟩ ⟨hc₁, -⟩ ⟨c₂, v₂⟩ ⟨hc₂, -⟩ h
    obtain ⟨rfl, rfl⟩ := List.append_inj h (by rw [hCn _ hc₁, hCn _ hc₂])
    rfl
  have hCfin : C.Finite := (List.finite_length_eq α (k + 1)).subset hCn
  have e1 := congrArg Set.ncard h1
  have e2 := congrArg Set.ncard h2
  rw [Set.ncard_image_of_injective _ (fun x y h => Prod.ext (List.cons.inj h).1
    (List.cons.inj h).2), Set.ncard_prod, Set.ncard_univ] at e1
  rw [Set.ncard_union_eq hdisj (hfin _) ((hCfin.prod (hfin m)).image _), hinj.ncard_image,
    Set.ncard_prod] at e2
  exact e2.symm.trans e1

/-- `u^k (1 - u) ≤ (k / (k + 1))^k / (k + 1)` for `u ≥ 0`. -/
private theorem pow_mul_one_sub_le (k : ℕ) {u : ℝ} (hu₀ : 0 ≤ u) :
    u ^ k * (1 - u) ≤ (k / (k + 1) : ℝ) ^ k / (k + 1) := by
  rcases k with _ | j
  · norm_num
    linarith
  set q : ℝ := ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + 1) with hq
  have hk : (0 : ℝ) < (j + 1 : ℕ) + 1 := by positivity
  have hqk : q * ((j + 1 : ℕ) + 1) = (j + 1 : ℕ) := div_mul_cancel₀ _ hk.ne'
  have hq0 : 0 ≤ q := by positivity
  clear_value q
  have hb := pow_add_mul_le_add_pow hu₀ (b := q - u) (by linarith) (j + 1)
  rw [add_sub_cancel, Nat.add_sub_cancel] at hb
  rw [le_div_iff₀ hk]
  have hj : (0 : ℝ) ≤ u ^ j := by positivity
  push_cast at hb hqk ⊢
  have key : u ^ (j + 1) + (j + 1) * u ^ j * (q - u) - u ^ (j + 1) * (1 - u) * (j + 1 + 1) =
      u ^ j * (j + 1 + 1) * (u - q) ^ 2 := by
    linear_combination (-(u ^ j * (q - 2 * u))) * hqk
  nlinarith [mul_nonneg (mul_nonneg hj hk.le) (sq_nonneg (u - q))]

/-- A nonnegative sequence with `b 0 ≠ 0` and `b (m + k + 1) = b (m + k) - p * b m` for all `m`
has `p ≤ (k / (k + 1))^k / (k + 1)`. -/
private theorem le_of_recurrence {k : ℕ} {p : ℝ} {b : ℕ → ℝ} (hb : ∀ m, 0 ≤ b m)
    (h0 : b 0 ≠ 0) (hrec : ∀ m, b (m + k + 1) = b (m + k) - p * b m) :
    p ≤ (k / (k + 1) : ℝ) ^ k / (k + 1) := by
  have hb0 : 0 < b 0 := lt_of_le_of_ne (hb 0) (Ne.symm h0)
  by_contra! hp
  have hc0 : (0 : ℝ) ≤ (k / (k + 1) : ℝ) ^ k / (k + 1) := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 := hrec 0
    norm_num at hp h1
    nlinarith [hb 1]
  set ε := p - (k / (k + 1) : ℝ) ^ k / (k + 1) with hε
  have hε0 : 0 < ε := by linarith
  have hp0 : 0 < p := by linarith
  have step : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (∃ N, ∀ L ≥ N, b (L + 1) ≤ u * b L) →
      ∃ N, ∀ L ≥ N, b (L + 1) ≤ (u - ε) * b L := by
    rintro u hu₀ hu₁ ⟨N, hN⟩
    have iter : ∀ j, ∀ M ≥ N, b (M + j) ≤ u ^ j * b M := by
      intro j
      induction j with
      | zero => intro M _; simp
      | succ j ih =>
        intro M hM
        calc b (M + (j + 1)) ≤ u * b (M + j) := hN _ (le_trans hM (Nat.le_add_right _ _))
          _ ≤ u * (u ^ j * b M) := mul_le_mul_of_nonneg_left (ih M hM) hu₀
          _ = u ^ (j + 1) * b M := by ring
    refine ⟨N + k, fun L hL => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, L = m + k := ⟨L - k, by omega⟩
    have h1 := mul_le_mul_of_nonneg_left (iter k m (by omega)) (by linarith : 0 ≤ 1 - u + ε)
    have h2 := mul_le_mul_of_nonneg_right (pow_mul_one_sub_le k hu₀) (hb m)
    have h3 := mul_le_mul_of_nonneg_right (pow_le_one₀ hu₀ hu₁ (n := k)) (hb m)
    rw [hrec m]
    nlinarith
  have iterate : ∀ i : ℕ, (i : ℝ) * ε ≤ 1 → ∃ N, ∀ L ≥ N, b (L + 1) ≤ (1 - i * ε) * b L := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨k, fun L hL => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, L = m + k := ⟨L - k, by omega⟩
      rw [hrec m, Nat.cast_zero, zero_mul, sub_zero, one_mul]
      nlinarith [mul_nonneg hp0.le (hb m)]
    | succ i ih =>
      intro hi
      push_cast at hi
      have hi0 : (0 : ℝ) ≤ i * ε := by positivity
      obtain ⟨N, hN⟩ := step _ (by linarith) (by linarith) (ih (by linarith))
      exact ⟨N, fun L hL => by rw [Nat.cast_succ]; linarith [hN L hL]⟩
  set i : ℕ := ⌊ε⁻¹⌋₊
  have hi₁ : (i : ℝ) * ε ≤ 1 := by
    have := Nat.floor_le (inv_nonneg.2 hε0.le)
    rwa [← le_div_iff₀ hε0, one_div]
  have hi₂ : 1 < ((i : ℝ) + 1) * ε := by
    have := Nat.lt_floor_add_one ε⁻¹
    rwa [← div_lt_iff₀ hε0, one_div]
  have hi0 : (0 : ℝ) ≤ i * ε := by positivity
  obtain ⟨N, hN⟩ := step _ (by linarith) (by linarith) (iterate i hi₁)
  have hz : ∀ L ≥ N, b L = 0 := fun L hL => by
    have := hN L hL
    nlinarith [hb L, hb (L + 1)]
  have hdesc : ∀ j L, N ≤ L + j → b L = 0 := by
    intro j
    induction j with
    | zero => exact hz
    | succ j ih =>
      intro L hL
      by_cases h : N ≤ L + j
      · exact ih L h
      have := hrec L
      rw [ih (L + k) (by omega), ih (L + k + 1) (by omega)] at this
      nlinarith [hb L]
  exact h0 (hdesc N 0 (by omega))

/-- An overlap-free set of words of length `n ≥ 1` over an alphabet of size `r` has at most
`(1 - 1/n)^(n-1) rⁿ / n` elements. This is the step of the proof of the upper bound in
[JurgensenKonstantinidis1997, Theorem 11.4, p. 590] that uses only overlap-freeness; the chapter
gives no proof, and this argument was written for this formalization. -/
theorem IsOverlapFree.ncard_le_of_forall_length_eq [Fintype α] (hC : IsOverlapFree C) {n : ℕ}
    (hn : 0 < n) (hCn : ∀ w ∈ C, w.length = n) :
    (C.ncard : ℝ) ≤ (1 - 1 / n) ^ (n - 1) * Fintype.card α ^ n / n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hq : (1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = k / (k + 1) := by
    push_cast
    field_simp
    ring
  rw [hq, Nat.add_sub_cancel]
  push_cast
  rcases (C.ncard).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero]
    positivity
  obtain ⟨w, hw⟩ := (Set.ncard_pos ((List.finite_length_eq α (k + 1)).subset hCn)).1 h
  obtain ⟨x, -, -⟩ := List.exists_cons_of_length_eq_add_one (hCn w hw)
  have hr : (0 : ℝ) < Fintype.card α := by
    have : Nonempty α := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  have e : ∀ m, ((avoidCount C (m + k + 1) : ℕ) : ℝ) + C.ncard * avoidCount C m =
      Fintype.card α * avoidCount C (m + k) := fun m => by
    have := avoidCount_add hC hCn m
    rw [Nat.card_eq_fintype_card] at this
    exact_mod_cast this
  set r : ℝ := (Fintype.card α : ℝ)
  have hrec := le_of_recurrence (k := k) (p := C.ncard / r ^ (k + 1))
    (b := fun L => (avoidCount C L : ℝ) / r ^ L) (fun _ => by positivity) ?_ ?_
  · rw [div_le_iff₀ (by positivity)] at hrec
    calc (C.ncard : ℝ) ≤ _ := hrec
      _ = _ := by ring
  · simp only [pow_zero, div_one, ne_eq, Nat.cast_eq_zero]
    rw [avoidCount, Set.ncard_eq_zero (finite_setOf_avoidsInfixes C 0)]
    refine Set.ne_empty_iff_nonempty.2 ⟨[], rfl, fun v hv hvn => ?_⟩
    have := hCn v hv
    rw [List.eq_nil_of_infix_nil hvn] at this
    simp at this
  · intro m
    field_simp
    linear_combination (r ^ (m + k) * r ^ (m + k + 1)) * e m

/-- [JurgensenKonstantinidis1997, Theorem 11.4, p. 590], upper bound: a solid code of words of
length `n` over an alphabet of size `r` has at most `(1 - 1/n)^(n-1) rⁿ / n` words, that is,
`μ_solid(n) ≤ (1 - 1/n)^(n-1) rⁿ / n`. The source assumes `r > 1`; the bound holds for every
finite alphabet, and for `n = 0` (where `1 / 0 = 0` in Lean) it holds because a solid code does
not contain the empty word. -/
theorem IsSolid.ncard_le_of_forall_length_eq [Fintype α] (hC : IsSolid C) {n : ℕ}
    (hCn : ∀ w ∈ C, w.length = n) :
    (C.ncard : ℝ) ≤ (1 - 1 / n) ^ (n - 1) * Fintype.card α ^ n / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have : C = ∅ := Set.eq_empty_of_forall_notMem fun w hw =>
      hC.1 (List.eq_nil_of_length_eq_zero (hCn w hw) ▸ hw)
    simp [this]
  exact hC.2.2.ncard_le_of_forall_length_eq hn hCn

/-- Boundary witness: for `n = 1` the bound `(1 - 1/1)^0 r¹ / 1 = r` is attained; over `Bool`,
the two one-letter words form a solid code. -/
private example : IsSolid {w : List Bool | w.length = 1} ∧
    ({w : List Bool | w.length = 1}.ncard : ℝ) =
      (1 - 1 / (1 : ℕ)) ^ (1 - 1) * Fintype.card Bool ^ 1 / (1 : ℕ) := by
  refine ⟨⟨by simp, fun x hx y hy h => h.eq_of_length (hx.trans hy.symm),
    fun u₁ u₂ u₃ h₁ h₂ _ h _ => ?_⟩, ?_⟩
  · simp only [Set.mem_ofPred_eq, List.length_append] at h
    have := List.length_pos_of_ne_nil h₁
    have := List.length_pos_of_ne_nil h₂
    omega
  · have : {w : List Bool | w.length = 1} = {[false], [true]} := by
      ext w
      rcases w with _ | ⟨a, _ | _⟩
      · simp
      · cases a <;> simp
      · simp
    rw [this, Set.ncard_pair (by simp)]
    norm_num

end Cslib.Language
