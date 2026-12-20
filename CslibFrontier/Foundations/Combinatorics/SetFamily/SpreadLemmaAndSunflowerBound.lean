/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Foundations.Combinatorics.Sunflower.LowerBound
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-`Real` Sharpened Spread Lemma, ALWZ Robust Sunflowers, and Random Matchings

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` (`assert_not_exists Real`,
`assert_not_exists Complex`), pure-`Foundations` formalization over `ℚ` built atop the `C = 4`
Rao coding-fragmentation engine
(`CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep`) of:

1. **Spread-Lemma & Fractional Kahn–Kalai Corollaries** (after [Rao2020]; [ParkPham2024];
   [BellChueluechaWarnke2021]): single-pass `C = 10` compatibility bounds deduced directly from
   `rao_coverCost_le_min` and `rao_spread_miss_prob_le`, arbitrary-`(α, ε)` spread, canonical
   half-cost (`1 / 2`) fractional expectation-threshold bound at `20 * (Nat.log 2 w + 1) * q`, and
   unit-cost (`< 1`) corollary at `10 * (Nat.log 2 w + 1) * q` (after
   [FrankstonKahnNarayananPark2021]; [KahnKalai2007]; [Talagrand2010Small]).
2. **ALWZ `(α, β)`-Robust Sunflowers, `≤ 18 r (⌊log₂ w⌋ + 1)` Bound & Random Matchings**
   (after [AlweissLovettWuZhang2021], Def. 1.7, Lem. 1.8, Thm. 1.9, Def. 1.10): exact-kernel
   robust-to-classical bridge, `(α, β)`-robust sunflower existence, tight `graphFamily` product
   lower bound up to `β ≤ (1 - α) ^ m`, `18 r (⌊log₂ w⌋ + 1)` bound beating `sunflowerBound`, and
   `G(n, n, p)` perfect-matching threshold `30 * (Nat.log 2 n + 1) / n`.

## Main definitions

* `Cslib.SetFamily.IsRobustSunflower`: exact-kernel `(α, β)`-robust sunflower with core
  `K = ⋂_{A ∈ S} A`.
* `Cslib.SetFamily.ratSunflowerBase`: sharpened integer sunflower base
  `10 * ((50 * (r - 1)) / 29 + 1) * (Nat.log 2 w + 1)`.
* `Cslib.SetFamily.bipartitePerfectMatchings`: family of all `n!` perfect matchings in `K_{n, n}`.

## Main results

* `Cslib.SetFamily.rat_coverCost_sub_le_ratBernProb`: single-pass `C = 10` coding-fragmentation
  threshold theorem (deduced from `rao_coverCost_le_min`).
* `Cslib.SetFamily.ratBernProb_ge_of_isRatFracSpread`: single-pass `C = 10` fractional spread lemma
  (`hit ≥ 29 / 50`, deduced from `rao_ratBernProb_ge_of_isRatFracSpread`).
* `Cslib.SetFamily.rat_spread_lemma`: two-parameter `(α, ε)`-spread lemma (deduced from
  `rao_spread_miss_prob_le`).
* `Cslib.SetFamily.rat_fractional_kahnKalai`: canonical half-cost (`1 / 2`) fractional
  expectation-threshold corollary at `min 1 (20 * (Nat.log 2 w + 1) * q)`.
* `Cslib.SetFamily.rat_unitCost_fractional_kahnKalai`: unit-cost (`< 1`) fractional
  expectation-threshold corollary at `min 1 (10 * (Nat.log 2 w + 1) * q)`.
* `Cslib.SetFamily.IsRobustSunflower.exists_isSunflower`: robust-to-classical sunflower bridge.
* `Cslib.SetFamily.exists_isRobustSunflower_of_pow_lt`: ALWZ `(α, β)`-robust sunflower theorem.
* `Cslib.SetFamily.ratBernProb_graphFamily`: exact product law `(1 - (1 - α) ^ m) ^ w` on
  `Cslib.Sunflower.graphFamily (Fin w) (Fin m)`.
* `Cslib.SetFamily.not_exists_isRobustSunflower_graphFamily`: tight `m ^ w` robust-sunflower-free
  product lower bound on `Cslib.Sunflower.graphFamily` whenever `β ≤ (1 - α) ^ m`.
* `Cslib.SetFamily.ratSunflowerBase_le_eighteen_mul`: linear upper bound
  `ratSunflowerBase r w ≤ 18 * r * (Nat.log 2 w + 1)`.
* `Cslib.SetFamily.containsSunflower_of_ratSunflowerBase_pow_lt`: sharpened
  `≤ (18 r (⌊log₂ w⌋ + 1)) ^ w` sunflower theorem.
* `Cslib.SetFamily.mul_pow_ratSunflowerBase_lt_sunflowerBound_eventually`: exponential improvement
  over Erdős–Rado `Cslib.sunflowerBound`.
* `Cslib.SetFamily.isRatSpread_bipartitePerfectMatchings`: Stirling-free rational
  `(n / 3)`-spreadness of `bipartitePerfectMatchings n`.
* `Cslib.SetFamily.ratBernProb_bipartitePerfectMatchings_ge`: `G(n, n, p)` perfect-matching
  threshold at `min 1 (30 * (⌊log₂ n⌋ + 1) / n)`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.SetFamily

open Finset

/-! ### 1. `C = 10` Spread-Lemma & Fractional Kahn–Kalai Corollaries (via `RaoEncodingStep`) -/

private theorem ratBernProb_four_le_ten {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (w : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    ratBernProb (min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) ≤
      ratBernProb (min 1 (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) :=
  ratBernProb_mono_p (upperClosure_upper H) (le_min zero_le_one (by positivity))
    (min_le_min_left 1 (by nlinarith [Nat.cast_nonneg (α := ℚ) (Nat.log 2 w + 1)]))
    (min_le_left _ _)

/-- **Single-Pass `C = 10` Coding-Fragmentation Threshold Theorem:** if every integral cover `G`
of a `w`-bounded family `H` satisfies `c ≤ ∑ T ∈ G, q ^ #T` (`0 ≤ q`), then
`c - 21 / 50 ≤ ratBernProb (min 1 (10 * (Nat.log 2 w + 1) * q)) (upperClosure H)`. -/
theorem rat_coverCost_sub_le_ratBernProb {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q c : ℚ} (hq : 0 ≤ q)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, q ^ T.card) :
    c - 21 / 50 ≤
      ratBernProb (min 1 (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  have hle1 := ratBernProb_le_one (p := min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q))
    (le_min zero_le_one (by positivity)) (min_le_left _ _) (upperClosure H)
  linarith [rao_coverCost_le_min hw hq hcov, ratBernProb_four_le_ten H w hq]

/-- **Single-Pass `C = 10` Fractional Spread Lemma (`hit ≥ 29 / 50 > 1 / 2`).** -/
theorem ratBernProb_ge_of_isRatFracSpread {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : ℚ} (hq : 0 ≤ q)
    (hsp : IsRatFracSpread q H) :
    (29 / 50 : ℚ) ≤
      ratBernProb (min 1 (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  linarith [rao_ratBernProb_ge_of_isRatFracSpread hw hq hsp, ratBernProb_four_le_ten H w hq]

/-- **Two-Parameter `(α, ε)`-Spread Lemma** (after [AlweissLovettWuZhang2021], Thm. 1.9,
[Rao2020], [FrankstonKahnNarayananPark2021], [BellChueluechaWarnke2021], and [ParkPham2024]:
`log log`-free `C = 10` bound). -/
theorem rat_spread_lemma {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ} {F : Finset (Finset X)}
    (hne : F.Nonempty) (hw : ∀ S ∈ F, S.card ≤ w) {α ε κ : ℚ}
    (hα1 : α ≤ 1) (hε0 : 0 < ε) (hκ : 0 < κ)
    (hsp : IsRatSpread κ F)
    (hthresh : ((10 * max 1 (Nat.clog 2 ⌈ε⁻¹⌉₊) * (Nat.log 2 w + 1) : ℕ) : ℚ) ≤ α * κ) :
    1 - ε < ratBernProb α (upperClosure F) := by
  set t : ℕ := max 1 (Nat.clog 2 ⌈ε⁻¹⌉₊)
  have hthresh4 : ((4 * t * (Nat.log 2 w + 1) : ℕ) : ℚ) ≤ α * κ :=
    (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))).trans hthresh
  have hmiss := rao_spread_miss_prob_le hne hw hα1 hκ hsp hthresh4
  have hpow2 : (1 / 5 : ℚ) ^ t < (1 / 2 : ℚ) ^ t :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have h2t : (⌈ε⁻¹⌉₊ : ℚ) ≤ (2 : ℚ) ^ t := by
    exact_mod_cast (Nat.le_pow_clog (by omega : 1 < 2) ⌈ε⁻¹⌉₊).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have h2t_inv : (1 / 2 : ℚ) ^ t ≤ ε := by
    rw [one_div, inv_pow, ← inv_inv ε]
    exact (inv_le_inv₀ (by positivity) (inv_pos.2 hε0)).2 ((Nat.le_ceil ε⁻¹).trans h2t)
  linarith

private theorem hasRatFracCoverLe_of_integralCover {X : Type*} [Fintype X]
    {q : ℚ} {G H : Finset (Finset X)} (hG : ∀ S ∈ H, ∃ T ∈ G, T ⊆ S) :
    HasRatFracCoverLe q (∑ T ∈ G, q ^ T.card) H := by
  classical
  refine ⟨fun T => if T ∈ G then 1 else 0, fun T => by
    dsimp only
    split_ifs <;> norm_num, fun S hS => ?_, ?_⟩
  · obtain ⟨T₀, hT₀G, hT₀S⟩ := hG S hS
    exact (by simp only [hT₀G, ↓reduceIte, le_refl] : (1 : ℚ) ≤ _).trans
      (single_le_sum (f := fun T : Finset X => if T ∈ G then (1 : ℚ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (mem_powerset.2 hT₀S))
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, le_refl]

/-- **Fractional Expectation-Threshold Corollary (`20 (⌊log₂ w⌋ + 1) q`)**
(after [FrankstonKahnNarayananPark2021], Thm. 1.1; [KahnKalai2007]; [Talagrand2010Small];
[ParkPham2024]): if `H` is `w`-bounded and admits no rational fractional `q`-cover of total weight
at most `1 / 2` (`¬ HasRatFracCoverLe q (1 / 2) H`, matching the canonical half-cost definition of
`q_f(H)` and `Cslib.Threshold.IsSmall`), then
`1 / 2 < ratBernProb (min 1 (20 * (Nat.log 2 w + 1) * q)) (upperClosure H)`. -/
theorem rat_fractional_kahnKalai {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : ℚ} (hq : 0 ≤ q)
    (hnocov : ¬ HasRatFracCoverLe q (1 / 2) H) :
    (1 / 2 : ℚ) <
      ratBernProb (min 1 (20 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  have hcov2 : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      (1 : ℚ) ≤ ∑ T ∈ G, (2 * q) ^ T.card := fun G hG => by
    by_cases hemp : (∅ : Finset X) ∈ G
    · exact (by simp only [card_empty, pow_zero, le_refl] :
          (1 : ℚ) ≤ (2 * q) ^ (∅ : Finset X).card).trans
        (single_le_sum (f := fun T : Finset X => (2 * q) ^ T.card)
          (fun _ _ => pow_nonneg (by linarith) _) hemp)
    · have hgt : (1 / 2 : ℚ) < ∑ T ∈ G, q ^ T.card := by
        by_contra hle
        obtain ⟨g, hg0, hgcov, hgwt⟩ := hasRatFracCoverLe_of_integralCover (q := q) hG
        exact hnocov ⟨g, hg0, hgcov, hgwt.trans (le_of_not_gt hle)⟩
      have h2le : 2 * ∑ T ∈ G, q ^ T.card ≤ ∑ T ∈ G, (2 * q) ^ T.card := by
        rw [mul_sum]
        refine sum_le_sum fun T hT => ?_
        have hTpos : 1 ≤ T.card := card_pos.2 (ne_empty_iff_nonempty.1 fun h => hemp (h ▸ hT))
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hTpos)
          (pow_nonneg hq _)
      linarith
  have hmain := rat_coverCost_sub_le_ratBernProb hw (by linarith : 0 ≤ 2 * q) hcov2
  rw [show 10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * (2 * q) =
    20 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q by ring] at hmain
  linarith

/-- **Unit-Cost (`< 1`) Fractional Expectation-Threshold Corollary (`10 (⌊log₂ w⌋ + 1) q`)**:
if `H` is `w`-bounded and admits no rational fractional `q`-cover of total weight strictly below
`1`, then `1 / 2 < ratBernProb (min 1 (10 * (Nat.log 2 w + 1) * q)) (upperClosure H)`. -/
theorem rat_unitCost_fractional_kahnKalai {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : ℚ} (hq : 0 ≤ q)
    (hnocov : ∀ c : ℚ, c < 1 → ¬ HasRatFracCoverLe q c H) :
    (1 / 2 : ℚ) <
      ratBernProb (min 1 (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  have hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      (1 : ℚ) ≤ ∑ T ∈ G, q ^ T.card := fun G hG => by
    by_contra hlt
    exact hnocov _ (lt_of_not_ge hlt) (hasRatFracCoverLe_of_integralCover hG)
  linarith [rat_coverCost_sub_le_ratBernProb hw hq hcov]

/-! ### 3. ALWZ `(α, β)`-Robust Sunflowers, `≤ 18 r` Bound, and `G(n, n, p)` Matchings -/

/-- `(α, β)`-robust sunflower with core `K` ([AlweissLovettWuZhang2021], Def. 1.7): `S` is
nonempty, `K` is the exact intersection `⋂_{A ∈ S} A` (`∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A`), `K ∉ S`,
and a random `α`-biased subset contains a petal `A \ K` with probability `> 1 - β`. -/
@[expose] def IsRobustSunflower {X : Type*} [Fintype X] [DecidableEq X] (α β : ℚ)
    (S : Finset (Finset X)) (K : Finset X) : Prop :=
  S.Nonempty ∧ (∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) ∧ K ∉ S ∧
    1 - β < ratBernProb α (upperClosure (S.image (· \ K)))

private theorem card_colorings_fiber {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} (hm : 1 ≤ m)
    (j : Fin m) (W : Finset X) :
    (((Finset.univ : Finset (X → Fin m)).filter
      (fun c => Finset.univ.filter (fun x => c x = j) = W)).card : ℚ) =
    (m : ℚ) ^ Fintype.card X * ratBernWt (m : ℚ)⁻¹ W := by
  classical
  have hbij : ((Finset.univ : Finset (X → Fin m)).filter
      (fun c => Finset.univ.filter (fun x => c x = j) = W)).card =
      (Finset.univ : Finset ({x : X // x ∉ W} → {k : Fin m // k ≠ j})).card := by
    refine card_bij (fun c hc x => ⟨c x.val, fun h => x.property <|
      (mem_filter.1 hc).2.symm ▸
        (mem_filter.2 ⟨mem_univ _, h⟩ : x.val ∈ Finset.univ.filter fun y => c y = j)⟩)
      (fun _ _ => mem_univ _) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      funext x
      by_cases hxW : x ∈ W
      · exact (mem_filter.1 ((mem_filter.1 hc₁).2.symm ▸ hxW)).2.trans
          (mem_filter.1 ((mem_filter.1 hc₂).2.symm ▸ hxW)).2.symm
      · exact congrArg Subtype.val (congrFun heq ⟨x, hxW⟩)
    · intro g _
      refine ⟨fun x => if hx : x ∈ W then j else (g ⟨x, hx⟩).val,
        mem_filter.2 ⟨mem_univ _, ?_⟩, funext fun x => Subtype.ext (dite_eq_right x.property)⟩
      ext x
      simp only [mem_filter, mem_univ, true_and]
      by_cases hxW : x ∈ W
      · simp only [hxW, ↓reduceDIte]
      · simp only [hxW, ↓reduceDIte, (g ⟨x, hxW⟩).property]
  have hcard_nat : ((Finset.univ : Finset (X → Fin m)).filter
      (fun c => Finset.univ.filter (fun x => c x = j) = W)).card =
      (m - 1) ^ (Fintype.card X - W.card) := by
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_unique]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hcard_nat, Nat.cast_pow, Nat.cast_sub hm, Nat.cast_one]
  calc ((m : ℚ) - 1) ^ (Fintype.card X - W.card)
    _ = ((m : ℚ) * (m : ℚ)⁻¹) ^ W.card *
          ((m : ℚ) * (1 - (m : ℚ)⁻¹)) ^ (Fintype.card X - W.card) := by
        rw [mul_inv_cancel₀ hm0, one_pow, one_mul, mul_sub, mul_one, mul_inv_cancel₀ hm0]
    _ = (m : ℚ) ^ Fintype.card X * ratBernWt (m : ℚ)⁻¹ W := by
        rw [mul_pow, mul_pow, ratBernWt,
          show (m : ℚ) ^ Fintype.card X = (m : ℚ) ^ W.card * (m : ℚ) ^ (Fintype.card X - W.card) by
            rw [← pow_add, Nat.add_sub_of_le (card_le_univ W)]]
        ring

/-- **Robust-to-Classical Sunflower Bridge** (after [AlweissLovettWuZhang2021], Lem. 1.8,
generalized from `m = r, β = 1 / r` to arbitrary `m ≥ 1` with `r - 1 ≤ m (1 - β)`). -/
theorem IsRobustSunflower.exists_isSunflower {X : Type*} [Fintype X] [DecidableEq X] {r m : ℕ}
    (hm : 1 ≤ m) {β : ℚ} {S : Finset (Finset X)} {K : Finset X}
    (hrob : IsRobustSunflower (m : ℚ)⁻¹ β S K) (hrm : ((r - 1 : ℕ) : ℚ) ≤ (m : ℚ) * (1 - β)) :
    ∃ T ⊆ S, T.card = r ∧ Cslib.IsSunflower T K := by
  classical
  rcases r with _ | r'
  · exact ⟨∅, empty_subset _, card_empty, fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _)⟩
  · obtain ⟨_, hKiff, hKnot, hprob⟩ := hrob
    have hKsub : ∀ A ∈ S, K ⊆ A := fun A hA x hx => (hKiff x).1 hx A hA
    set U : Finset (Finset X) := upperClosure (S.image (· \ K))
    let colorClass (c : X → Fin m) (j : Fin m) : Finset X := Finset.univ.filter fun x => c x = j
    have htot : (∑ c : X → Fin m,
          (((Finset.univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card : ℚ)) =
        (m : ℚ) ^ Fintype.card X * ((m : ℚ) * ratBernProb (m : ℚ)⁻¹ U) := by
      have hlayer (j : Fin m) :
          (((univ : Finset (X → Fin m)).filter (fun c => colorClass c j ∈ U)).card : ℚ) =
            (m : ℚ) ^ Fintype.card X * ratBernProb (m : ℚ)⁻¹ U := by
        rw [card_eq_sum_card_fiberwise (f := fun c => colorClass c j) (t := U)
            (s := univ.filter fun c => colorClass c j ∈ U) fun _ hc => (mem_filter.1 hc).2,
          Nat.cast_sum, ratBernProb, mul_sum]
        refine sum_congr rfl fun W hW => ?_
        rw [show ((univ.filter fun c => colorClass c j ∈ U).filter fun c => colorClass c j = W) =
            univ.filter fun c => colorClass c j = W by
          ext c
          simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
          rintro rfl
          exact hW]
        exact card_colorings_fiber hm j W
      calc ∑ c : X → Fin m,
            (((univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card : ℚ)
        _ = ∑ j : Fin m,
            (((univ : Finset (X → Fin m)).filter (fun c => colorClass c j ∈ U)).card : ℚ) := by
            simp only [card_filter, Nat.cast_sum]
            exact sum_comm
        _ = ∑ _j : Fin m, (m : ℚ) ^ Fintype.card X * ratBernProb (m : ℚ)⁻¹ U :=
            sum_congr rfl fun j _ => hlayer j
        _ = _ := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 (by omega)
    have hlt_sum : ∑ _c : X → Fin m, (r' : ℚ) <
        ∑ c : X → Fin m,
          (((univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card : ℚ) := by
      rw [htot, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow]
      exact mul_lt_mul_of_pos_left
        ((by simpa only [Nat.add_sub_cancel] using hrm : (r' : ℚ) ≤ _).trans_lt
          (mul_lt_mul_of_pos_left hprob hmpos))
        (pow_pos hmpos _)
    obtain ⟨c, -, hc⟩ := exists_lt_of_sum_lt hlt_sum
    obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (Nat.cast_lt.1 hc))
    have hpick : ∀ j ∈ J, ∃ A ∈ S, A \ K ⊆ colorClass c j := fun j hj => by
      obtain ⟨B, hBP, hBsub⟩ := (mem_filter.1 (mem_filter.1 (hJsub hj)).2).2
      obtain ⟨A, hAS, rfl⟩ := mem_image.1 hBP
      exact ⟨A, hAS, hBsub⟩
    choose A hAS hAsub using hpick
    have hdisj_pet : ∀ j₁ j₂ : {j // j ∈ J}, j₁ ≠ j₂ →
        Disjoint (A j₁.val j₁.property \ K) (A j₂.val j₂.property \ K) := fun j₁ j₂ hne =>
      disjoint_left.2 fun x hx₁ hx₂ => hne <| Subtype.ext <|
        (mem_filter.1 (hAsub _ _ hx₁)).2.symm.trans (mem_filter.1 (hAsub _ _ hx₂)).2
    have hinj : Set.InjOn (fun j : {j // j ∈ J} => A j.val j.property) J.attach :=
      fun j₁ _ j₂ _ heq => by
      dsimp only at heq
      by_contra hne
      have hd := hdisj_pet j₁ j₂ hne
      rw [heq] at hd
      exact hKnot (Subset.antisymm (sdiff_eq_empty_iff_subset.1 (disjoint_self.1 hd))
        (hKsub _ (hAS j₂.val j₂.property)) ▸ hAS j₂.val j₂.property)
    refine ⟨J.attach.image fun j => A j.val j.property,
      forall_mem_image.2 fun j _ => hAS j.val j.property,
      by rw [card_image_of_injOn hinj, card_attach, hJcard],
      forall_mem_image.2 fun j _ => hKsub _ (hAS j.val j.property), ?_⟩
    intro B₁ hB₁ B₂ hB₂ hBne
    obtain ⟨j₁, -, rfl⟩ := mem_image.1 hB₁
    obtain ⟨j₂, -, rfl⟩ := mem_image.1 hB₂
    have hd := hdisj_pet j₁ j₂ fun h => hBne (by rw [h])
    ext x
    simp only [mem_inter]
    exact ⟨fun ⟨hx₁, hx₂⟩ => by_contra fun hxK =>
        disjoint_left.1 hd (mem_sdiff.2 ⟨hx₁, hxK⟩) (mem_sdiff.2 ⟨hx₂, hxK⟩),
      fun hxK => ⟨hKsub _ (hAS j₁.val j₁.property) hxK, hKsub _ (hAS j₂.val j₂.property) hxK⟩⟩

private theorem exists_maximal_spread_link {X : Type*} [Finite X] [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w) {κ : ℚ} (hκ : 1 < κ)
    (hlarge : κ ^ w < (F.card : ℚ)) :
    ∃ K : Finset X, let S := F.filter (K ⊆ ·)
      S.Nonempty ∧ (∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) ∧ K ∉ S ∧
        (∀ B ∈ S.image (· \ K), B.card ≤ w) ∧ IsRatSpread κ (S.image (· \ K)) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  let Φ (K : Finset X) : ℚ := κ ^ K.card * ((F.filter (K ⊆ ·)).card : ℚ)
  obtain ⟨K, -, hKmax⟩ := exists_max_image (Finset.univ : Finset (Finset X)) Φ ⟨∅, mem_univ _⟩
  have hΦ_gt : κ ^ w < Φ K :=
    (by simpa only [Φ, card_empty, pow_zero, one_mul, empty_subset, filter_true] using hlarge :
      κ ^ w < Φ ∅).trans_le (hKmax ∅ (mem_univ _))
  set S : Finset (Finset X) := F.filter (K ⊆ ·)
  have hΦ_pos : 0 < Φ K := (pow_pos hκ0 w).trans hΦ_gt
  have hSne : S.Nonempty := ne_empty_iff_nonempty.1 fun h => by
    have hΦ0 : Φ K = 0 := by simp only [Φ, S, h, card_empty, Nat.cast_zero, mul_zero]
    linarith
  have hKiff : ∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A := fun x =>
    ⟨fun hx A hA => (mem_filter.1 hA).2 hx, fun hall => by
      by_contra hxK
      have hflt_eq : F.filter (insert x K ⊆ ·) = S := by
        ext A
        simp only [S, mem_filter, insert_subset_iff]
        exact ⟨fun ⟨hAF, _, hKA⟩ => ⟨hAF, hKA⟩,
          fun ⟨hAF, hKA⟩ => ⟨hAF, hall A (mem_filter.2 ⟨hAF, hKA⟩), hKA⟩⟩
      have hΦ_ins : Φ (insert x K) = κ * Φ K := by
        simp only [Φ, hflt_eq, S, card_insert_of_notMem hxK, pow_succ']
        ring
      nlinarith [hKmax (insert x K) (mem_univ _)]⟩
  have hKnot : K ∉ S := fun hK => by
    have hKeq : K.card = w := hunif K (mem_filter.1 hK).1
    have hSle1 : S.card ≤ 1 := card_le_one.2 fun A hA B hB =>
      (eq_of_subset_of_card_le (mem_filter.1 hA).2
        (by rw [hunif A (mem_filter.1 hA).1, hKeq])).symm.trans
        (eq_of_subset_of_card_le (mem_filter.1 hB).2 (by rw [hunif B (mem_filter.1 hB).1, hKeq]))
    have h1 : (S.card : ℚ) ≤ 1 := by exact_mod_cast hSle1
    have hΦK : Φ K = κ ^ w * (S.card : ℚ) := by simp only [Φ, S, hKeq]
    nlinarith [pow_pos hκ0 w]
  have hinj : Set.InjOn (· \ K) S := fun A hA B hB heq => by
    dsimp only at heq
    rw [← sdiff_union_of_subset (mem_filter.1 hA).2,
      ← sdiff_union_of_subset (mem_filter.1 hB).2, heq]
  refine ⟨K, hSne, hKiff, hKnot, fun B hB => ?_, fun T => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    exact (card_le_card sdiff_subset).trans_eq (hunif A (mem_filter.1 hA).1)
  · rw [card_image_of_injOn hinj]
    by_cases hdisj : Disjoint T K
    · have hflt_sub : (S.image (· \ K)).filter (T ⊆ ·) ⊆ (F.filter (K ∪ T ⊆ ·)).image (· \ K) := by
        intro B hB
        obtain ⟨hBim, hTB⟩ := mem_filter.1 hB
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hBim
        exact mem_image.2 ⟨A, mem_filter.2 ⟨(mem_filter.1 hA).1,
          union_subset (mem_filter.1 hA).2 (hTB.trans sdiff_subset)⟩, rfl⟩
      have hflt_le : ((S.image (· \ K)).filter (T ⊆ ·)).card ≤ (F.filter (K ∪ T ⊆ ·)).card :=
        (card_le_card hflt_sub).trans card_image_le
      have hmul : κ ^ K.card * (κ ^ T.card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ)) ≤
          κ ^ K.card * (S.card : ℚ) := by
        have hmax := hKmax (K ∪ T) (mem_univ _)
        simp only [Φ, card_union_of_disjoint hdisj.symm, pow_add] at hmax
        rwa [mul_assoc] at hmax
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hflt_le) (pow_nonneg hκ0.le _)).trans
        (le_of_mul_le_mul_left hmul (pow_pos hκ0 K.card))
    · have hemp : (S.image (· \ K)).filter (T ⊆ ·) = ∅ :=
        filter_eq_empty_iff.2 fun B hB hTB => by
          obtain ⟨A, -, rfl⟩ := mem_image.1 hB
          exact hdisj (disjoint_sdiff_self_left.mono_left hTB)
      rw [hemp, card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _

/-- **ALWZ `(α, β)`-Robust Sunflower Theorem** (after [AlweissLovettWuZhang2021], Thm. 1.9,
sharpened to a `log log`-free `C = 10` base via [FrankstonKahnNarayananPark2021],
[BellChueluechaWarnke2021], and [ParkPham2024]). -/
theorem exists_isRobustSunflower_of_pow_lt {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w) {α β : ℚ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hlarge : (((10 * max 1 (Nat.clog 2 ⌈β⁻¹⌉₊) * (Nat.log 2 w + 1) : ℕ) : ℚ) / α) ^ w <
      (F.card : ℚ)) :
    ∃ S ⊆ F, ∃ K : Finset X, IsRobustSunflower α β S K := by
  set M : ℕ := 10 * max 1 (Nat.clog 2 ⌈β⁻¹⌉₊) * (Nat.log 2 w + 1)
  have hMgt : (1 : ℚ) < (M : ℚ) := by
    have h1 : 1 ≤ max 1 (Nat.clog 2 ⌈β⁻¹⌉₊) := le_max_left _ _
    have h2 : 1 ≤ Nat.log 2 w + 1 := Nat.succ_pos _
    have hM : 1 < M := by
      dsimp only [M]
      nlinarith
    exact_mod_cast hM
  have hκ1 : 1 < (M : ℚ) / α := (one_lt_div hα0).2 (hα1.trans_lt hMgt)
  obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ := exists_maximal_spread_link hunif hκ1 hlarge
  refine ⟨F.filter (K ⊆ ·), filter_subset _ F, K, hSne, hKiff, hKnot, ?_⟩
  exact rat_spread_lemma (hSne.image (· \ K)) hbw hα1 hβ0 (zero_lt_one.trans hκ1) hsp
    (by rw [mul_div_cancel₀ _ hα0.ne'])

/-- Exact product law `(1 - (1 - α) ^ m) ^ w` on `Cslib.Sunflower.graphFamily (Fin w) (Fin m)`. -/
theorem ratBernProb_graphFamily (w m : ℕ) (α : ℚ) :
    ratBernProb α (upperClosure (Cslib.Sunflower.graphFamily (Fin w) (Fin m))) =
      (1 - (1 - α) ^ m) ^ w := by
  classical
  set U := upperClosure (Cslib.Sunflower.graphFamily (Fin w) (Fin m))
  let row (W : Finset (Fin w × Fin m)) (i : Fin w) : Finset (Fin m) :=
    Finset.univ.filter fun j => (i, j) ∈ W
  let nonEmptyRows : Finset (Finset (Fin m)) := Finset.univ.erase ∅
  have hrow_card (W : Finset (Fin w × Fin m)) : W.card = ∑ i : Fin w, (row W i).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun i _ => ?_
    rw [show W.filter (fun p => p.1 = i) = (row W i).image (i, ·) by
      ext ⟨i', j⟩
      simp only [row, mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨h, h'⟩ => ⟨j, h' ▸ h, h'.symm, rfl⟩,
        fun ⟨_, h, h₁, h₂⟩ => ⟨h₁ ▸ h₂ ▸ h, h₁.symm⟩⟩]
    exact card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  have hrow_rem (W : Finset (Fin w × Fin m)) :
      Fintype.card (Fin w × Fin m) - W.card = ∑ i : Fin w, (m - (row W i).card) := by
    have hadd : ∑ i : Fin w, (m - (row W i).card) + ∑ i : Fin w, (row W i).card =
        Fintype.card (Fin w × Fin m) := by
      rw [← sum_add_distrib,
        sum_congr rfl fun i _ =>
          Nat.sub_add_cancel ((card_le_univ _).trans_eq (Fintype.card_fin m)),
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    rw [hrow_card W]
    omega
  have hmemU (W : Finset (Fin w × Fin m)) : W ∈ U ↔ ∀ i : Fin w, row W i ∈ nonEmptyRows := by
    simp only [U, upperClosure, mem_filter, mem_univ, true_and, nonEmptyRows, mem_erase, and_true]
    refine ⟨fun ⟨S, hS, hSW⟩ i => ?_, fun hall => ?_⟩
    · obtain ⟨f, rfl⟩ := Cslib.Sunflower.mem_graphFamily.1 hS
      exact ne_empty_iff_nonempty.2
        ⟨f i, mem_filter.2 ⟨mem_univ _, hSW (Cslib.Sunflower.mem_functionGraph.2 rfl)⟩⟩
    · choose f hf using fun i => ne_empty_iff_nonempty.1 (hall i)
      refine ⟨Cslib.Sunflower.functionGraph f, Cslib.Sunflower.mem_graphFamily.2 ⟨f, rfl⟩,
        fun ⟨i, j⟩ hx => ?_⟩
      have hfx : f i = j := Cslib.Sunflower.mem_functionGraph.1 hx
      rw [← hfx]
      exact (mem_filter.1 (hf i)).2
  have hbij : ratBernProb α U =
      ∑ R ∈ Fintype.piFinset (fun _ : Fin w => nonEmptyRows), ∏ i : Fin w, ratBernWt α (R i) := by
    rw [ratBernProb]
    refine sum_bij (fun W _ => row W) (fun W hW => Fintype.mem_piFinset.2 ((hmemU W).1 hW))
      (fun W₁ _ W₂ _ heq => by
        ext ⟨i, j⟩
        simpa only [row, mem_filter, mem_univ, true_and] using Finset.ext_iff.1 (congrFun heq i) j)
      (fun R hR => by
        let W : Finset (Fin w × Fin m) := Finset.univ.filter fun p => p.2 ∈ R p.1
        have hrowW : row W = R := funext fun i => by
          ext j
          simp only [row, W, mem_filter, mem_univ, true_and]
        exact ⟨W, (hmemU W).2 (hrowW.symm ▸ Fintype.mem_piFinset.1 hR), hrowW⟩)
      fun W _ => by
        rw [hrow_rem W, hrow_card W, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
          ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by simp only [ratBernWt, Fintype.card_fin]
  rw [hbij, ← Finset.prod_univ_sum (fun _ : Fin w => nonEmptyRows) (fun _ A => ratBernWt α A),
    prod_const, card_univ, Fintype.card_fin]
  congr 1
  have hsplit : ratBernWt α (∅ : Finset (Fin m)) + ∑ A ∈ nonEmptyRows, ratBernWt α A = 1 :=
    (add_sum_erase Finset.univ (ratBernWt α) (mem_univ (∅ : Finset (Fin m)))).trans
      (ratBernProb_univ α)
  have hempty : ratBernWt α (∅ : Finset (Fin m)) = (1 - α) ^ m := by
    simp only [ratBernWt, card_empty, pow_zero, one_mul, Fintype.card_fin, Nat.sub_zero]
  linarith

/-- **Tight `m ^ w` Robust-Sunflower-Free Product Lower Bound** whenever `β ≤ (1 - α) ^ m`. -/
theorem not_exists_isRobustSunflower_graphFamily {w m : ℕ} {α β : ℚ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : β ≤ (1 - α) ^ m) :
    ¬ ∃ S ⊆ Cslib.Sunflower.graphFamily (Fin w) (Fin m), ∃ K, IsRobustSunflower α β S K := by
  rintro ⟨S, hSF, K, ⟨A₀, hA₀⟩, hKiff, hKnot, hprob⟩
  have hKcard : K.card < w := by
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨fun x hx => (hKiff x).1 hx A₀ hA₀, fun h => hKnot (h ▸ hA₀)⟩)
    simpa only [Fintype.card_fin] using
      hlt.trans_eq (Cslib.Sunflower.card_of_mem_graphFamily (hSF hA₀))
  obtain ⟨i₀, _, hi₀⟩ := exists_mem_notMem_of_card_lt_card
    (show (K.image Prod.fst).card < (Finset.univ : Finset (Fin w)).card by
      rw [card_univ, Fintype.card_fin]
      exact card_image_le.trans_lt hKcard)
  set R : Finset (Fin w × Fin m) :=
    (Finset.univ : Finset (Fin m)).map ⟨fun j => (i₀, j), fun _ _ h => (Prod.mk.inj h).2⟩
  set Rc : Finset (Fin w × Fin m) := Finset.univ \ R
  have hRcard : R.card = m := by rw [card_map, card_univ, Fintype.card_fin]
  have hRc_card : Rc.card = Fintype.card (Fin w × Fin m) - m := by
    rw [card_sdiff_of_subset (subset_univ R), card_univ, hRcard]
  have hdisj_up : Disjoint (upperClosure (S.image (· \ K))) Rc.powerset :=
    disjoint_left.2 fun W hW hWRc => by
      obtain ⟨B, hB, hBW⟩ := (mem_filter.1 hW).2
      obtain ⟨A, hAS, rfl⟩ := mem_image.1 hB
      obtain ⟨f, rfl⟩ := Cslib.Sunflower.mem_graphFamily.1 (hSF hAS)
      have hmemW : (i₀, f i₀) ∈ W := hBW <| mem_sdiff.2
        ⟨Cslib.Sunflower.mem_functionGraph.2 rfl, fun hm => hi₀ (mem_image.2 ⟨(i₀, f i₀), hm, rfl⟩)⟩
      exact (mem_sdiff.1 (mem_powerset.1 hWRc hmemW)).2 (mem_map.2 ⟨f i₀, mem_univ _, rfl⟩)
  have hmiss_prob : ratBernProb α Rc.powerset = (1 - α) ^ m := by
    have hm_le : m ≤ Fintype.card (Fin w × Fin m) := hRcard.symm.le.trans (card_le_univ R)
    calc ratBernProb α Rc.powerset
      _ = (1 - α) ^ m * ∑ W ∈ Rc.powerset, α ^ W.card * (1 - α) ^ (Rc.card - W.card) := by
          rw [ratBernProb, mul_sum]
          refine sum_congr rfl fun W hW => ?_
          have hWle : W.card ≤ Rc.card := card_le_card (mem_powerset.1 hW)
          rw [show Fintype.card (Fin w × Fin m) - W.card = m + (Rc.card - W.card) by omega, pow_add]
          ring
      _ = (1 - α) ^ m := by rw [sum_powerset_pow_mul_pow, add_sub_cancel, one_pow, mul_one]
  have hsum_le_one : ratBernProb α (upperClosure (S.image (· \ K))) + (1 - α) ^ m ≤ 1 := by
    rw [← hmiss_prob, ratBernProb, ratBernProb, ← sum_union hdisj_up]
    exact ratBernProb_le_one hα0 hα1 _
  linarith

/-- Sharpened integer spread base `10 * ((50 * (r - 1)) / 29 + 1) * (Nat.log 2 w + 1)`. -/
@[expose] def ratSunflowerBase (r w : ℕ) : ℕ :=
  10 * ((50 * (r - 1)) / 29 + 1) * (Nat.log 2 w + 1)

/-- Linear upper bound `ratSunflowerBase r w ≤ 18 * r * (Nat.log 2 w + 1)` for all `1 ≤ r`. -/
theorem ratSunflowerBase_le_eighteen_mul {r : ℕ} (hr : 1 ≤ r) (w : ℕ) :
    ratSunflowerBase r w ≤ 18 * r * (Nat.log 2 w + 1) := by
  have hcoeff : 10 * ((50 * (r - 1)) / 29 + 1) ≤ 18 * r := by omega
  exact Nat.mul_le_mul_right _ hcoeff

private theorem containsSunflower_of_ratSunflowerBase_pow_lt_fintype {X : Type*} [Finite X]
    [DecidableEq X] {r w : ℕ} {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w)
    (hlarge : (ratSunflowerBase r w) ^ w < F.card) :
    Cslib.ContainsSunflower r F := by
  let _ : Fintype X := Fintype.ofFinite X
  set m : ℕ := (50 * (r - 1)) / 29 + 1
  have hm : 1 ≤ m := by omega
  set κ : ℚ := (ratSunflowerBase r w : ℚ)
  have hκ1 : 1 < κ := by
    have hgt1 : 1 < ratSunflowerBase r w := by
      have : 1 ≤ Nat.log 2 w + 1 := Nat.succ_pos _
      simp only [ratSunflowerBase]
      dsimp only [m] at hm
      nlinarith
    simp only [κ]
    exact_mod_cast hgt1
  have hκ : 0 < κ := zero_lt_one.trans hκ1
  have hlargeQ : κ ^ w < (F.card : ℚ) := by
    simp only [κ]
    exact_mod_cast hlarge
  obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ := exists_maximal_spread_link hunif hκ1 hlargeQ
  set S : Finset (Finset X) := F.filter (K ⊆ ·)
  have hhit := ratBernProb_ge_of_isRatFracSpread hbw (inv_nonneg.2 hκ.le)
    (isRatFracSpread_of_isRatSpread (hSne.image (· \ K)) hκ hsp)
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm
  have hmin_eq : min (1 : ℚ) (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹) = (m : ℚ)⁻¹ := by
    have hlogpos : (0 : ℚ) < ((Nat.log 2 w + 1 : ℕ) : ℚ) := Nat.cast_pos.2 (by omega)
    have hκeq : κ = 10 * (m : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ) := by
      simp only [κ, ratSunflowerBase, m]
      push_cast
      ring
    rw [show 10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹ = (m : ℚ)⁻¹ by
      rw [hκeq]
      field_simp [hlogpos.ne', hmpos.ne']]
    exact min_eq_right (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  rw [hmin_eq] at hhit
  set β : ℚ := 1 - ((r - 1 : ℕ) : ℚ) / (m : ℚ)
  have h1sub : 1 - β < (29 / 50 : ℚ) := by
    simp only [β, sub_sub_cancel]
    rw [div_lt_div_iff₀ hmpos (by norm_num)]
    have hstrictQ : ((50 * (r - 1) : ℕ) : ℚ) < ((29 * m : ℕ) : ℚ) := Nat.cast_lt.2 (by omega)
    push_cast at hstrictQ
    linarith
  have hrob : IsRobustSunflower (m : ℚ)⁻¹ β S K := ⟨hSne, hKiff, hKnot, h1sub.trans_le hhit⟩
  obtain ⟨T, hTS, hTcard, hTsun⟩ := hrob.exists_isSunflower (r := r) hm
    (by simp only [β, sub_sub_cancel, mul_div_cancel₀ _ hmpos.ne', le_refl])
  exact ⟨T, hTS.trans (filter_subset _ F), hTcard, K, hTsun⟩

/-- **Sharpened Zero-`Real` `≤ (18 r (⌊log₂ w⌋ + 1)) ^ w` Sunflower Theorem** (after [Rao2020],
Thm. 1; [BellChueluechaWarnke2021]; [ParkPham2024]). -/
theorem containsSunflower_of_ratSunflowerBase_pow_lt {X : Type*} [DecidableEq X] {r w : ℕ}
    {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w)
    (hlarge : (ratSunflowerBase r w) ^ w < F.card) :
    Cslib.ContainsSunflower r F := by
  set U : Finset X := F.biUnion id
  let toSub (A : Finset X) : Finset {x : X // x ∈ U} := Finset.univ.filter fun y => y.val ∈ A
  let ofSub (B : Finset {x : X // x ∈ U}) : Finset X := B.image Subtype.val
  have hsub_of : ∀ A ∈ F, ofSub (toSub A) = A := fun A hA => by
    ext x
    simp only [ofSub, toSub, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, mem_biUnion.2 ⟨A, hA, hx⟩⟩, hx, rfl⟩⟩
  have htoSub_inj : Set.InjOn toSub F := fun A hA B hB heq => by
    rw [← hsub_of A hA, ← hsub_of B hB, heq]
  have hF'_unif : ∀ B ∈ F.image toSub, B.card = w := fun B hB => by
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    rw [← card_image_of_injective _ Subtype.val_injective]
    exact (congrArg Finset.card (hsub_of A hA)).trans (hunif A hA)
  obtain ⟨T', hT'F', hT'card, K', hT'sun⟩ :=
    containsSunflower_of_ratSunflowerBase_pow_lt_fintype hF'_unif
      ((card_image_of_injOn htoSub_inj).symm ▸ hlarge)
  have hofSub_inj : Function.Injective ofSub := fun B₁ B₂ heq => by
    ext y
    simpa only [ofSub, mem_image, Subtype.val_inj, exists_eq_right] using Finset.ext_iff.1 heq y.val
  refine ⟨T'.image ofSub, forall_mem_image.2 fun B hB => ?_,
    by rw [card_image_of_injective _ hofSub_inj, hT'card], ofSub K',
    forall_mem_image.2 fun B hB => image_subset_image (hT'sun.subset_of_mem hB), ?_⟩
  · obtain ⟨A₀, hA₀, rfl⟩ := mem_image.1 (hT'F' hB)
    rwa [hsub_of A₀ hA₀]
  · intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 hA₁
    obtain ⟨B₂, hB₂, rfl⟩ := mem_image.1 hA₂
    rw [← image_inter B₁ B₂ Subtype.val_injective, hT'sun.2 hB₁ hB₂ (fun h => hne (by rw [h]))]

private theorem pow_three_lt_two_pow_pred : ∀ k : ℕ, 16 ≤ k → (k + 1) ^ 3 < 2 ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ' 2]
    have hsq : 16 * 16 ≤ k * k := Nat.mul_le_mul hk hk
    have hcu : 16 * 16 * 16 ≤ k * k * k := Nat.mul_le_mul hsq hk
    nlinarith

private theorem half_pow_le_factorial_sq (w : ℕ) : (w / 2) ^ w ≤ w.factorial ^ 2 := by
  have h1 : (w / 2) ^ (w - w / 2) ≤ w.factorial := by
    have hprod_le : (w / 2) ^ (w - w / 2) ≤ ∏ i ∈ Ico (w / 2 + 1) (w + 1), i := by
      have hcard : ∏ _i ∈ Ico (w / 2 + 1) (w + 1), (w / 2) = (w / 2) ^ (w - w / 2) := by
        rw [prod_const, Nat.card_Ico]
        congr 1
        omega
      rw [← hcard]
      exact Finset.prod_le_prod fun i hi => by
        have := (mem_Ico.1 hi).1
        omega
    have hsub : Ico (w / 2 + 1) (w + 1) ⊆ Ico 1 (w + 1) := fun x hx =>
      mem_Ico.2 ⟨(Nat.le_add_left 1 (w / 2)).trans (mem_Ico.1 hx).1, (mem_Ico.1 hx).2⟩
    exact hprod_le.trans
      ((prod_le_prod_of_subset_of_one_le hsub fun i hi _ => (mem_Ico.1 hi).1).trans_eq
      (Finset.prod_Ico_id_eq_factorial w))
  have hsq : (w / 2) ^ (2 * (w - w / 2)) ≤ w.factorial ^ 2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h1 2
  by_cases hw : w / 2 = 0
  · rw [hw]
    rcases w with _ | w
    · simp only [pow_zero, Nat.factorial_zero, one_pow, le_refl]
    · simp only [zero_pow (Nat.succ_ne_zero w), Nat.zero_le]
  · exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hsq

/-- Exponential improvement over Erdős–Rado `Cslib.sunflowerBound r w = (r - 1) ^ w * w!`. -/
theorem mul_pow_ratSunflowerBase_lt_sunflowerBound_eventually {r C : ℕ} (hr : 2 ≤ r) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, C ^ w * (ratSunflowerBase r w) ^ w < Cslib.sunflowerBound r w := by
  set M : ℕ := 18 * r * C + 1
  set k₀ : ℕ := max 16 (M ^ 2 + 1)
  refine ⟨2 ^ k₀, fun w hw => ?_⟩
  set k : ℕ := Nat.log 2 w
  have hk0 : k₀ ≤ k := (Nat.log_pow (b := 2) (by omega) k₀).symm ▸ Nat.log_mono_right hw
  have hk16 : 16 ≤ k := (le_max_left _ _).trans hk0
  have hM2 : M ^ 2 < k + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_succ_le ((le_max_right 16 (M ^ 2 + 1)).trans hk0))
  have hwpos : 0 < w := lt_of_lt_of_le (Nat.pow_pos (show 0 < 2 by omega)) hw
  have hhalf : 2 ^ (k - 1) ≤ w / 2 := by
    have h2k : 2 ^ k ≤ w := Nat.pow_log_le_self 2 hwpos.ne'
    have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hbase_lt : (M * (k + 1)) ^ 2 < w / 2 := by
    have h2 : M ^ 2 * (k + 1) ^ 2 < (k + 1) * (k + 1) ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hM2 (Nat.pow_pos (by omega))
    have h4 := pow_three_lt_two_pow_pred k hk16
    have h1 : (M * (k + 1)) ^ 2 = M ^ 2 * (k + 1) ^ 2 := mul_pow M (k + 1) 2
    have h3 : (k + 1) * (k + 1) ^ 2 = (k + 1) ^ 3 := by ring
    omega
  have hpow_lt : (M * (k + 1)) ^ (2 * w) < w.factorial ^ 2 :=
    (pow_mul (M * (k + 1)) 2 w ▸ Nat.pow_lt_pow_left hbase_lt hwpos.ne').trans_le
      (half_pow_le_factorial_sq w)
  have hfac_lt : (M * (k + 1)) ^ w < w.factorial := by
    by_contra h
    have hsq := Nat.pow_le_pow_left (Nat.le_of_not_lt h) 2
    rw [← pow_mul, mul_comm w 2] at hsq
    omega
  have hbase_le : C * ratSunflowerBase r w ≤ M * (k + 1) := by
    have h1 := Nat.mul_le_mul_left C (ratSunflowerBase_le_eighteen_mul (by omega : 1 ≤ r) w)
    have h2 : C * (18 * r * (k + 1)) = (C * (18 * r)) * (k + 1) := by ring
    have hCM : C * (18 * r) ≤ M := by
      simp only [M]
      nlinarith
    exact h1.trans (h2 ▸ Nat.mul_le_mul_right (k + 1) hCM)
  have hle1 : C ^ w * (ratSunflowerBase r w) ^ w ≤ (M * (k + 1)) ^ w :=
    mul_pow C _ w ▸ Nat.pow_le_pow_left hbase_le w
  have hle2 : w.factorial ≤ Cslib.sunflowerBound r w :=
    Nat.le_mul_of_pos_left w.factorial (Nat.pow_pos (show 0 < r - 1 by omega))
  exact hle1.trans_lt (hfac_lt.trans_le hle2)

private theorem two_pow_le_succ_factorial : ∀ k : ℕ, 2 ^ k ≤ (k + 1).factorial
  | 0 => by decide
  | k + 1 => by
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (two_pow_le_succ_factorial k)

private theorem sum_inv_factorial_le :
    ∀ k : ℕ, ∑ i ∈ range (k + 1), (1 : ℚ) / (i.factorial : ℚ) ≤ 3 - 2 * (1 / 2 : ℚ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := sum_inv_factorial_le k
    rw [sum_range_succ, pow_succ']
    have hinv : (1 : ℚ) / ((k + 1).factorial : ℚ) ≤ (1 / 2 : ℚ) ^ k := by
      rw [one_div, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (by exact_mod_cast two_pow_le_succ_factorial k)
    linarith

private theorem succ_pow_le_three_mul_pow (m : ℕ) : (m + 1) ^ m ≤ 3 * m ^ m := by
  have hm0 : ∀ i ∈ range (m + 1),
      (m.choose i : ℚ) * (m : ℚ) ^ (m - i) ≤ (m : ℚ) ^ m * ((1 : ℚ) / (i.factorial : ℚ)) :=
    fun i hi => by
      have hdescQ : (i.factorial : ℚ) * (m.choose i : ℚ) ≤ (m : ℚ) ^ i := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m i ▸ Nat.descFactorial_le_pow m i
      have hfac_pos : (0 : ℚ) < (i.factorial : ℚ) := Nat.cast_pos.2 (Nat.factorial_pos i)
      rw [mul_one_div, le_div_iff₀ hfac_pos]
      calc (m.choose i : ℚ) * (m : ℚ) ^ (m - i) * (i.factorial : ℚ)
        _ = ((i.factorial : ℚ) * (m.choose i : ℚ)) * (m : ℚ) ^ (m - i) := by ring
        _ ≤ (m : ℚ) ^ i * (m : ℚ) ^ (m - i) := mul_le_mul_of_nonneg_right hdescQ (by positivity)
        _ = (m : ℚ) ^ m := by
            rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  have hQ : ((m + 1 : ℕ) : ℚ) ^ m ≤ 3 * (m : ℚ) ^ m := by
    calc ((m + 1 : ℕ) : ℚ) ^ m = (1 + (m : ℚ)) ^ m := by
          push_cast
          ring
      _ = ∑ i ∈ range (m + 1), (m.choose i : ℚ) * (m : ℚ) ^ (m - i) :=
          (add_pow 1 (m : ℚ) m).trans (sum_congr rfl fun _ _ => by rw [one_pow, one_mul, mul_comm])
      _ ≤ (m : ℚ) ^ m * ∑ i ∈ range (m + 1), (1 : ℚ) / (i.factorial : ℚ) :=
          (sum_le_sum hm0).trans_eq (mul_sum _ _ _).symm
      _ ≤ (m : ℚ) ^ m * 3 := mul_le_mul_of_nonneg_left
          (by linarith [sum_inv_factorial_le m, show (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ m by positivity])
          (by positivity)
      _ = 3 * (m : ℚ) ^ m := mul_comm _ _
  exact_mod_cast hQ

private theorem pow_self_le_three_pow_mul_factorial :
    ∀ n : ℕ, n ^ n ≤ 3 ^ n * n.factorial
  | 0 => by decide
  | n + 1 => by
    calc (n + 1) ^ (n + 1) = (n + 1) * (n + 1) ^ n := pow_succ' _ n
      _ ≤ (n + 1) * (3 * n ^ n) := Nat.mul_le_mul_left _ (succ_pow_le_three_mul_pow n)
      _ ≤ (n + 1) * (3 * (3 ^ n * n.factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (pow_self_le_three_pow_mul_factorial n))
      _ = 3 ^ (n + 1) * (n + 1).factorial := by
          rw [pow_succ', Nat.factorial_succ]
          ring

private theorem succ_pow_mul_sub_le (m : ℕ) :
    ∀ k : ℕ, k ≤ m → (m + 1) ^ k * (m + 1 - k) ≤ m ^ k * (m + 1)
  | 0, _ => by simp only [pow_zero, one_mul, Nat.sub_zero, le_refl]
  | k + 1, hk => by
    have hstep : (m + 1) * (m + 1 - (k + 1)) ≤ m * (m + 1 - k) := by
      rw [show m + 1 - (k + 1) = m - k by omega, show m + 1 - k = (m - k) + 1 by omega]
      have : m - k ≤ m := Nat.sub_le m k
      nlinarith
    calc (m + 1) ^ (k + 1) * (m + 1 - (k + 1))
      _ = (m + 1) ^ k * ((m + 1) * (m + 1 - (k + 1))) := by
          rw [pow_succ]
          ring
      _ ≤ (m + 1) ^ k * (m * (m + 1 - k)) := Nat.mul_le_mul_left _ hstep
      _ = m * ((m + 1) ^ k * (m + 1 - k)) := by ring
      _ ≤ m * (m ^ k * (m + 1)) := Nat.mul_le_mul_left m (succ_pow_mul_sub_le m k (by omega))
      _ = m ^ (k + 1) * (m + 1) := by
          rw [pow_succ]
          ring

private theorem pow_mul_sub_factorial_le :
    ∀ {n k : ℕ}, k ≤ n → n ^ k * (n - k).factorial ≤ 3 ^ k * n.factorial
  | n, k, hkn => by
    induction n generalizing k with
    | zero =>
      obtain rfl : k = 0 := by omega
      simp only [pow_zero, Nat.sub_zero, Nat.factorial_zero, mul_one, le_refl]
    | succ m ih =>
      by_cases hk : k = m + 1
      · subst hk
        simpa only [Nat.sub_self, Nat.factorial_zero, mul_one] using
          pow_self_le_three_pow_mul_factorial (m + 1)
      · have hkm : k ≤ m := by omega
        calc (m + 1) ^ k * (m + 1 - k).factorial
          _ = ((m + 1) ^ k * (m + 1 - k)) * (m - k).factorial := by
              rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]
              ring
          _ ≤ (m ^ k * (m + 1)) * (m - k).factorial :=
              Nat.mul_le_mul_right _ (succ_pow_mul_sub_le m k hkm)
          _ = (m + 1) * (m ^ k * (m - k).factorial) := by ring
          _ ≤ (m + 1) * (3 ^ k * m.factorial) := Nat.mul_le_mul_left _ (ih k hkm)
          _ = 3 ^ k * (m + 1).factorial := by
              rw [Nat.factorial_succ]
              ring

/-- Family of all `n!` perfect matchings `{(i, σ i) | i : Fin n}` in `K_{n, n}`. -/
@[expose] def bipartitePerfectMatchings (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image
    (fun σ : Equiv.Perm (Fin n) => Cslib.Sunflower.functionGraph (σ : Fin n → Fin n))

/-- Stirling-free rational `(n / 3)`-spreadness of `bipartitePerfectMatchings n`. -/
theorem isRatSpread_bipartitePerfectMatchings (n : ℕ) :
    IsRatSpread ((n : ℚ) / 3) (bipartitePerfectMatchings n) := by
  classical
  let fg (σ : Equiv.Perm (Fin n)) := Cslib.Sunflower.functionGraph (σ : Fin n → Fin n)
  have hinj_fg : Function.Injective fg := fun _ _ heq =>
    Equiv.ext fun i => congrFun (Cslib.Sunflower.functionGraph_injective heq) i
  have hcard_all : (bipartitePerfectMatchings n).card = n.factorial := by
    rw [bipartitePerfectMatchings, card_image_of_injective _ hinj_fg, card_univ,
      Fintype.card_perm, Fintype.card_fin]
  intro T
  rw [hcard_all]
  by_cases hex : ∃ σ₀ : Equiv.Perm (Fin n), T ⊆ fg σ₀
  · obtain ⟨σ₀, hσ₀⟩ := hex
    set I : Finset (Fin n) := T.image Prod.fst
    have hIcard : I.card = T.card := card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq =>
      Prod.ext heq ((Cslib.Sunflower.mem_functionGraph.1 (hσ₀ hp₁)).symm.trans
        (heq ▸ Cslib.Sunflower.mem_functionGraph.1 (hσ₀ hp₂)))
    have hTn : T.card ≤ n := hIcard ▸ (card_le_univ I).trans_eq (Fintype.card_fin n)
    set P := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => ∀ i ∈ I, σ i = σ₀ i
    have hflt_sub : (bipartitePerfectMatchings n).filter (T ⊆ ·) ⊆ P.image fg := fun A hA => by
      obtain ⟨hAbpm, hTA⟩ := mem_filter.1 hA
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hAbpm
      refine mem_image.2 ⟨σ, mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩, rfl⟩
      obtain ⟨p, hpT, rfl⟩ := mem_image.1 hi
      exact (Cslib.Sunflower.mem_functionGraph.1 (hTA hpT)).trans
        (Cslib.Sunflower.mem_functionGraph.1 (hσ₀ hpT)).symm
    have hpres : ∀ σ ∈ P, ∀ x : Fin n, (σ₀.symm * σ) x ∉ I ↔ x ∉ I := fun σ hσ x => by
      have hfix : ∀ i ∈ I, (σ₀.symm * σ) i = i := fun i hi => by
        simp only [Equiv.Perm.mul_apply, (mem_filter.1 hσ).2 i hi, Equiv.symm_apply_apply]
      refine not_congr ⟨fun h => ?_, fun h => ?_⟩
      · rwa [(σ₀.symm * σ).injective (hfix _ h)] at h
      · rwa [hfix x h]
    have hP_le : P.card ≤ (n - T.card).factorial := by
      let φ (σ : Equiv.Perm (Fin n)) : Equiv.Perm {i : Fin n // i ∉ I} :=
        if h : ∀ x : Fin n, (σ₀.symm * σ) x ∉ I ↔ x ∉ I then
          (σ₀.symm * σ).subtypeEquiv fun x => (h x).symm
        else 1
      have hcard_le : P.card ≤ (Finset.univ : Finset (Equiv.Perm {i : Fin n // i ∉ I})).card :=
        card_le_card_of_injOn φ (fun _ _ => mem_univ _) fun σ₁ hσ₁ σ₂ hσ₂ heq => by
          refine Equiv.ext fun i => ?_
          by_cases hi : i ∈ I
          · exact ((mem_filter.1 hσ₁).2 i hi).trans ((mem_filter.1 hσ₂).2 i hi).symm
          · have hval := congrArg (fun τ : Equiv.Perm {x : Fin n // x ∉ I} => (τ ⟨i, hi⟩).val) heq
            dsimp only [φ] at hval
            rw [dite_eq_left (hpres σ₁ hσ₁), dite_eq_left (hpres σ₂ hσ₂)] at hval
            exact σ₀.symm.injective hval
      simpa only [card_univ, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_fin, hIcard] using hcard_le
    have hflt_card : ((bipartitePerfectMatchings n).filter (T ⊆ ·)).card ≤ (n - T.card).factorial :=
      ((card_le_card hflt_sub).trans card_image_le).trans hP_le
    have hboundQ : (n : ℚ) ^ T.card * ((n - T.card).factorial : ℚ) ≤
        (3 : ℚ) ^ T.card * (n.factorial : ℚ) := by
      exact_mod_cast pow_mul_sub_factorial_le hTn
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℚ) < (3 : ℚ) ^ T.card)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hflt_card) (by positivity)).trans
      (hboundQ.trans_eq (mul_comm _ _))
  · have hemp : (bipartitePerfectMatchings n).filter (T ⊆ ·) = ∅ :=
      filter_eq_empty_iff.2 fun A hA hTA => by
        obtain ⟨σ, -, rfl⟩ := mem_image.1 hA
        exact hex ⟨σ, hTA⟩
    rw [hemp, card_empty, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

/-- **Zero-`Real` `G(n, n, p)` Perfect Matching Threshold** at `min 1 (30 * (⌊log₂ n⌋ + 1) / n)`. -/
theorem ratBernProb_bipartitePerfectMatchings_ge {n : ℕ} (hn : 1 ≤ n) {p : ℚ}
    (hp : min 1 (30 * ((Nat.log 2 n + 1 : ℕ) : ℚ) / (n : ℚ)) ≤ p) (hp1 : p ≤ 1) :
    (29 / 50 : ℚ) ≤ ratBernProb p (upperClosure (bipartitePerfectMatchings n)) := by
  have hne : (bipartitePerfectMatchings n).Nonempty :=
    ⟨Cslib.Sunflower.functionGraph ((1 : Equiv.Perm (Fin n)) : Fin n → Fin n),
      mem_image.2 ⟨(1 : Equiv.Perm (Fin n)), mem_univ _, rfl⟩⟩
  have hw : ∀ S ∈ bipartitePerfectMatchings n, S.card ≤ n := fun S hS => by
    obtain ⟨σ, -, rfl⟩ := mem_image.1 hS
    simpa only [Fintype.card_fin] using (Cslib.Sunflower.card_functionGraph (σ : Fin n → Fin n)).le
  have hnpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.2 hn
  have hhit := ratBernProb_ge_of_isRatFracSpread hw (by positivity)
    (isRatFracSpread_of_isRatSpread hne (by positivity) (isRatSpread_bipartitePerfectMatchings n))
  rw [show 10 * ((Nat.log 2 n + 1 : ℕ) : ℚ) * ((n : ℚ) / 3)⁻¹ =
      30 * ((Nat.log 2 n + 1 : ℕ) : ℚ) / (n : ℚ) by
    field_simp [hnpos.ne']
    ring] at hhit
  exact hhit.trans (ratBernProb_mono_p (upperClosure_upper _)
    (le_min zero_le_one (by positivity)) hp hp1)

end Cslib.SetFamily
