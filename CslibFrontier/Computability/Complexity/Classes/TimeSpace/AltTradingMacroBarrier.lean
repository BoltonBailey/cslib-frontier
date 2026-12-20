/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic properties of `2 cos(π / 7)` and an alternation-trading macro-calculus barrier

**Scope notice:** Part 1 proves the exact algebraic characterization of
`2 * Real.cos (Real.pi / 7)`.
Parts 2–4 formalize an **original 18-rule one-scalar macro calculus** (`AltTradingMacroDerives`)
inspired by [BussWilliams2015] and prove an exact `2 cos(π / 7)` phase transition *for that macro
calculus*. This is **not** the full [BussWilliams2015] optimality theorem over parametric annotated
class expressions `(Q₁ n^{a₁})^{b₁} ⋯ (Q_k n^{a_k})^{b_k} DTS(n^{a_{k+1}})`: neither an embedding
of [BussWilliams2015] derivations into `AltTradingMacroDerives` nor semantic soundness of the macro
rules in `TISP`/`NTIME`/`SigmaTwoTIME` is proved here (extending to the full annotated
class-expression system is tracked in #12077).

1. **Exact cubic characterization (`two_cos_pi_div_seven_cubic`,
   `cubic_neg_iff_lt_two_cos_pi_div_seven`):** Proves
   `(2 * Real.cos (Real.pi / 7)) ^ 3 - (2 * Real.cos (Real.pi / 7)) ^ 2 -
     2 * (2 * Real.cos (Real.pi / 7)) + 1 = 0` via `cos (4π/7) = -cos (3π/7)`, together with
   explicit rational brackets `9 / 5 < 1801 / 1000 < 2 * Real.cos (Real.pi / 7) < 1802 / 1000`
   and the equivalence `c³ - c² - 2 c + 1 < 0 ↔ c < 2 * Real.cos (Real.pi / 7)` on `[1, 2)`.
2. **Original 18-rule one-scalar macro calculus (`AltTradingMacroDerives`):** Formalizes an
   abstract one-scalar inference system of speedup and inclusion macro rules over
   bounded-alternation labels `Σ_k` / `Π_k` (`k ≥ 1`) parameterized by a real exponent `c`,
   inspired by the Kannan, Fortnow–van Melkebeek, and Williams alternation-trading steps in
   [Williams2006] and [BussWilliams2015].
3. **Exact `2 cos(π / 7)` threshold for `AltTradingMacroDerives`
   (`altTradingMacro_refutes_iff_lt_two_cos_pi_div_seven`):** For every `c : ℝ`,
   `AltTradingMacroDerives c .contradiction ↔ c < 2 * Real.cos (Real.pi / 7)`:
   * **Derivability below threshold (`altTradingMacro_refutes_of_lt_two_cos_pi_div_seven`):**
     every `c < 2 * Real.cos (Real.pi / 7)` admits an explicit finite derivation of
     `.contradiction` in `AltTradingMacroDerives c` (syntactic derivability in the macro calculus,
     **not** a complexity lower bound: semantic soundness in `TISP`/`NTIME` is tracked in #12077).
   * **Macro-calculus barrier (`not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le`):** for
     every `c ≥ 2 * Real.cos (Real.pi / 7)`, no finite derivation in `AltTradingMacroDerives c`
     derives `.contradiction` (proved via a closed semantic model on `[2 cos(π / 7), 2)` plus
     antitonicity of `AltTradingMacroDerives` in `c`).

## Main definitions

* `Cslib.Complexity.AltPolarity`, `Cslib.Complexity.AltClass`, `Cslib.Complexity.AltStmt`:
  syntax of one-scalar speedup/inclusion statements and refutation in the macro calculus.
* `Cslib.Complexity.AltTradingMacroDerives`: original 18-rule inductive derivation judgment at
  exponent `c`.

## Main results

* `Cslib.Complexity.two_cos_pi_div_seven_cubic`
* `Cslib.Complexity.nine_fifths_lt_two_cos_pi_div_seven`
* `Cslib.Complexity.cubic_neg_iff_lt_two_cos_pi_div_seven`
* `Cslib.Complexity.not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le`
* `Cslib.Complexity.altTradingMacro_refutes_of_lt_two_cos_pi_div_seven`
* `Cslib.Complexity.altTradingMacro_refutes_iff_lt_two_cos_pi_div_seven`

## References

* [S. R. Buss, R. Williams, *Limits on Alternation-Trading Proofs for Time-Space Lower
  Bounds*][BussWilliams2015] (inspiration; full annotated class-expression barrier tracked in
  #12077)
* [R. Williams, *Inductive Time-Space Lower Bounds for SAT and Related Problems*][Williams2006]
* [R. Williams, *Time-Space Tradeoffs for Counting NP Solutions Modulo Integers*][Williams2008]
-/

public section

namespace Cslib.Complexity

/-! ### Part 1: Exact cubic identity and rational brackets for `2 * Real.cos (Real.pi / 7)` -/

/-- The exact minimal cubic polynomial satisfied by `2 * Real.cos (Real.pi / 7)`:
`ρ³ - ρ² - 2 ρ + 1 = 0`. -/
theorem two_cos_pi_div_seven_cubic :
    (2 * Real.cos (Real.pi / 7)) ^ 3 - (2 * Real.cos (Real.pi / 7)) ^ 2 -
      2 * (2 * Real.cos (Real.pi / 7)) + 1 = 0 := by
  have hfac : (Real.cos (Real.pi / 7) + 1) *
      ((2 * Real.cos (Real.pi / 7)) ^ 3 - (2 * Real.cos (Real.pi / 7)) ^ 2 -
        2 * (2 * Real.cos (Real.pi / 7)) + 1) =
      Real.cos (4 * (Real.pi / 7)) + Real.cos (3 * (Real.pi / 7)) := by
    rw [show 4 * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) by ring, Real.cos_two_mul,
      Real.cos_two_mul, Real.cos_three_mul]
    ring
  rw [show 4 * (Real.pi / 7) = Real.pi - 3 * (Real.pi / 7) by ring, Real.cos_pi_sub,
    neg_add_cancel] at hfac
  have hpos : 0 < Real.cos (Real.pi / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact (mul_eq_zero.mp hfac).resolve_left (by linarith)

/-- Lower bound `3 / 2 < 2 * Real.cos (Real.pi / 7)` (in fact `√3 < 2 cos(π/7)`). -/
theorem three_halves_lt_two_cos_pi_div_seven : (3 : ℝ) / 2 < 2 * Real.cos (Real.pi / 7) := by
  have hlt : Real.sqrt 3 / 2 < Real.cos (Real.pi / 7) := by
    rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-- Upper bound `2 * Real.cos (Real.pi / 7) < 2`. -/
theorem two_cos_pi_div_seven_lt_two : 2 * Real.cos (Real.pi / 7) < 2 := by
  have hlt : Real.cos (Real.pi / 7) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  linarith [Real.cos_zero]

/-- The cubic `x ↦ x³ - x² - 2 x + 1` is strictly increasing on `[3 / 2, ∞)`. -/
private lemma cubic_strictMono_ge_three_halves {x y : ℝ} (hx : (3 : ℝ) / 2 ≤ x) (hxy : x < y) :
    x ^ 3 - x ^ 2 - 2 * x + 1 < y ^ 3 - y ^ 2 - 2 * y + 1 := by
  nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < y ^ 2 + x * y + x ^ 2 - y - x - 2 by nlinarith)]

/-- On `[1, ∞)`, `c³ - c² - 2 c + 1 < 0` holds if and only if `c < 2 * Real.cos (Real.pi / 7)`. -/
theorem cubic_neg_iff_lt_two_cos_pi_div_seven {c : ℝ} (hc : 1 ≤ c) :
    c ^ 3 - c ^ 2 - 2 * c + 1 < 0 ↔ c < 2 * Real.cos (Real.pi / 7) := by
  constructor
  · refine fun hneg => lt_of_not_ge fun hge => ?_
    rcases hge.eq_or_lt with rfl | hlt
    · linarith [two_cos_pi_div_seven_cubic]
    · linarith [cubic_strictMono_ge_three_halves three_halves_lt_two_cos_pi_div_seven.le hlt,
        two_cos_pi_div_seven_cubic]
  · intro hlt
    rcases lt_or_ge c (3 / 2) with h32 | h32
    · have h1 : c * (c - 1) ≤ (3 / 2) * (1 / 2) := by nlinarith
      nlinarith
    · linarith [cubic_strictMono_ge_three_halves h32 hlt, two_cos_pi_div_seven_cubic]

/-- On `[1, ∞)`, `0 ≤ c³ - c² - 2 c + 1` holds if and only if `2 * Real.cos (Real.pi / 7) ≤ c`. -/
private theorem cubic_nonneg_iff_two_cos_pi_div_seven_le {c : ℝ} (hc : 1 ≤ c) :
    0 ≤ c ^ 3 - c ^ 2 - 2 * c + 1 ↔ 2 * Real.cos (Real.pi / 7) ≤ c := by
  rw [← not_lt, ← not_lt]
  exact not_congr (cubic_neg_iff_lt_two_cos_pi_div_seven hc)

/-- Concrete rational lower bound `9 / 5 = 1.8 < 2 * Real.cos (Real.pi / 7)`. -/
theorem nine_fifths_lt_two_cos_pi_div_seven : (9 : ℝ) / 5 < 2 * Real.cos (Real.pi / 7) :=
  (cubic_neg_iff_lt_two_cos_pi_div_seven (by norm_num)).mp (by norm_num)

/-- Tight decimal bracket `1801 / 1000 < 2 * Real.cos (Real.pi / 7) < 1802 / 1000`. -/
theorem two_cos_pi_div_seven_decimal_bracket :
    (1801 : ℝ) / 1000 < 2 * Real.cos (Real.pi / 7) ∧
      2 * Real.cos (Real.pi / 7) < (1802 : ℝ) / 1000 :=
  ⟨(cubic_neg_iff_lt_two_cos_pi_div_seven (by norm_num)).mp (by norm_num),
   ((cubic_nonneg_iff_two_cos_pi_div_seven_le (by norm_num : (1 : ℝ) ≤ 180195 / 100000)).mp
      (by norm_num)).trans_lt (by norm_num)⟩

/-! ### Part 2: Original 18-rule one-scalar alternation-trading macro calculus -/

/-- Polarity of a bounded-alternation time class (`Σ_k` vs `Π_k`). -/
inductive AltPolarity where
  | sigma
  | pi
  deriving DecidableEq

/-- Dual polarity (`Σ_k ↔ Π_k`). -/
@[expose] def AltPolarity.dual : AltPolarity → AltPolarity
  | .sigma => .pi
  | .pi => .sigma

@[simp] lemma AltPolarity.dual_dual (p : AltPolarity) : p.dual.dual = p := by
  cases p <;> rfl

/-- A bounded-alternation time class `Σ_k` or `Π_k` (meaningful for `1 ≤ level`). -/
structure AltClass where
  /-- Outer quantifier polarity (`Σ` or `Π`). -/
  pol : AltPolarity
  /-- Number of alternating quantifier blocks (`k ≥ 1`). -/
  level : ℕ
  deriving DecidableEq

/-- Complement class `(p, k) ↦ (p.dual, k)`. -/
@[expose] def AltClass.dual (u : AltClass) : AltClass := ⟨u.pol.dual, u.level⟩

@[simp] lemma AltClass.dual_dual (u : AltClass) : u.dual.dual = u := by
  cases u; simp [AltClass.dual]

/-- Syntactic statements of the one-scalar alternation-trading macro calculus.
Each constructor carries an **intended reading (not formalized here)** under
`NTIME(n) ⊆ TISP(n^c, n^{o(1)})`:
* `speedup k τ`: intended reading (not formalized) — `TISP(n^t, n^{o(1)}) ⊆ Σ_k TIME(n^{τ t})`.
* `incl src dst g`: intended reading (not formalized) — `src(N) ⊆ dst(N^g)` on `N`-bit inputs.
* `contradiction`: intended reading (not formalized) — a time-hierarchy violation
  (`NTIME(n^d) ⊆ NTIME(n^{< d})` or `X(N) ⊆ X(N^{< 1})`).
-/
inductive AltStmt where
  | speedup (k : ℕ) (τ : ℝ)
  | incl (src dst : AltClass) (g : ℝ)
  | contradiction

/-- **Original 18-rule one-scalar alternation-trading macro calculus** parameterized by a real
exponent `c : ℝ`, inspired by [Williams2006] and [BussWilliams2015]. This is an abstract
one-scalar macro calculus, **not** the parametric annotated class-expression system of
[BussWilliams2015]; no embedding of Buss–Williams derivations and no semantic soundness in
`TISP`/`NTIME`/`SigmaTwoTIME` are proved here (tracked in #12077). All constructor glosses below
state intended readings only (not formalized). -/
inductive AltTradingMacroDerives (c : ℝ) : AltStmt → Prop where
  /-- Intended reading (not formalized): Kannan base speedup
  `TISP(n^t, n^{o(1)}) ⊆ Σ₂TIME(n^{t/2})`. -/
  | kannan : AltTradingMacroDerives c (.speedup 2 (1 / 2))
  /-- Intended reading (not formalized): speedup monotonicity in alternation depth
  (`Σ_k ⊆ Σ_{k+1}`). -/
  | speedup_mono_level {k : ℕ} {τ : ℝ} :
      AltTradingMacroDerives c (.speedup k τ) → AltTradingMacroDerives c (.speedup (k + 1) τ)
  /-- Intended reading (not formalized): speedup monotonicity in the time exponent. -/
  | speedup_mono_exp {k : ℕ} {τ τ' : ℝ} :
      AltTradingMacroDerives c (.speedup k τ) → τ ≤ τ' → AltTradingMacroDerives c (.speedup k τ')
  /-- Intended reading (not formalized): pure block-split speedup into `Σ_{k+1}`
  (`τ_{k+1} ≤ τ_k / (1 + τ_k)` for `k ≥ 2`). -/
  | block_split_pure {k : ℕ} {τ : ℝ} :
      2 ≤ k → 0 < τ → AltTradingMacroDerives c (.speedup k τ) →
      AltTradingMacroDerives c (.speedup (k + 1) (τ / (1 + τ)))
  /-- Intended reading (not formalized): Fortnow–van Melkebeek golden-ratio inner-`DTIME`
  elimination (`τ₂ ≤ c τ₂ / (1 + c τ₂)`). -/
  | golden_ratio_step {τ : ℝ} :
      0 < τ → AltTradingMacroDerives c (.speedup 2 τ) →
      AltTradingMacroDerives c (.speedup 2 ((c * τ) / (1 + c * τ)))
  /-- Intended reading (not formalized): Williams slowdown-after-split — splitting into `n^θ`
  blocks (`θ = τ / (1 + τ)`) and applying `Π_k(N) ⊆ Σ_l(N^g)` yields
  `TISP(n^t) ⊆ Σ_l(n^{max 1 g · τ / (1 + τ) · t})`. -/
  | slowdown_after_split {k l : ℕ} {τ g : ℝ} :
      2 ≤ k → 2 ≤ l → 0 < τ →
      AltTradingMacroDerives c (.speedup k τ) →
      AltTradingMacroDerives c (.incl ⟨.pi, k⟩ ⟨.sigma, l⟩ g) →
      AltTradingMacroDerives c (.speedup l (max 1 g * (τ / (1 + τ))))
  /-- Intended reading (not formalized): reflexivity `X(N) ⊆ X(N^1)`. -/
  | incl_refl {u : AltClass} : 1 ≤ u.level → AltTradingMacroDerives c (.incl u u 1)
  /-- Intended reading (not formalized): level lifting `Σ_k, Π_k ⊆ Σ_{k+1}, Π_{k+1}` at exponent
  `1`. -/
  | incl_lift {p₁ p₂ : AltPolarity} {k : ℕ} :
      1 ≤ k → AltTradingMacroDerives c (.incl ⟨p₁, k⟩ ⟨p₂, k + 1⟩ 1)
  /-- Intended reading (not formalized): innermost quantifier elimination via
  `NTIME(N) ⊆ DTIME(N^c)`. -/
  | incl_elim_inner {p : AltPolarity} {k : ℕ} :
      1 ≤ k → AltTradingMacroDerives c (.incl ⟨p, k + 1⟩ ⟨p, k⟩ c)
  /-- Intended reading (not formalized): `TISP` transit into `Σ₁` / `Π₁`:
  `X(N) ⊆ Σ₁/Π₁(N^a)` implies `X(N) ⊆ TISP(N^{c a}) ⊆ Σ₁/Π₁(N^{c a})`. -/
  | incl_tisp_one {x : AltClass} {p₁ p₂ : AltPolarity} {a : ℝ} :
      1 ≤ x.level → AltTradingMacroDerives c (.incl x ⟨p₁, 1⟩ a) →
      AltTradingMacroDerives c (.incl x ⟨p₂, 1⟩ (c * a))
  /-- Intended reading (not formalized): `TISP` transit into `Σ_k` / `Π_k` (`k ≥ 2`):
  `X(N) ⊆ TISP(N^{c a}) ⊆ Σ_k/Π_k(N^{max 1 (c a τ)})`. -/
  | incl_tisp_higher {x : AltClass} {p₁ p₂ : AltPolarity} {k : ℕ} {a τ : ℝ} :
      1 ≤ x.level → 2 ≤ k →
      AltTradingMacroDerives c (.incl x ⟨p₁, 1⟩ a) →
      AltTradingMacroDerives c (.speedup k τ) →
      AltTradingMacroDerives c (.incl x ⟨p₂, k⟩ (max 1 (c * a * τ)))
  /-- Intended reading (not formalized): quantifier prefixing (merging same outer quantifier),
  lifting `Π_k → Σ_l` to `Σ_{k+1} → Σ_l`. -/
  | incl_prefix_same {k l : ℕ} {g : ℝ} :
      1 ≤ k → 1 ≤ l →
      AltTradingMacroDerives c (.incl ⟨.pi, k⟩ ⟨.sigma, l⟩ g) →
      AltTradingMacroDerives c (.incl ⟨.sigma, k + 1⟩ ⟨.sigma, l⟩ (max 1 g))
  /-- Intended reading (not formalized): quantifier prefixing (adding outer quantifier), lifting
  `Π_k → Π_l` to `Σ_{k+1} → Σ_{l+1}`. -/
  | incl_prefix_opp {k l : ℕ} {g : ℝ} :
      1 ≤ k → 1 ≤ l →
      AltTradingMacroDerives c (.incl ⟨.pi, k⟩ ⟨.pi, l⟩ g) →
      AltTradingMacroDerives c (.incl ⟨.sigma, k + 1⟩ ⟨.sigma, l + 1⟩ (max 1 g))
  /-- Intended reading (not formalized): complementation / duality (`X ⊆ Y` implies `coX ⊆ coY`).
  -/
  | incl_dual {u v : AltClass} {g : ℝ} :
      AltTradingMacroDerives c (.incl u v g) → AltTradingMacroDerives c (.incl u.dual v.dual g)
  /-- Intended reading (not formalized): transitivity of inclusions. -/
  | incl_trans {u w v : AltClass} {g₁ g₂ : ℝ} :
      AltTradingMacroDerives c (.incl u w g₁) → AltTradingMacroDerives c (.incl w v g₂) →
      AltTradingMacroDerives c (.incl u v (g₁ * g₂))
  /-- Intended reading (not formalized): monotonicity of inclusions in the exponent. -/
  | incl_mono {u v : AltClass} {g g' : ℝ} :
      AltTradingMacroDerives c (.incl u v g) → g ≤ g' → AltTradingMacroDerives c (.incl u v g')
  /-- Intended reading (not formalized): hierarchy contradiction via
  `NTIME(n^d) ⊆ TISP(n^{cd}) ⊆ Σ_k(n^{c τ d}) ⊆ NTIME(n^{c τ g d})`. -/
  | contradiction_of_speedup {k : ℕ} {τ g : ℝ} :
      1 ≤ k →
      AltTradingMacroDerives c (.speedup k τ) →
      AltTradingMacroDerives c (.incl ⟨.sigma, k⟩ ⟨.sigma, 1⟩ g) →
      c * τ * g < 1 →
      AltTradingMacroDerives c .contradiction
  /-- Intended reading (not formalized): direct self-collapse contradiction `X(N) ⊆ X(N^g)` with
  `g < 1`. -/
  | contradiction_of_self {u : AltClass} {g : ℝ} :
      1 ≤ u.level → AltTradingMacroDerives c (.incl u u g) → g < 1 →
      AltTradingMacroDerives c .contradiction

/-! ### Part 3: Semantic model and exact `2 cos(π / 7)` barrier for `AltTradingMacroDerives` -/

/-- Closed speedup lower bound `macroTau c k` for the semantic model of `AltTradingMacroDerives` on
`c ∈ [2 cos(π / 7), 2)`: `1` for `k ≤ 1`, and `β / (1 + (k - 2) β)` for `k ≥ 2` where
`β = (c - 1) / c`. -/
private noncomputable def macroTau (c : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then 1 else ((c - 1) / c) / (1 + ((k - 2 : ℕ) : ℝ) * ((c - 1) / c))

/-- Minimum alternation-step distance from `u` to `v` in the semantic model of
`AltTradingMacroDerives`. -/
private def macroSteps (u v : AltClass) : ℕ :=
  if u.level < v.level then 0
  else (u.level - v.level) + (if u.pol = v.pol then 0 else 1)

/-- Closed inclusion-exponent lower bound `macroCost c u v` for the semantic model of
`AltTradingMacroDerives` on `c ∈ [2 cos(π / 7), 2)`, where `μ = c * (c - 1)`. -/
private noncomputable def macroCost (c : ℝ) (u v : AltClass) : ℝ :=
  if macroSteps u v = 0 then 1
  else (if v.level ≤ 1 then c else c * (c - 1)) * (c * (c - 1)) ^ (macroSteps u v - 1)

private lemma macroSteps_dual (u v : AltClass) : macroSteps u.dual v.dual = macroSteps u v := by
  rcases u with ⟨p₁, k₁⟩
  rcases v with ⟨p₂, k₂⟩
  cases p₁ <;> cases p₂ <;> simp [macroSteps, AltClass.dual, AltPolarity.dual]

private lemma macroCost_dual (c : ℝ) (u v : AltClass) :
    macroCost c u.dual v.dual = macroCost c u v := by
  rw [macroCost, macroCost, macroSteps_dual]
  rfl

private lemma macroSteps_triangle (u w v : AltClass) :
    macroSteps u v ≤ macroSteps u w + macroSteps w v := by
  grind [macroSteps]

private lemma macroTau_pos {c : ℝ} (hc1 : 1 < c) (k : ℕ) : 0 < macroTau c k := by
  unfold macroTau
  split_ifs
  · exact one_pos
  · have hβ : 0 < (c - 1) / c := div_pos (by linarith) (by linarith)
    positivity

private lemma macroTau_anti {c : ℝ} (hc1 : 1 < c) : Antitone (macroTau c) :=
  antitone_nat_of_succ_le fun k => by
    have hβ_pos : 0 < (c - 1) / c := div_pos (by linarith) (by linarith)
    have hβ_lt1 : (c - 1) / c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    unfold macroTau
    split_ifs with h1 h2 h3
    · exact le_rfl
    · omega
    · simp only [show k + 1 - 2 = 0 by omega, Nat.cast_zero, zero_mul, add_zero, div_one]
      exact hβ_lt1.le
    · refine div_le_div_of_nonneg_left hβ_pos.le (by positivity) ?_
      have hkR : ((k - 2 : ℕ) : ℝ) ≤ ((k + 1 - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k - 2 ≤ k + 1 - 2)
      nlinarith

private theorem macro_param_bounds {c : ℝ} (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) :
    let β : ℝ := (c - 1) / c
    let μ : ℝ := c * (c - 1)
    1 < c ∧ 0 < β ∧ β < 1 ∧ 1 + β ≤ μ ∧ 1 ≤ μ ∧ μ ≤ c ∧ μ = c ^ 2 * β := by
  have hc32 : (3 : ℝ) / 2 < c := lt_of_lt_of_le three_halves_lt_two_cos_pi_div_seven hρ
  have hc0 : 0 < c := by linarith
  have hcub : 0 ≤ c ^ 3 - c ^ 2 - 2 * c + 1 :=
    (cubic_nonneg_iff_two_cos_pi_div_seven_le (by linarith)).mpr hρ
  have hμ_ge : 1 + (c - 1) / c ≤ c * (c - 1) := by
    have h1 : 1 + (c - 1) / c = (2 * c - 1) / c := by
      field_simp [hc0.ne']
      ring
    rw [h1, div_le_iff₀ hc0]
    linarith
  exact ⟨by linarith, div_pos (by linarith) hc0, (div_lt_one hc0).mpr (by linarith), hμ_ge,
    by linarith [div_pos (show 0 < c - 1 by linarith) hc0], by nlinarith, by field_simp [hc0.ne']⟩

private lemma one_add_mul_le_mu_pow {c : ℝ} (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2)
    (d : ℕ) : 1 + (d : ℝ) * ((c - 1) / c) ≤ (c * (c - 1)) ^ d := by
  obtain ⟨_, hβ_pos, _, hμ_ge, _, _, _⟩ := macro_param_bounds hρ hc2
  exact (one_add_mul_le_pow (by linarith) d).trans (pow_le_pow_left₀ (by linarith) hμ_ge d)

private lemma macroCost_ge_one {c : ℝ} (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2)
    (u v : AltClass) : 1 ≤ macroCost c u v := by
  obtain ⟨hc1, _, _, _, hμ_ge1, _, _⟩ := macro_param_bounds hρ hc2
  unfold macroCost
  split_ifs with h0 h1
  · exact le_rfl
  · exact one_le_mul_of_one_le_of_one_le hc1.le (one_le_pow₀ hμ_ge1)
  · exact one_le_mul_of_one_le_of_one_le hμ_ge1 (one_le_pow₀ hμ_ge1)

private lemma macroCost_mono {c : ℝ} (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2)
    {u₁ v₁ u₂ v₂ : AltClass} (hs : macroSteps u₁ v₁ ≤ macroSteps u₂ v₂)
    (hlev : v₁.level ≤ 1 → v₂.level ≤ 1) :
    macroCost c u₁ v₁ ≤ macroCost c u₂ v₂ := by
  obtain ⟨hc1, _, _, _, hμ_ge1, hμ_le_c, _⟩ := macro_param_bounds hρ hc2
  by_cases h0 : macroSteps u₁ v₁ = 0
  · rw [macroCost, ite_eq_left h0]
    exact macroCost_ge_one hρ hc2 u₂ v₂
  · unfold macroCost
    rw [ite_eq_right h0, ite_eq_right (by omega : ¬ macroSteps u₂ v₂ = 0)]
    refine mul_le_mul ?_ (pow_le_pow_right₀ hμ_ge1 (Nat.sub_le_sub_right hs 1))
      (by positivity) (by split_ifs <;> linarith)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hlev h1) h2
    · exact hμ_le_c
    · exact le_rfl

/-- Semantic satisfaction of an `AltStmt` in the model `(macroTau c, macroCost c)`. -/
private def macroModelSatisfies (c : ℝ) : AltStmt → Prop
  | .speedup k τ => macroTau c k ≤ τ
  | .incl u v g => macroCost c u v ≤ g
  | .contradiction => False

/-- Derivability in `AltTradingMacroDerives` is antitone in the exponent `c > 0`: any derivation at
a larger exponent `c' ≥ c` yields a derivation of the same statement at `c` (and every derived
exponent in `.speedup` or `.incl` is strictly positive). -/
private lemma altTradingMacroDerives_anti {c c' : ℝ} (hc0 : 0 < c) (hcc' : c ≤ c') :
    ∀ {s : AltStmt}, AltTradingMacroDerives c' s →
      match s with
      | .speedup k τ => 0 < τ ∧ AltTradingMacroDerives c (.speedup k τ)
      | .incl u v g => 0 < g ∧ AltTradingMacroDerives c (.incl u v g)
      | .contradiction => AltTradingMacroDerives c .contradiction := by
  intro s hd
  have hc'0 : 0 < c' := lt_of_lt_of_le hc0 hcc'
  induction hd with
  | kannan => exact ⟨by norm_num, .kannan⟩
  | speedup_mono_level _ ih => exact ⟨ih.1, .speedup_mono_level ih.2⟩
  | speedup_mono_exp _ hle ih => exact ⟨lt_of_lt_of_le ih.1 hle, .speedup_mono_exp ih.2 hle⟩
  | block_split_pure hk hτ _ ih =>
    exact ⟨div_pos hτ (by linarith), .block_split_pure hk hτ ih.2⟩
  | @golden_ratio_step τ hτ _ ih =>
    refine ⟨by positivity, .speedup_mono_exp (.golden_ratio_step hτ ih.2) ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  | slowdown_after_split hk hl hτ _ _ ihS ihI =>
    exact ⟨mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (div_pos hτ (by linarith)),
      .slowdown_after_split hk hl hτ ihS.2 ihI.2⟩
  | incl_refl hu => exact ⟨one_pos, .incl_refl hu⟩
  | incl_lift hk => exact ⟨one_pos, .incl_lift hk⟩
  | incl_elim_inner hk => exact ⟨hc'0, .incl_mono (.incl_elim_inner hk) hcc'⟩
  | incl_tisp_one hx _ ih =>
    exact ⟨mul_pos hc'0 ih.1, .incl_mono (.incl_tisp_one hx ih.2)
      (mul_le_mul_of_nonneg_right hcc' ih.1.le)⟩
  | incl_tisp_higher hx hk _ _ ihI ihS =>
    exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
      .incl_mono (.incl_tisp_higher hx hk ihI.2 ihS.2)
        (max_le_max_left 1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcc' ihI.1.le) ihS.1.le))⟩
  | incl_prefix_same hk hl _ ih =>
    exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 _), .incl_prefix_same hk hl ih.2⟩
  | incl_prefix_opp hk hl _ ih =>
    exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 _), .incl_prefix_opp hk hl ih.2⟩
  | incl_dual _ ih => exact ⟨ih.1, .incl_dual ih.2⟩
  | incl_trans _ _ ih1 ih2 => exact ⟨mul_pos ih1.1 ih2.1, .incl_trans ih1.2 ih2.2⟩
  | incl_mono _ hle ih => exact ⟨lt_of_lt_of_le ih.1 hle, .incl_mono ih.2 hle⟩
  | contradiction_of_speedup hk _ _ hlt ihS ihI =>
    exact .contradiction_of_speedup hk ihS.2 ihI.2
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcc' ihS.1.le) ihI.1.le) hlt)
  | contradiction_of_self hu _ hlt ih => exact .contradiction_of_self hu ih.2 hlt

private theorem macroTau_succ_le_div {c τ : ℝ} (hc1 : 1 < c) {k : ℕ} (hk : 2 ≤ k) (hτ : 0 < τ)
    (ih : macroTau c k ≤ τ) : macroTau c (k + 1) ≤ τ / (1 + τ) := by
  have hstep : macroTau c (k + 1) = macroTau c k / (1 + macroTau c k) := by
    set β : ℝ := (c - 1) / c
    have hβ_pos : 0 < β := div_pos (by linarith) (by linarith)
    unfold macroTau
    rw [ite_eq_right (by omega : ¬ k ≤ 1), ite_eq_right (by omega : ¬ k + 1 ≤ 1),
      show ((k + 1 - 2 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) + 1 by
        exact_mod_cast (by omega : k + 1 - 2 = (k - 2) + 1)]
    have hden1 : (0 : ℝ) < 1 + ((k - 2 : ℕ) : ℝ) * β := by positivity
    have hden2 : (0 : ℝ) < 1 + (((k - 2 : ℕ) : ℝ) + 1) * β := by positivity
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hstep, div_le_div_iff₀ (by linarith [macroTau_pos hc1 k]) (by linarith)]
  nlinarith

private theorem macroModel_slowdown_after_split {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2)
    {k l : ℕ} {τ g : ℝ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hτ : 0 < τ)
    (ihS : macroTau c k ≤ τ)
    (ihI : macroCost c ⟨.pi, k⟩ ⟨.sigma, l⟩ ≤ g) :
    macroTau c l ≤ max 1 g * (τ / (1 + τ)) := by
  obtain ⟨hc1, hβ_pos, -, -, -, -, -⟩ := macro_param_bounds hρ hc2
  set β : ℝ := (c - 1) / c
  set μ : ℝ := c * (c - 1)
  have hmono : macroTau c (k + 1) ≤ τ / (1 + τ) := macroTau_succ_le_div hc1 hk hτ ihS
  by_cases hkl : k < l
  · have hpos : 0 ≤ τ / (1 + τ) := div_nonneg hτ.le (by linarith)
    calc macroTau c l ≤ macroTau c (k + 1) := macroTau_anti hc1 (by omega)
      _ ≤ τ / (1 + τ) := hmono
      _ ≤ max 1 g * (τ / (1 + τ)) := le_mul_of_one_le_left hpos (le_max_left 1 g)
  · have hg_lb : μ ^ (k - l + 1) ≤ g := by
      have hst : macroSteps ⟨.pi, k⟩ ⟨.sigma, l⟩ = k - l + 1 := by
        simp [macroSteps, show ¬ k < l by omega]
      unfold macroCost at ihI
      rw [hst, ite_eq_right (by omega), ite_eq_right (by omega : ¬ l ≤ 1), ← pow_succ'] at ihI
      simpa only [Nat.add_sub_cancel] using ihI
    have hratio : macroTau c l ≤ (1 + ((k - l + 1 : ℕ) : ℝ) * β) * macroTau c (k + 1) := by
      unfold macroTau
      rw [ite_eq_right (by omega : ¬ l ≤ 1), ite_eq_right (by omega : ¬ k + 1 ≤ 1)]
      change β / (1 + ((l - 2 : ℕ) : ℝ) * β) ≤
        (1 + ((k - l + 1 : ℕ) : ℝ) * β) * (β / (1 + ((k + 1 - 2 : ℕ) : ℝ) * β))
      rw [show ((k + 1 - 2 : ℕ) : ℝ) = ((l - 2 : ℕ) : ℝ) + ((k - l + 1 : ℕ) : ℝ) by
            exact_mod_cast (by omega : k + 1 - 2 = (l - 2) + (k - l + 1)),
        ← mul_div_assoc (1 + ((k - l + 1 : ℕ) : ℝ) * β),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ ((l - 2 : ℕ) : ℝ) * ((k - l + 1 : ℕ) : ℝ) * β ^ 2 := by positivity
      nlinarith [hβ_pos]
    have hpos : 0 ≤ macroTau c (k + 1) := (macroTau_pos hc1 (k + 1)).le
    calc macroTau c l ≤ (1 + ((k - l + 1 : ℕ) : ℝ) * β) * macroTau c (k + 1) := hratio
      _ ≤ μ ^ (k - l + 1) * macroTau c (k + 1) :=
          mul_le_mul_of_nonneg_right (one_add_mul_le_mu_pow hρ hc2 (k - l + 1)) hpos
      _ ≤ max 1 g * (τ / (1 + τ)) :=
          mul_le_mul (hg_lb.trans (le_max_right 1 g)) hmono hpos
            (le_trans zero_le_one (le_max_left 1 g))

private theorem macro_mu_pow_le_speedup_mul {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) {k m d : ℕ}
    (hk : 2 ≤ k) (hd : d + (k - 2) ≤ m + 1) :
    (c * (c - 1)) ^ d ≤ c * (c * (c * (c - 1)) ^ m) * macroTau c k := by
  obtain ⟨_, hβ_pos, _, _, hμ_ge1, _, hμ_eq_c2β⟩ := macro_param_bounds hρ hc2
  set β : ℝ := (c - 1) / c
  set μ : ℝ := c * (c - 1)
  rw [macroTau, ite_eq_right (by omega : ¬ k ≤ 1)]
  have hden : (0 : ℝ) < 1 + ((k - 2 : ℕ) : ℝ) * β := by positivity
  rw [show c * (c * μ ^ m) * (β / (1 + ((k - 2 : ℕ) : ℝ) * β)) =
      (c ^ 2 * β * μ ^ m) / (1 + ((k - 2 : ℕ) : ℝ) * β) by ring,
    ← hμ_eq_c2β, ← pow_succ', le_div_iff₀ hden]
  calc μ ^ d * (1 + ((k - 2 : ℕ) : ℝ) * β)
      ≤ μ ^ d * μ ^ (k - 2) :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_mu_pow hρ hc2 (k - 2)) (by positivity)
    _ = μ ^ (d + (k - 2)) := (pow_add _ _ _).symm
    _ ≤ μ ^ (m + 1) := pow_le_pow_right₀ hμ_ge1 hd

private theorem macroModel_incl_tisp_higher {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2)
    {x : AltClass} {p₁ p₂ : AltPolarity} {k : ℕ} {a τ : ℝ}
    (hk : 2 ≤ k) (ha : macroCost c x ⟨p₁, 1⟩ ≤ a) (hτ_lb : macroTau c k ≤ τ) :
    macroCost c x ⟨p₂, k⟩ ≤ max 1 (c * a * τ) := by
  obtain ⟨hc1, _, _, _, hμ_ge1, _, _⟩ := macro_param_bounds hρ hc2
  have hc0 : 0 < c := by linarith
  set μ : ℝ := c * (c - 1)
  by_cases h0 : macroSteps x ⟨p₂, k⟩ = 0
  · rw [macroCost, ite_eq_left h0]
    exact le_max_left 1 _
  · have hge_k : k ≤ x.level := by grind [macroSteps]
    have ha_lb : c * μ ^ (x.level - 2) ≤ a := by
      have hst : x.level - 1 ≤ macroSteps x ⟨p₁, 1⟩ := by grind [macroSteps]
      unfold macroCost at ha
      rw [ite_eq_right (by omega), ite_eq_left le_rfl] at ha
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ_ge1 (by omega)) hc0.le).trans ha
    have hcost_le : macroCost c x ⟨p₂, k⟩ ≤ μ ^ (x.level - k + 1) := by
      have hst : macroSteps x ⟨p₂, k⟩ ≤ x.level - k + 1 := by grind [macroSteps]
      unfold macroCost
      rw [ite_eq_right h0, ite_eq_right (by omega : ¬ k ≤ 1), ← pow_succ',
        Nat.sub_add_cancel (by omega)]
      exact pow_le_pow_right₀ hμ_ge1 hst
    have ha_pos : 0 ≤ a := le_trans (by positivity) ha_lb
    calc macroCost c x ⟨p₂, k⟩ ≤ μ ^ (x.level - k + 1) := hcost_le
      _ ≤ c * (c * μ ^ (x.level - 2)) * macroTau c k :=
          macro_mu_pow_le_speedup_mul hρ hc2 hk (by omega)
      _ ≤ c * a * τ :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha_lb hc0.le) hτ_lb
            (macroTau_pos hc1 k).le (mul_nonneg hc0.le ha_pos)
      _ ≤ max 1 (c * a * τ) := le_max_right 1 _

private theorem macroCost_triangle {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) {u w v : AltClass} :
    macroCost c u v ≤ macroCost c u w * macroCost c w v := by
  obtain ⟨hc1, _, _, _, hμ_ge1, hμ_le_c, _⟩ := macro_param_bounds hρ hc2
  set μ : ℝ := c * (c - 1)
  have h1 := macroCost_ge_one hρ hc2 u w
  have h2 := macroCost_ge_one hρ hc2 w v
  have htri := macroSteps_triangle u w v
  by_cases huv : macroSteps u v = 0
  · rw [macroCost, ite_eq_left huv]
    nlinarith
  · by_cases huw : macroSteps u w = 0
    · nlinarith [macroCost_mono hρ hc2 (show macroSteps u v ≤ macroSteps w v by omega) id]
    · by_cases hwv : macroSteps w v = 0
      · nlinarith [macroCost_mono hρ hc2 (show macroSteps u v ≤ macroSteps u w by omega)
          (by grind [macroSteps])]
      · unfold macroCost
        rw [ite_eq_right huv, ite_eq_right huw, ite_eq_right hwv]
        set αv : ℝ := if v.level ≤ 1 then c else μ
        set αw : ℝ := if w.level ≤ 1 then c else μ
        have hαv_nn : 0 ≤ αv := by dsimp only [αv]; split_ifs <;> linarith
        have hμ_le_αw : μ ≤ αw := by dsimp only [αw]; split_ifs <;> linarith
        have hpow : μ ^ (macroSteps u v - 1) ≤
            μ * (μ ^ (macroSteps u w - 1) * μ ^ (macroSteps w v - 1)) := by
          refine (pow_le_pow_right₀ hμ_ge1 (by omega :
            macroSteps u v - 1 ≤ (macroSteps u w - 1) + (macroSteps w v - 1) + 1)).trans_eq ?_
          rw [pow_succ, pow_add]
          ring
        have hstep : μ * (μ ^ (macroSteps u w - 1) * μ ^ (macroSteps w v - 1)) ≤
            αw * (μ ^ (macroSteps u w - 1) * μ ^ (macroSteps w v - 1)) :=
          mul_le_mul_of_nonneg_right hμ_le_αw (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left (hpow.trans hstep) hαv_nn]

/-- Soundness of `(macroTau c, macroCost c)` on `c ∈ [2 * Real.cos (Real.pi / 7), 2)`. -/
private theorem not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le_of_lt_two {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) :
    ¬ AltTradingMacroDerives c .contradiction := by
  obtain ⟨hc1, _, _, _, _, hμ_le_c, _⟩ := macro_param_bounds hρ hc2
  have hc0 : 0 < c := by linarith
  have hτ2 : macroTau c 2 = (c - 1) / c := by simp [macroTau]
  have hle_c {u v : AltClass} (h : macroSteps u v ≤ 1) : macroCost c u v ≤ c := by
    unfold macroCost
    split_ifs <;> simp [show macroSteps u v - 1 = 0 by omega, hc1.le, hμ_le_c]
  suffices hsound : ∀ {s : AltStmt}, AltTradingMacroDerives c s → macroModelSatisfies c s from
    fun h => hsound h
  intro s hder
  induction hder with
  | kannan =>
    dsimp only [macroModelSatisfies]
    rw [hτ2, div_le_div_iff₀ hc0 two_pos]
    linarith
  | speedup_mono_level _ ih => exact (macroTau_anti hc1 (Nat.le_succ _)).trans ih
  | speedup_mono_exp _ hle ih => exact ih.trans hle
  | block_split_pure hk hτ _ ih => exact macroTau_succ_le_div hc1 hk hτ ih
  | golden_ratio_step hτ _ ih =>
    dsimp only [macroModelSatisfies] at ih ⊢
    rw [hτ2] at ih ⊢
    rw [div_le_div_iff₀ hc0 (by positivity)]
    nlinarith [(div_le_iff₀ hc0).mp ih]
  | slowdown_after_split hk hl hτ _ _ ihS ihI =>
    exact macroModel_slowdown_after_split hρ hc2 hk hl hτ ihS ihI
  | incl_refl _ => simp [macroModelSatisfies, macroCost, macroSteps]
  | incl_lift _ => simp [macroModelSatisfies, macroCost, macroSteps]
  | incl_elim_inner _ => exact hle_c (by grind [macroSteps])
  | @incl_tisp_one x p₁ p₂ _ _ _ ih =>
    have h12 : macroCost c ⟨p₁, 1⟩ ⟨p₂, 1⟩ ≤ c := hle_c (by grind [macroSteps])
    have hle := (macroCost_triangle hρ hc2 (w := ⟨p₁, 1⟩)).trans
      (mul_le_mul ih h12 (zero_le_one.trans (macroCost_ge_one hρ hc2 _ _))
        (zero_le_one.trans ((macroCost_ge_one hρ hc2 x ⟨p₁, 1⟩).trans ih)))
    dsimp only [macroModelSatisfies]
    linarith
  | incl_tisp_higher _ hk _ _ ihA ihT =>
    exact macroModel_incl_tisp_higher hρ hc2 hk ihA ihT
  | incl_prefix_same _ _ _ ih =>
    exact ((macroCost_mono hρ hc2 (by grind [macroSteps]) id).trans ih).trans (le_max_right _ _)
  | incl_prefix_opp _ hl _ ih =>
    exact ((macroCost_mono hρ hc2 (by grind [macroSteps]) (by grind)).trans ih).trans
      (le_max_right _ _)
  | incl_dual _ ih => simpa only [macroModelSatisfies, macroCost_dual] using ih
  | @incl_trans u w v _ _ _ _ ih1 ih2 =>
    exact (macroCost_triangle hρ hc2 (w := w)).trans
      (mul_le_mul ih1 ih2 (zero_le_one.trans (macroCost_ge_one hρ hc2 w v))
        (zero_le_one.trans ((macroCost_ge_one hρ hc2 u w).trans ih1)))
  | incl_mono _ hle ih => exact ih.trans hle
  | @contradiction_of_speedup k τ g hk _ _ hlt ihS ihI =>
    have hprod_ge1 : 1 ≤ c * macroTau c k * macroCost c ⟨.sigma, k⟩ ⟨.sigma, 1⟩ := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp [macroTau, macroCost, macroSteps, hc1.le]
      · have hg_eq : macroCost c ⟨.sigma, k⟩ ⟨.sigma, 1⟩ = c * (c * (c - 1)) ^ (k - 2) := by
          unfold macroCost
          rw [show macroSteps ⟨.sigma, k⟩ ⟨.sigma, 1⟩ = k - 1 by grind [macroSteps],
            ite_eq_right (by omega), ite_eq_left le_rfl, show k - 1 - 1 = k - 2 by omega]
        rw [hg_eq, mul_right_comm]
        simpa only [pow_zero] using macro_mu_pow_le_speedup_mul hρ hc2 hk2 (d := 0) (m := k - 2)
          (by omega)
    have hmul_le : c * macroTau c k * macroCost c ⟨.sigma, k⟩ ⟨.sigma, 1⟩ ≤ c * τ * g :=
      mul_le_mul (mul_le_mul_of_nonneg_left ihS hc0.le) ihI
        (zero_le_one.trans (macroCost_ge_one hρ hc2 _ _))
        (mul_nonneg hc0.le ((macroTau_pos hc1 k).le.trans ihS))
    linarith
  | @contradiction_of_self _ g _ _ hlt ih =>
    have h1 : 1 ≤ g := by simpa [macroModelSatisfies, macroCost, macroSteps] using ih
    linarith

/-- **Macro-calculus `2 cos(π / 7)` barrier (original 18-rule one-scalar calculus, not the full
[BussWilliams2015] annotated class-expression theorem):** for every
`c ≥ 2 * Real.cos (Real.pi / 7)`, no finite derivation in `AltTradingMacroDerives c` derives
`.contradiction`. Inspired by [BussWilliams2015], but neither an embedding of [BussWilliams2015]
annotated class-expression derivations nor semantic soundness in `TISP`/`NTIME`/`SigmaTwoTIME` is
proved here (tracked in #12077). -/
theorem not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) :
    ¬ AltTradingMacroDerives c .contradiction := fun hcontra =>
  not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le_of_lt_two le_rfl
    two_cos_pi_div_seven_lt_two
    (altTradingMacroDerives_anti (by linarith [three_halves_lt_two_cos_pi_div_seven]) hρ hcontra)

/-! ### Part 4: Macro-calculus derivability below `2 cos(π / 7)` and exact biconditional -/

private theorem exists_goldenRatio_speedup_contract {c : ℝ} (hc1 : 1 < c)
    (hcub : c ^ 3 - c ^ 2 - 2 * c + 1 < 0) :
    ∃ τ : ℝ, 0 < τ ∧ AltTradingMacroDerives c (.speedup 2 τ) ∧ c ^ 2 * τ < 1 + τ := by
  have hc0 : 0 < c := by linarith
  let a : ℕ → ℝ := Nat.rec (1 / 2) fun _ x => (c * x) / (1 + c * x)
  have ha_pos : ∀ j, 0 < a j := fun j => by
    induction j with
    | zero => norm_num [a]
    | succ j ih => dsimp only [a]; positivity
  have ha_der : ∀ j, AltTradingMacroDerives c (.speedup 2 (a j)) := fun j => by
    induction j with
    | zero => exact .kannan
    | succ j ih => exact .golden_ratio_step (ha_pos j) ih
  have ha_closed (j : ℕ) : 1 / a j - c / (c - 1) = (1 / c) ^ j * (2 - c / (c - 1)) := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      have hstep : 1 / a (j + 1) - c / (c - 1) = (1 / c) * (1 / a j - c / (c - 1)) := by
        have hden : 1 + c * a j ≠ 0 := by linarith [mul_pos hc0 (ha_pos j)]
        change 1 / ((c * a j) / (1 + c * a j)) - c / (c - 1) = _
        field_simp [(ha_pos j).ne', hc0.ne', show c - 1 ≠ 0 by linarith, hden]
        ring
      rw [hstep, ih, pow_succ']
      ring
  have hgap : (c ^ 2 - 1) < c / (c - 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hc1).eventually_gt_atTop
      (|2 - c / (c - 1)| / (c / (c - 1) - (c ^ 2 - 1))))
  have h3 : |(1 / c) ^ j₀ * (2 - c / (c - 1))| < c / (c - 1) - (c ^ 2 - 1) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / c) ^ j₀), one_div, inv_pow,
      inv_mul_lt_iff₀ (pow_pos hc0 j₀)]
    exact (div_lt_iff₀ (sub_pos.mpr hgap)).mp (hj₀ j₀ le_rfl)
  have h_inv_gt : c ^ 2 - 1 < 1 / a j₀ := by linarith [(abs_lt.mp h3).1, ha_closed j₀]
  exact ⟨a j₀, ha_pos j₀, ha_der j₀, by linarith [(lt_div_iff₀ (ha_pos j₀)).mp h_inv_gt]⟩

private theorem altTradingMacro_refutes_of_contract {c τ₀ : ℝ} (hc0 : 0 < c) (hτ₀ : 0 < τ₀)
    (hder₀ : AltTradingMacroDerives c (.speedup 2 τ₀)) (hcontract : c ^ 2 * τ₀ < 1 + τ₀) :
    AltTradingMacroDerives c .contradiction := by
  let b : ℕ → ℝ := Nat.rec τ₀ fun _ x => max 1 (c ^ 2 * x) * (x / (1 + x))
  have hb_pos : ∀ k, 0 < b k := fun k => by
    induction k with
    | zero => exact hτ₀
    | succ k ih =>
      exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (div_pos ih (by linarith))
  have hb_der : ∀ k, AltTradingMacroDerives c (.speedup 2 (b k)) := fun k => by
    induction k with
    | zero => exact hder₀
    | succ k ih =>
      have hP2 : AltTradingMacroDerives c (.incl ⟨.pi, 2⟩ ⟨.sigma, 2⟩ (max 1 (c ^ 2 * b k))) := by
        simpa only [sq] using AltTradingMacroDerives.incl_tisp_higher (by decide) le_rfl
          (.incl_elim_inner le_rfl) ih
      simpa only [max_eq_right (le_max_left 1 (c ^ 2 * b k))] using
        AltTradingMacroDerives.slowdown_after_split le_rfl le_rfl (hb_pos k) ih hP2
  set ρ₀ : ℝ := c ^ 2 * b 0 / (1 + b 0)
  have hρ₀_pos : 0 < ρ₀ := div_pos (mul_pos (sq_pos_of_pos hc0) (hb_pos 0)) (by linarith [hb_pos 0])
  have hρ₀_lt1 : ρ₀ < 1 := (div_lt_one (by linarith [hb_pos 0])).mpr hcontract
  have hcontra_if (k : ℕ) (hk : c ^ 2 * b k < 1) : AltTradingMacroDerives c .contradiction :=
    .contradiction_of_speedup (by decide) (hb_der k) (.incl_elim_inner le_rfl) (by linarith)
  by_contra hno
  have hb_mono_le : ∀ k, b k ≤ ρ₀ ^ k * b 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hbk_le_b0 : b k ≤ b 0 := by
        nlinarith [pow_le_one₀ (n := k) hρ₀_pos.le hρ₀_lt1.le, hb_pos 0]
      have hge : 1 ≤ c ^ 2 * b k := le_of_not_gt fun hlt => hno (hcontra_if k hlt)
      have hstep_eq : b (k + 1) = (c ^ 2 * b k / (1 + b k)) * b k := by
        change max 1 (c ^ 2 * b k) * (b k / (1 + b k)) = _
        rw [max_eq_right hge]
        ring
      have hfrac_le : c ^ 2 * b k / (1 + b k) ≤ ρ₀ := by
        rw [div_le_div_iff₀ (by linarith [hb_pos k]) (by linarith [hb_pos 0])]
        nlinarith [sq_pos_of_pos hc0]
      rw [hstep_eq, pow_succ' ρ₀ k]
      exact (mul_le_mul hfrac_le ih (hb_pos k).le hρ₀_pos.le).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hρ₀_pos).mpr hρ₀_lt1)).eventually_gt_atTop
      (c ^ 2 * b 0))
  have hK_prod : ρ₀ ^ K * (c ^ 2 * b 0) < 1 := by
    have hK1 : c ^ 2 * b 0 < (ρ₀ ^ K)⁻¹ := by simpa only [inv_pow] using hK K le_rfl
    simpa only [mul_inv_cancel₀ (pow_pos hρ₀_pos K).ne'] using
      mul_lt_mul_of_pos_left hK1 (pow_pos hρ₀_pos K)
  exact hno (hcontra_if K (by nlinarith [hb_mono_le K, sq_nonneg c]))

/-- **Derivability in `AltTradingMacroDerives c` below `2 * Real.cos (Real.pi / 7)` (not a lower
bound: semantic soundness in `TISP`/`NTIME` is tracked in #12077):**
for every `c < 2 * Real.cos (Real.pi / 7)`, `AltTradingMacroDerives c` derives `.contradiction`
in finitely many steps (directly for `c ≤ 1`, and for `1 < c < 2 * Real.cos (Real.pi / 7)` by
combining golden-ratio speedup convergence to `(c - 1) / c` with Williams's `Σ₂ ↔ Π₂`
slowdown-after-split recurrence `β_{k+1} = c² β_k² / (1 + β_k)`). -/
theorem altTradingMacro_refutes_of_lt_two_cos_pi_div_seven {c : ℝ}
    (hc_lt : c < 2 * Real.cos (Real.pi / 7)) :
    AltTradingMacroDerives c .contradiction := by
  by_cases hc1 : 1 < c
  · obtain ⟨τ₀, hτ₀, hder₀, hcontract⟩ := exists_goldenRatio_speedup_contract hc1
      ((cubic_neg_iff_lt_two_cos_pi_div_seven hc1.le).mpr hc_lt)
    exact altTradingMacro_refutes_of_contract (by linarith) hτ₀ hder₀ hcontract
  · by_cases hc0 : 0 ≤ c
    · exact .contradiction_of_speedup (by decide) .kannan (.incl_elim_inner le_rfl) (by nlinarith)
    · exact .contradiction_of_self (u := ⟨.sigma, 1⟩) le_rfl
        (.incl_tisp_one le_rfl (.incl_refl le_rfl)) (by linarith)

/-- **Exact `2 cos(π / 7)` phase transition for the original 18-rule macro calculus
`AltTradingMacroDerives` (not the full [BussWilliams2015] annotated class-expression theorem):**
for every `c : ℝ`, `AltTradingMacroDerives c .contradiction ↔ c < 2 * Real.cos (Real.pi / 7)`.
Inspired by [BussWilliams2015]; no embedding of [BussWilliams2015] derivations or semantic
soundness in `TISP`/`NTIME`/`SigmaTwoTIME` is proved here (tracked in #12077). -/
theorem altTradingMacro_refutes_iff_lt_two_cos_pi_div_seven (c : ℝ) :
    AltTradingMacroDerives c .contradiction ↔ c < 2 * Real.cos (Real.pi / 7) :=
  ⟨fun h => lt_of_not_ge fun hge => not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le hge h,
   altTradingMacro_refutes_of_lt_two_cos_pi_div_seven⟩

end Cslib.Complexity
