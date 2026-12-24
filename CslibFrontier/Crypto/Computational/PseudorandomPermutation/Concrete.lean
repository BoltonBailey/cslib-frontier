/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.TwoQueryCollapse
public import CslibFrontier.Crypto.Computational.PseudorandomPermutation.BirthdayAttack
public import CslibFrontier.Crypto.Computational.PseudorandomPermutation.StrongSwitching
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.Negligible

/-!
# Concrete query-bounded PRP/PRF switching and birthday tightness bounds

This module equips pseudorandom permutation switching and the word-level birthday attack of
`StrongSwitching.lean` and `BirthdayAttack.lean` ([BonehShoup2023], Sections 4.1.3 and 4.4.3) with
concrete `Game.IndistinguishableWithin` bounds over `Game.WithinQueries`, together with concrete
birthday lower bounds and existential-schedule refutations:

1. **Strong PRP vs. forgetful-sampler switching (`strongPRPForgetfulGame`):** Lifts
   `advantage_strongPRPIdealGame_forgetful_le` into a query-bounded `(q, ε)`
   `Game.IndistinguishableWithin` theorem
   (`indistinguishableWithin_strongPRPIdealGame_forgetful_queries`), together with asymptotic
   `IsOraclePPT` recovery when `(2 ^ blockLen n)⁻¹` is negligible. (Section 4.1.3 of
   [BonehShoup2023] defines strong PRPs; `StrongSwitching.lean` extends the §4.4.3 switching lemma
   to bidirectional queries against `forgetfulAnswer`.)
2. **Ideal PRP/PRF switching:** Packages `advantage_prpIdealGame_prfIdealGame_le` into
   `Game.IndistinguishableWithin` over `Game.WithinQueries`
   (`indistinguishableWithin_prpIdealGame_prfIdealGame_queries`, [BonehShoup2023], Attack Game 4.3
   and Theorem 4.6).
3. **Birthday lower-bound tightness (`wordBirthdayDistinguisher`):** Proves `ℝ≥0`-valued concrete
   birthday lower bounds for arbitrary `Q : ℕ → ℕ`, uniform polynomial-time `WithinTimeAndQueries`
   realization (`withinTimeAndQueries_wordBirthdayDistinguisher`), and uniform existential-schedule
   `(t, q)` refutations where a single schedule `T` is exhibited independently of `n` and `ε`.
4. **Two-query key-enumeration collapse (`BlockCipher.prpKeyEnumDistinguisher`):** Delegates to
   `Cslib.Crypto.PRF.twoQueryKeyEnumDist` and `advantage_prpIdealGame_prfIdealGame_le` to prove a
   universal `2`-query PRP lower bound for every `BlockCipher`, refuting every non-trivial
   `Game.WithinQueries` PRP bound whenever `E.keyLen n ≤ E.blockLen n` and `2 ≤ q`.

## Main definitions

* `Cslib.Crypto.strongPRPForgetfulGame`: run of a `StrongPRPDistinguisher` against the lazy
  forgetful permutation sampler via `strongBitStringCodec`.
* `Cslib.Crypto.BlockCipher.prpKeyEnumDistinguisher`: time-unbounded `2`-query key-enumeration
  PRP distinguisher delegating to `Cslib.Crypto.PRF.twoQueryKeyEnumDist`.

## Main results

* `Cslib.Crypto.indistinguishableWithin_strongPRPIdealGame_forgetful_queries`: concrete `(q, ε)`
  bidirectional switching against `forgetfulAnswer`.
* `Cslib.Crypto.indistinguishable_strongPRPIdealGame_forgetful_of_concrete`: asymptotic recovery
  from concrete bidirectional switching.
* `Cslib.Crypto.indistinguishableWithin_prpIdealGame_prfIdealGame_queries`: concrete `(q, ε)`
  ideal PRP/PRF switching.
* `Cslib.Crypto.withinTimeAndQueries_wordBirthdayDistinguisher`: explicit `(t, q)` polynomial-time
  realization of `wordBirthdayDistinguisher` for unary polynomial-time `Q : ℕ → ℕ`.
* `Cslib.Crypto.nnReal_min_le_advantage_wordBirthdayDistinguisher`,
  `Cslib.Crypto.nnReal_min_le_prfAdvantage_wordBirthdayDistinguisher`: `ℝ≥0`-valued quadratic
  birthday lower bounds for `wordBirthdayDistinguisher` usable directly with
  `Game.IndistinguishableWithin.not_of_lt` across arbitrary `{Within}` predicates.
* `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday`,
  `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_half`,
  `Cslib.Crypto.not_indistinguishableWithin_prfRealGame_of_birthday`: uniform existential-schedule
  concrete birthday refutations in `Game.WithinTimeAndQueries`.
* `Cslib.Crypto.BlockCipher.isQueryBounded_prpKeyEnumDistinguisher`,
  `Cslib.Crypto.BlockCipher.prpAdvantage_prpKeyEnumDistinguisher_ge`,
  `Cslib.Crypto.BlockCipher.not_prp_indistinguishableWithin_queries_of_keyLen_le_blockLen`:
  `2`-query key-enumeration PRP lower bound and `Game.WithinQueries` collapse for short-key block
  ciphers.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.1.3 (p. 101) and Section 4.4.3 (Attack Game 4.3, Theorem 4.4, Theorem 4.6,
  pp. 134–136).
-/

public section

namespace Cslib.Crypto

open Probability RandomPermutation Turing.MultiTapeTM
open scoped NNReal

/-! ### Strong PRP vs. forgetful-sampler and ideal PRP/PRF switching -/

/-- Run of a bidirectional distinguisher against `RandomPermutation.forgetfulAnswer` through
`strongBitStringCodec (blockLen n)`. -/
@[expose] noncomputable def strongPRPForgetfulGame (blockLen : ℕ → ℕ)
    (adversary : StrongPRPDistinguisher) (n : ℕ) : Game :=
  (ProbOracleComp.runWith ((strongBitStringCodec (blockLen n)).functionOracle forgetfulAnswer)
    (adversary n []) []).map Prod.fst

/-- **Concrete `(q, ε)` bidirectional switching against the forgetful sampler** (generalizing
[BonehShoup2023], Section 4.4.3, to Section 4.1.3 strong-PRP bidirectional queries via
`advantage_strongPRPIdealGame_forgetful_le`). -/
theorem indistinguishableWithin_strongPRPIdealGame_forgetful_queries (blockLen : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (strongPRPIdealGame blockLen adversary n))
      (strongPRPForgetfulGame blockLen)
      Game.WithinQueries
      fun n q => (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ blockLen n)⁻¹ := by
  intro n q adversary hq
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_strongPRPIdealGame_forgetful_le blockLen adversary n q hq

/-- Asymptotic recovery: when `(2 ^ blockLen n)⁻¹` is negligible, no `IsOraclePPT` bidirectional
distinguisher tells `strongPRPIdealGame` from `strongPRPForgetfulGame`. -/
theorem indistinguishable_strongPRPIdealGame_forgetful_of_concrete {blockLen : ℕ → ℕ}
    (hneg : Negligible fun n => ((2 : ℝ≥0) ^ blockLen n)⁻¹) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (strongPRPIdealGame blockLen adversary n))
      (strongPRPForgetfulGame blockLen)
      (IsOraclePPT encBool) := by
  refine Game.Indistinguishable.of_queryBounded
    (fun n q => (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ blockLen n)⁻¹)
    (indistinguishableWithin_strongPRPIdealGame_forgetful_queries blockLen)
    fun Q hQ => by negligible

/-- **Concrete `(q, ε)` ideal PRP/PRF switching** ([BonehShoup2023], Attack Game 4.3 and
Theorem 4.6). -/
theorem indistinguishableWithin_prpIdealGame_prfIdealGame_queries (blockLen : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prpIdealGame blockLen adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame blockLen blockLen adversary n))
      Game.WithinQueries
      fun n q => (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ blockLen n)⁻¹ := by
  intro n q adversary hq
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_prpIdealGame_prfIdealGame_le blockLen adversary n q hq

/-! ### Concrete birthday lower bounds and tightness refutations -/

/-- When `blockLen` and `Q` are unary polynomial-time computable, `wordBirthdayDistinguisher
blockLen Q` admits a polynomially bounded halting schedule and satisfies `Game.WithinTimeAndQueries`
at every parameter `n`. -/
theorem withinTimeAndQueries_wordBirthdayDistinguisher {blockLen Q : ℕ → ℕ}
    (hblockLen : ComputableInPolyTime blockLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ComputesOracleInTime encBool T (wordBirthdayDistinguisher blockLen Q) ∧
      ∀ n, Game.WithinTimeAndQueries encBool n (T n 0, min (Q n) (2 ^ blockLen n))
        (wordBirthdayDistinguisher blockLen Q) := by
  obtain ⟨T, hpoly, hcomp⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
      (isOraclePPT_wordBirthdayDistinguisher hblockLen hQ)
  refine ⟨T, hpoly, hcomp, fun n => ⟨Game.withinOracleTime_iff.mpr ⟨T, le_rfl, hcomp⟩, ?_⟩⟩
  exact isQueryBounded_wordBirthdayDistinguisher blockLen Q n []

private theorem coe_birthday_lower_le (q m : ℕ) :
    min (((((q : ℝ≥0) * ((q - 1 : ℕ) : ℝ≥0)) / (4 * (2 : ℝ≥0) ^ m) : ℝ≥0) : ℝ)) 0.63 ≤
      min ((q : ℝ) * (q - 1) / (4 * (2 : ℝ) ^ m)) 0.63 := by
  refine min_le_min ?_ le_rfl
  cases q with
  | zero => simp
  | succ k => simp [add_sub_cancel_right]

/-- `ℝ≥0`-valued quadratic birthday lower bound on `wordBirthdayDistinguisher E.blockLen Q` between
`E.prpRealGame` and `prfIdealGame`. Callers refute any `{Within}` predicate via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem nnReal_min_le_advantage_wordBirthdayDistinguisher (E : BlockCipher) (Q : ℕ → ℕ) (n : ℕ) :
    min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
        ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
      (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) ≤
      Game.advantage
        (ProbComp.eval (E.prpRealGame (wordBirthdayDistinguisher E.blockLen Q) n))
        (ProbComp.eval (prfIdealGame E.blockLen E.blockLen
          (wordBirthdayDistinguisher E.blockLen Q) n)) := by
  rw [← NNReal.coe_le_coe]
  refine le_trans ?_ (min_le_advantage_wordBirthdayDistinguisher E Q n)
  simpa only [NNReal.coe_min, show ((63 / 100 : ℝ≥0) : ℝ) = 0.63 by norm_num] using
    coe_birthday_lower_le (min (Q n) (2 ^ E.blockLen n)) (E.blockLen n)

/-- `ℝ≥0`-valued quadratic birthday lower bound on `wordBirthdayDistinguisher E.blockLen Q` between
`prfRealGame` and `prfIdealGame` when `E.keyLen = id`. -/
theorem nnReal_min_le_prfAdvantage_wordBirthdayDistinguisher (E : BlockCipher)
    (hkey : E.keyLen = id) (Q : ℕ → ℕ) (n : ℕ) :
    min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
        ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
      (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame E.blockLen (fun k x => E.encrypt k.length k x)
          (wordBirthdayDistinguisher E.blockLen Q) n))
        (ProbComp.eval (prfIdealGame E.blockLen E.blockLen
          (wordBirthdayDistinguisher E.blockLen Q) n)) := by
  simpa only [eval_prpRealGame_eq_eval_prfRealGame hkey] using
    nnReal_min_le_advantage_wordBirthdayDistinguisher E Q n

/-- **Uniform existential-schedule birthday refutation for `E.prpRealGame` vs. `prfIdealGame`**
([BonehShoup2023], Section 4.4.3): exhibits one polynomially bounded halting schedule `T` (chosen
independently of `n` and `ε`) realizing `wordBirthdayDistinguisher E.blockLen Q`, refuting
`Game.WithinTimeAndQueries` indistinguishability at any `(n, ε)` whose error surface at
`(T n 0, min (Q n) (2 ^ E.blockLen n))` lies strictly below the birthday lower bound. -/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday (E : BlockCipher)
    (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ (n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0},
        ε n (T n 0, min (Q n) (2 ^ E.blockLen n)) <
          min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
              ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
            (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) →
        ¬ Game.IndistinguishableWithin
            (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
            (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
            (Game.WithinTimeAndQueries encBool) ε := by
  obtain ⟨T, hpoly, _, hw⟩ :=
    withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime hQ
  exact ⟨T, hpoly, fun n {_} hsmall =>
    Game.IndistinguishableWithin.not_of_lt n (T n 0, min (Q n) (2 ^ E.blockLen n))
      (wordBirthdayDistinguisher E.blockLen Q) (hw n)
      (lt_of_lt_of_le hsmall (nnReal_min_le_advantage_wordBirthdayDistinguisher E Q n))⟩

/-- Uniform existential-schedule constant `1 / 2` concrete birthday refutation whenever `Q` is
unary polynomial-time computable, `1 ≤ E.blockLen n`, and `2 ^ E.blockLen n ≤ Q n`. -/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_half (E : BlockCipher)
    (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ (n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0},
        1 ≤ E.blockLen n → 2 ^ E.blockLen n ≤ Q n →
        ε n (T n 0, 2 ^ E.blockLen n) < 1 / 2 →
        ¬ Game.IndistinguishableWithin
            (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
            (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
            (Game.WithinTimeAndQueries encBool) ε := by
  obtain ⟨T, hpoly, _, hw⟩ :=
    withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime hQ
  refine ⟨T, hpoly, fun n {_} hpos hQn hsmall => ?_⟩
  have hwn := hw n
  rw [min_eq_right hQn] at hwn
  exact Game.IndistinguishableWithin.not_of_lt n (T n 0, 2 ^ E.blockLen n)
    (wordBirthdayDistinguisher E.blockLen Q) hwn
    (lt_of_lt_of_le hsmall (half_le_advantage_wordBirthdayDistinguisher E Q hpos hQn))

/-- PRF-experiment counterpart of `not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday`
when `E.keyLen = id`. -/
theorem not_indistinguishableWithin_prfRealGame_of_birthday (E : BlockCipher) (hkey : E.keyLen = id)
    (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ (n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0},
        ε n (T n 0, min (Q n) (2 ^ E.blockLen n)) <
          min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
              ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
            (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) →
        ¬ Game.IndistinguishableWithin
            (fun adversary m => ProbComp.eval
              (prfRealGame E.blockLen (fun k x => E.encrypt k.length k x) adversary m))
            (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
            (Game.WithinTimeAndQueries encBool) ε := by
  obtain ⟨T, hpoly, _, hw⟩ :=
    withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime hQ
  exact ⟨T, hpoly, fun n {_} hsmall =>
    Game.IndistinguishableWithin.not_of_lt n (T n 0, min (Q n) (2 ^ E.blockLen n))
      (wordBirthdayDistinguisher E.blockLen Q) (hw n)
      (lt_of_lt_of_le hsmall (nnReal_min_le_prfAdvantage_wordBirthdayDistinguisher E hkey Q n))⟩

/-! ### Two-query key-enumeration PRP collapse under `Game.WithinQueries` -/

namespace BlockCipher

/-- Non-executable (time-unbounded) `2`-query key-enumeration PRP distinguisher: queries
`0^(blockLen n)` and `1^(blockLen n)` and decides whether some `keyLen n`-bit key maps both blocks
to the observed replies. -/
@[expose] noncomputable def prpKeyEnumDistinguisher (E : BlockCipher) : OracleDistinguisher :=
  PRF.twoQueryKeyEnumDist E.keyLen E.blockLen E.encrypt

/-- `prpKeyEnumDistinguisher E` makes at most `2` external queries on every input `(n, aux)`. -/
theorem isQueryBounded_prpKeyEnumDistinguisher (E : BlockCipher) (n : ℕ) (aux : List Bool) :
    (E.prpKeyEnumDistinguisher n aux).IsQueryBounded 2 :=
  PRF.isQueryBounded_twoQueryKeyEnumDist E.keyLen E.blockLen E.encrypt n aux

/-- **Universal `2`-query key-enumeration PRP lower bound:** for every `BlockCipher E` and security
parameter `n`, the `2`-query key-enumeration distinguisher `E.prpKeyEnumDistinguisher` achieves PRP
advantage at least `1 - (2 ^ E.keyLen n / (2 ^ E.blockLen n * 2 ^ E.blockLen n) +
1 / 2 ^ E.blockLen n)`. -/
theorem prpAdvantage_prpKeyEnumDistinguisher_ge (E : BlockCipher) (n : ℕ) :
    1 - ((2 : ℝ≥0) ^ E.keyLen n / ((2 : ℝ≥0) ^ E.blockLen n * (2 : ℝ≥0) ^ E.blockLen n) +
        1 / (2 : ℝ≥0) ^ E.blockLen n) ≤
      Game.advantage
        (ProbComp.eval (E.prpRealGame E.prpKeyEnumDistinguisher n))
        (ProbComp.eval (prpIdealGame E.blockLen E.prpKeyEnumDistinguisher n)) := by
  by_cases hb : 1 ≤ E.blockLen n
  · set b := E.blockLen n
    let c : ℝ≥0 := (2 : ℝ≥0) ^ E.keyLen n / ((2 : ℝ≥0) ^ b * (2 : ℝ≥0) ^ b)
    have hreal : ProbComp.eval (E.prpRealGame E.prpKeyEnumDistinguisher n) = PMF.pure true :=
      PRF.eval_real_twoQueryKeyEnumDist E.keyLen E.blockLen E.encrypt n
    have hprf_adv :
        1 - c ≤
          Game.advantage
            (ProbComp.eval (E.prpRealGame E.prpKeyEnumDistinguisher n))
            (ProbComp.eval (prfIdealGame E.blockLen E.blockLen E.prpKeyEnumDistinguisher n)) :=
      Game.tsub_le_advantage_of_le (by simp [hreal, Game.succProbability])
        (PRF.succProbability_prfIdealGame_twoQueryKeyEnumDist_le
          E.keyLen E.blockLen E.blockLen E.encrypt hb)
    have hswitch :
        (Game.advantage
          (ProbComp.eval (prpIdealGame E.blockLen E.prpKeyEnumDistinguisher n))
          (ProbComp.eval (prfIdealGame E.blockLen E.blockLen E.prpKeyEnumDistinguisher n)) : ℝ) ≤
          1 / (2 : ℝ) ^ b := by
      simpa only [Nat.choose_self, Nat.cast_one, one_mul, one_div] using
        advantage_prpIdealGame_prfIdealGame_le E.blockLen E.prpKeyEnumDistinguisher n 2
          (E.isQueryBounded_prpKeyEnumDistinguisher n [])
    have htri := Game.advantage_triangle
      (ProbComp.eval (E.prpRealGame E.prpKeyEnumDistinguisher n))
      (ProbComp.eval (prpIdealGame E.blockLen E.prpKeyEnumDistinguisher n))
      (ProbComp.eval (prfIdealGame E.blockLen E.blockLen E.prpKeyEnumDistinguisher n))
    by_cases hle : c + 1 / (2 : ℝ≥0) ^ b ≤ 1
    · have hcle : c ≤ 1 := le_trans le_self_add hle
      refine NNReal.coe_le_coe.mp ?_
      rw [NNReal.coe_sub hle]
      have hprf' := NNReal.coe_le_coe.mpr hprf_adv
      rw [NNReal.coe_sub hcle] at hprf'
      have htri' := NNReal.coe_le_coe.mpr htri
      push_cast at hprf' hswitch htri' ⊢
      linarith
    · rw [tsub_eq_zero_of_le (le_of_not_ge hle)]
      exact zero_le
  · have hb0 : E.blockLen n = 0 := by omega
    rw [hb0, pow_zero, one_div_one, tsub_eq_zero_of_le le_add_self]
    exact zero_le

/-- **Query-only PRP collapse for short-key block ciphers:** for every `BlockCipher E` with
`E.keyLen n ≤ E.blockLen n`, no `Game.WithinQueries` PRP bound `εPRP` can satisfy
`εPRP n q < 1 - 2 / 2 ^ E.blockLen n` at any multi-block query budget `2 ≤ q`. In particular,
whenever `2 ≤ E.blockLen n`, every `Game.WithinQueries` PRP bound forces `1 ≤ 2 * εPRP n q` (and
`1 < 3 / 2 ≤ 2 * εPRP n q` when `3 ≤ E.blockLen n`). -/
theorem not_prp_indistinguishableWithin_queries_of_keyLen_le_blockLen
    (E : BlockCipher) {εPRP : ℕ → ℕ → ℝ≥0} {n q : ℕ}
    (hkey : E.keyLen n ≤ E.blockLen n) (hq : 2 ≤ q)
    (hε : εPRP n q < 1 - 2 / (2 : ℝ≥0) ^ E.blockLen n) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
      (fun adversary m => ProbComp.eval (prpIdealGame E.blockLen adversary m))
      Game.WithinQueries εPRP := by
  have hdiv :
      (2 : ℝ≥0) ^ E.keyLen n / ((2 : ℝ≥0) ^ E.blockLen n * (2 : ℝ≥0) ^ E.blockLen n) +
        1 / (2 : ℝ≥0) ^ E.blockLen n ≤ 2 / (2 : ℝ≥0) ^ E.blockLen n := by
    have hpow : (2 : ℝ≥0) ^ E.keyLen n ≤ (2 : ℝ≥0) ^ E.blockLen n :=
      pow_le_pow_right₀ (by norm_num) hkey
    have h1 : (2 : ℝ≥0) ^ E.keyLen n / ((2 : ℝ≥0) ^ E.blockLen n * (2 : ℝ≥0) ^ E.blockLen n) ≤
        1 / (2 : ℝ≥0) ^ E.blockLen n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      gcongr
    calc _ ≤ 1 / (2 : ℝ≥0) ^ E.blockLen n + 1 / (2 : ℝ≥0) ^ E.blockLen n :=
          add_le_add_left h1 _
      _ = 2 / (2 : ℝ≥0) ^ E.blockLen n := by rw [← add_div, one_add_one_eq_two]
  exact Game.IndistinguishableWithin.not_of_lt n q E.prpKeyEnumDistinguisher
    ((E.isQueryBounded_prpKeyEnumDistinguisher n []).mono hq)
    (lt_of_lt_of_le hε ((tsub_le_tsub_left hdiv 1).trans
      (E.prpAdvantage_prpKeyEnumDistinguisher_ge n)))

end BlockCipher

end Cslib.Crypto
