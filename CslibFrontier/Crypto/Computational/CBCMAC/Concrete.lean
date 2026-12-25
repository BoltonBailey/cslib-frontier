/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CBCMAC
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete finite-resource bounds and non-vacuity for CBC-MAC

This module packages the finite collision and length-extension results of
`CslibFrontier/Crypto/Computational/CBCMAC.lean` into a finite concrete fixed-block advantage bound
and concrete non-vacuity separation theorems via the `1`-query `cbcExtensionForger`.
For uniform `IsOraclePPT` PRF and MAC security, see
`CslibFrontier/Crypto/Computational/CBCMAC.lean`.

## Main results

* `Cslib.Crypto.advantage_cbcMac_fixedBlock_le`: finite concrete hybrid bound matching
  `CBCMAC.lean`'s certified reductions (`cbcMacToPrfDistinguisher`, `restrictLengthDistinguisher`).
* `Cslib.Crypto.isQueryBounded_cbcExtensionForger`,
  `Cslib.Crypto.not_succWithin_cbcMacFamily_of_within`,
  `Cslib.Crypto.not_succWithin_cbcMacFamily_queries`: concrete `1`-query length-extension
  non-vacuity separation against unmodified zero-IV CBC-MAC over
  `nonemptyBlockWordValid id (fun _ => 2)`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.3 (Theorem 6.2) and Section 6.4 (Theorem 6.3, Section 6.4.3).
-/

public section

namespace Cslib.Crypto

open Probability
open Cslib.Crypto.PRF (nonemptyBlockWordValid nonemptyBlockWordValid_of_length_eq)
open scoped NNReal

/-! ### Finite concrete fixed-block CBC-MAC inequality -/

/-- **Finite concrete fixed-block basic CBC-MAC PRF bound** (assuming `0 < n → 0 < ℓ n`): the
advantage of `adversary` on `ℓ n * n`-bit inputs is at most the length-preserving PRF advantage of
`cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary)` (making
at most `q * ℓ n` queries) plus `q ^ 2 * (ℓ n) ^ 2 / (2 * 2 ^ n)`. At `n = 0`, both the real and
ideal games answer every query with `[]`, giving advantage `0` unconditionally. -/
theorem advantage_cbcMac_fixedBlock_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher) {n q : ℕ}
    (hpos : 0 < n → 0 < ℓ n) (hq : (adversary n []).IsQueryBounded q) :
    Game.advantage
        (ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary n))
        (ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family
          (cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary))
          n))
        (ProbComp.eval (prfIdealGame id id
          (cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary))
          n)) +
      (q : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hreal0 :
        ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary 0) =
          ProbComp.eval ((adversary 0 []).run fun _ => pure []) := by
      have horacle :
          (fun req : Unit × List Bool =>
            (pure (prfOracle (cbcMacFamily family) 0 [] req.2) : ProbComp (List Bool))) =
            fun _ => pure [] := by
        funext req
        simp [prfOracle, cbcMacFamily, cbcMacWord, BitString.listRows]
      simp [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, horacle]
    have hideal0 :
        ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary 0) =
          ProbComp.eval ((adversary 0 []).run fun _ => pure []) := by
      have horacle (table : BitString 0 → BitString 0) :
          (fun req : Unit × List Bool =>
            (pure (randomFunctionOracle 0 table req.2) : ProbComp (List Bool))) =
            fun _ => pure [] := by
        funext req
        simp [randomFunctionOracle]
      simp [prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform, horacle]
    rw [hreal0, hideal0, Game.advantage_self]
    exact zero_le
  · have hsub := nonemptyBlockWordValid_of_length_eq (width := id) hn (hpos hn)
    rw [← eval_prfRealGameOn_restrictLengthDistinguisher (fun m => ℓ m * m)
        (fun key query hv =>
          length_cbcMacFamily hlen key query (PRF.nonemptyBlockWordValid_spec.mp hv).2.1)
        hsub adversary,
      ← eval_prfIdealGameOn_restrictLengthDistinguisher (fun m => ℓ m * m) hsub adversary]
    exact advantage_cbcMac_le hlen ℓ _
      (isQueryBounded_restrictLengthDistinguisher _ adversary hq)
      (isPrefixFreeOn_restrictLengthDistinguisher _ adversary n)

/-! ### Concrete `1`-query non-vacuity via the length-extension forger -/

/-- `cbcExtensionForger` makes at most `1` signing query. -/
theorem isQueryBounded_cbcExtensionForger (n : ℕ) : (cbcExtensionForger n []).IsQueryBounded 1 := by
  unfold cbcExtensionForger
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- `cbcExtensionForger` achieves success probability `1` against unmodified zero-IV CBC-MAC at
every positive security parameter `n ≥ 1`. -/
private theorem succProbability_cbcExtensionForger_eq_one
    {family : List Bool → List Bool → List Bool}
    {n : ℕ} (hn : 0 < n)
    (hlen : ∀ sk : List Bool, sk.length = n → n ≤ (family sk (List.replicate n false)).length) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily family)
            cbcExtensionForger n)) = 1 := by
  rw [eval_macSufCmaGameOn_cbcMacFamily_cbcExtensionForger hn hlen]
  simp [Game.succProbability]

/-- General concrete non-vacuity: unmodified zero-IV CBC-MAC on nonempty `2`-block domains fails
`Game.SuccWithin Within ε` whenever `Within` admits `cbcExtensionForger` at some `n ≥ 1` and `r`
with `ε n r < 1` and `family sk 0^n` produces at least `n` bits on `n`-bit keys. -/
theorem not_succWithin_cbcMacFamily_of_within
    {family : List Bool → List Bool → List Bool}
    {n : ℕ} (hn : 0 < n)
    (hlen : ∀ sk : List Bool, sk.length = n → n ≤ (family sk (List.replicate n false)).length)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {r : Resource} (hwr : Within n r cbcExtensionForger) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily family)
            adversary n))
      Within ε := by
  intro hsec
  have hle1 := hsec n r cbcExtensionForger hwr
  rw [succProbability_cbcExtensionForger_eq_one hn hlen] at hle1
  exact not_lt_of_ge hle1 hlt

/-- Query-bounded non-vacuity: unmodified zero-IV CBC-MAC on nonempty `2`-block domains fails
`Game.SuccWithin Game.WithinQueries` for every concrete bound `ε` strictly below `1` at some
`n ≥ 1` and `q ≥ 1` where `family sk 0^n` produces at least `n` bits on `n`-bit keys. -/
theorem not_succWithin_cbcMacFamily_queries
    {family : List Bool → List Bool → List Bool}
    {n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q)
    (hlen : ∀ sk : List Bool, sk.length = n → n ≤ (family sk (List.replicate n false)).length)
    {ε : ℕ → ℕ → ℝ≥0} (hlt : ε n q < 1) :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily family)
            adversary n))
      Game.WithinQueries ε :=
  not_succWithin_cbcMacFamily_of_within hn hlen ((isQueryBounded_cbcExtensionForger n).mono hq) hlt

end Cslib.Crypto
