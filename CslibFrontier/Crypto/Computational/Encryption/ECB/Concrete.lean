/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.ECB
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Query-bounded concrete security for ECB

Query-only concrete counterparts and sharp query-count boundaries complementing Theorem 4.1 in
`CslibFrontier.Crypto.Computational.Encryption.ECB` and
`CslibFrontier.Crypto.Primitives.BlockCipher.ECB`.

Because `Game.WithinQueries` bounds neither running time nor adversary description size (`#5285`),
a word-level `BlockCipher E` with `E.keyLen n ≤ E.blockLen n` cannot satisfy any non-trivial
(`2 * εPRP n q < 1`) query-only PRP bound at multi-block query budgets `2 ≤ q` whenever
`2 ≤ E.blockLen n`: the explicit `2`-query key-enumeration distinguisher
`BlockCipher.prpKeyEnumDistinguisher E` (in
`CslibFrontier.Crypto.Computational.PseudorandomPermutation.Concrete`) forces
`1 - 2 / 2 ^ E.blockLen n ≤ εPRP n q` (`BlockCipher.prpAdvantage_prpKeyEnumDistinguisher_ge`,
`BlockCipher.not_prp_indistinguishableWithin_queries_of_keyLen_le_blockLen`).

Consequently, query-only concrete ECB security splits cleanly into two non-vacuous regimes:

* `BlockCipher.ecb_indistinguishableWithin_oneQuery`: for any word-level `BlockCipher E` and
  single-block cap `∀ n, ℓ n ≤ 1`, a `≤ 1`-query PRP bound `εPRP` implies one-time semantic
  security on `E.ecbAdmissible ℓ` with advantage at most `2 * εPRP n (ℓ n)`. This is sharp for
  short-key block ciphers (`E.keyLen = E.blockLen = id`): key-XOR achieves `εPRP = 0`, whereas
  `2 ≤ ℓ n` collapses under `Game.WithinQueries`.
* `ECB.indistinguishableWithin_queries`: for a general finite keyed permutation family
  `E : ∀ n, Key n → Equiv.Perm (D n)` (arbitrary key space `Key n`, including an ideal random
  permutation `Key n = Equiv.Perm (D n)` with `εPRP = 0`), any `q`-query PRP bound `εPRP n q`
  transfers to multi-block one-time ECB security on `ECB.distinctAdmissible (ℓ n)` with advantage
  at most `2 * εPRP n (ℓ n)`.

For multi-block computational security of word-level `BlockCipher`s, use the uniform strict
oracle-PPT Theorem 4.1 (`BlockCipher.PRP.ecb_demOneTimeKeyINDCPAOn`) and the exact pointwise word
reduction identity `BlockCipher.advantage_demKeyGameOn_ecbEncrypt` in
`CslibFrontier.Crypto.Computational.Encryption.ECB` (finite-control oracle predicates are tracked
in `#5285`).

When repeated blocks are allowed (`2 ≤ ℓ n`), the two-block attack refutes every bound below `1`:
compose `Game.IndistinguishableWithin.not_of_lt` with
`BlockCipher.advantage_demKeyGameOn_ecbTwoBlockAdversary` (or `ECB.advantage_twoBlockAdversary`).

## Main results

* `Cslib.Crypto.BlockCipher.ecb_indistinguishableWithin_oneQuery`: sharp single-block (`ℓ n ≤ 1`)
  query-only concrete ECB bound for word-level `BlockCipher`s.
* `Cslib.Crypto.ECB.indistinguishableWithin_queries`: multi-block query-only concrete ECB bound
  for general finite keyed permutation families.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], version 0.6,
  §4.1.4 and Theorem 4.1 (pp. 102–106).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

namespace BlockCipher

/-- Single-block (`ℓ n ≤ 1`) query-only concrete security for word-level ECB (no running-time
bound; counterpart of single-block semantic security in [BonehShoup2023], §4.1.4, pp. 102, 104):
against a block cipher whose `≤ 1`-query PRP advantage is at most `εPRP n q`, every one-time
adversary against ECB on `E.ecbAdmissible ℓ` has advantage at most `2 * εPRP n (ℓ n)`.

The query cap `q ≤ 1` is sharp for short-key `BlockCipher`s (`E.keyLen n ≤ E.blockLen n`): at
`q ≤ 1`, key-XOR satisfies `εPRP = 0`, whereas at every `2 ≤ q` with `2 ≤ E.blockLen n`,
`BlockCipher.prpKeyEnumDistinguisher` (in `PseudorandomPermutation.Concrete`) forces
`1 ≤ 2 * εPRP n q` under time-unbounded `Game.WithinQueries`. -/
theorem ecb_indistinguishableWithin_oneQuery
    (E : BlockCipher) (ℓ : ℕ → ℕ) (hℓ : ∀ n, ℓ n ≤ 1) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (fun n q adversary => q ≤ 1 ∧ Game.WithinQueries n q adversary) εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen E.ecbEncrypt A true n))
      (fun _ (_ : Unit) _ => True) (fun n _ => 2 * εPRP n (ℓ n)) := by
  intro n _ A _
  have hvalid : E.ecbValid ℓ = E.ecbAdmissible ℓ := by
    funext k pk m₀ m₁
    exact E.ecbValid_eq_ecbAdmissible_of_le_one (hℓ k) pk m₀ m₁
  rw [← hvalid, E.advantage_demKeyGameOn_ecbEncrypt ℓ A n]
  exact mul_le_mul_of_nonneg_left
    (hPRP n (ℓ n) (E.ecbToPrpDistinguisher ℓ A)
      ⟨hℓ n, E.isQueryBounded_ecbToPrpDistinguisher ℓ A n []⟩)
    zero_le

end BlockCipher

/-- Multi-block query-only concrete security for typed ECB (`Cipher.ecb E`) over a general finite
keyed permutation family `E : ∀ n, Key n → Equiv.Perm (D n)` (arbitrary key space `Key n`,
including an ideal random permutation `Key n = Equiv.Perm (D n)`): if every `q`-query
`PRF.Adversary` has PRP advantage at most `εPRP n q`, then every one-time adversary against
`Cipher.ecb (E n)` on `ECB.distinctAdmissible (ℓ n)` has advantage at most `2 * εPRP n (ℓ n)`. -/
theorem ECB.indistinguishableWithin_queries {Key D σ : ℕ → Type}
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (E : ∀ n, Key n → Equiv.Perm (D n)) (ℓ : ℕ → ℕ) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : ∀ n q (B : PRF.Adversary (D n) (D n)),
      B.IsQueryBounded q → PRP.advantage (E n) B ≤ εPRP n q) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, TwoStage Unit (MessagePair (List (D m))) (List (D m)) Bool (σ m)) n =>
        ProbComp.eval ((Cipher.ecb (E n)).oneTimeExperiment (ProbComp.uniform (Key n))
          (ECB.distinctAdmissible (ℓ n)) (A n) false))
      (fun (A : ∀ m, TwoStage Unit (MessagePair (List (D m))) (List (D m)) Bool (σ m)) n =>
        ProbComp.eval ((Cipher.ecb (E n)).oneTimeExperiment (ProbComp.uniform (Key n))
          (ECB.distinctAdmissible (ℓ n)) (A n) true))
      (fun _ (_ : Unit) _ => True) (fun n _ => 2 * εPRP n (ℓ n)) := by
  intro n _ A _
  have hadv := ECB.advantage_eq_two_mul_prpAdvantage (E n) (ℓ n) (A n)
  dsimp only [Experiment.advantage] at hadv
  rw [hadv]
  exact mul_le_mul_of_nonneg_left
    (hPRP n (ℓ n) (ECB.reduction (ℓ n) (A n)) (ECB.isQueryBounded_reduction (ℓ n) (A n)))
    zero_le

/-! ### Private positive and boundary witnesses -/

/-- Positive multi-block non-vacuity witness: for the ideal permutation family
`Key n = Equiv.Perm (BitString n)` and multi-block cap `ℓ n = n + 2`,
`ECB.indistinguishableWithin_queries` achieves exact `0 < 1` concrete one-time ECB security. -/
private example (σ : ℕ → Type) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, TwoStage Unit (MessagePair (List (BitString m)))
          (List (BitString m)) Bool (σ m)) n =>
        ProbComp.eval ((Cipher.ecb (fun π : Equiv.Perm (BitString n) => π)).oneTimeExperiment
          (ProbComp.uniform _) (ECB.distinctAdmissible (n + 2)) (A n) false))
      (fun (A : ∀ m, TwoStage Unit (MessagePair (List (BitString m)))
          (List (BitString m)) Bool (σ m)) n =>
        ProbComp.eval ((Cipher.ecb (fun π : Equiv.Perm (BitString n) => π)).oneTimeExperiment
          (ProbComp.uniform _) (ECB.distinctAdmissible (n + 2)) (A n) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧ (0 : ℝ≥0) < 1 := by
  refine ⟨?_, zero_lt_one⟩
  simpa only [mul_zero] using
    ECB.indistinguishableWithin_queries (σ := σ)
      (fun n (π : Equiv.Perm (BitString n)) => π) (fun n => n + 2) (εPRP := fun _ _ => 0)
      fun _ _ _ _ => by
        simp [PRP.advantage, PRP.realExperiment, PRF.realExperiment, PRP.idealExperiment]

/-- Negative boundary witness: dropping the distinct-block restriction in
`ECB.indistinguishableWithin_queries` refutes every concrete bound `< 1` at `ℓ = 2`, even for an
ideal permutation on `Fin 2`. -/
private example {ε : ℕ → Unit → ℝ≥0} (hε : ε 0 () < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ _ : ℕ, TwoStage Unit (MessagePair (List (Fin 2))) (List (Fin 2)) Bool Unit) _ =>
        ProbComp.eval ((Cipher.ecb (fun π : Equiv.Perm (Fin 2) => π)).oneTimeExperiment
          (ProbComp.uniform _) (ECB.admissible 2) (A 0) false))
      (fun (A : ∀ _ : ℕ, TwoStage Unit (MessagePair (List (Fin 2))) (List (Fin 2)) Bool Unit) _ =>
        ProbComp.eval ((Cipher.ecb (fun π : Equiv.Perm (Fin 2) => π)).oneTimeExperiment
          (ProbComp.uniform _) (ECB.admissible 2) (A 0) true))
      (fun _ (_ : Unit) _ => True) ε :=
  Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => ECB.twoBlockAdversary 0 1) trivial <| by
    simpa only [Experiment.advantage] using hε.trans_eq
      (ECB.advantage_twoBlockAdversary (fun π : Equiv.Perm (Fin 2) => π)
        (ProbComp.uniform _) le_rfl (by decide)).symm

end Cslib.Crypto
