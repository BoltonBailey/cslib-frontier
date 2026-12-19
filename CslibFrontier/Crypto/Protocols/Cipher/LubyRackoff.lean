/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.MultiKey
public import CslibFrontier.Crypto.Primitives.PRP.Finite
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Algebraic
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.CCAAttack
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.FourRound
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.ThreeRound
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.IID
import CslibFrontier.Tactic.GameHop

/-!
# Feistel networks and finite-group Luby–Rackoff bounds

A Feistel round ([BonehShoup2023], Section 4.5; [LubyRackoff1988]) turns an arbitrary function
`f : G → G` on an additive group `G` into a bijection `feistelRoundEquiv f : G × G ≃ G × G` mapping
`(L, R)` to `(R, L + f R)` with explicit inverse `(L', R') ↦ (R' - f L', L')` requiring no
invertibility of `f`. This umbrella module re-exports the algebraic, 3-round, 3-round CCA
separation, and 4-round strong information-theoretic submodules and proves the concrete
finite-instance keyed steps toward the three- and four-round Luby–Rackoff theorems
([BonehShoup2023], Section 4.5, Theorem 4.9; [LubyRackoff1988]), not the asymptotic oracle-PPT
theorems.

The keyed reductions here (`feistel3Reduction`, `feistel4StrongReduction`) are typed
`ProbOracleComp` programs that bound oracle queries without running-time certificates. The
word-level ciphers, certified oracle-PPT adapters (`lubyRackoffAdversary`,
`strongLubyRackoffAdversary`), and asymptotic theorems
`Cslib.Crypto.PseudorandomFunction.prp_lubyRackoffCipher` (registered `luby-rackoff-prp`) and
`Cslib.Crypto.PseudorandomFunction.strongPRP_lubyRackoff4Cipher` live in
`CslibFrontier/Crypto/Computational/LubyRackoff.lean`, which reuses the finite-group random-round
bounds exported here.

## Submodules

* `CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Algebraic`: single-round, multi-round,
  3-round, and 4-round Feistel permutations and the exponent-two swap-reversal decryption law.
* `CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.ThreeRound`: information-theoretic 3-round
  bounds with Δ-universal or uniform Round 1 and PRP/PRF switching.
* `CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.CCAAttack`: bidirectional permutation oracles
  and the 3-query chosen-ciphertext distinguisher against 3-round Feistel.
* `CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.FourRound`: information-theoretic 4-round
  strong (bidirectional) random-round collision bounds.

## Main definitions

* `Cslib.Crypto.LubyRackoff.feistel3Cipher`, `Cslib.Crypto.LubyRackoff.feistel3ChannelQuery`,
  `Cslib.Crypto.LubyRackoff.feistel3MultiKeyAdversary`,
  `Cslib.Crypto.LubyRackoff.feistel3Reduction`: the keyed three-round cipher, its three-channel
  adapter, and its hybrid PRF reductions.
* `Cslib.Crypto.LubyRackoff.feistel4Cipher`,
  `Cslib.Crypto.LubyRackoff.feistel4StrongChannelQuery`,
  `Cslib.Crypto.LubyRackoff.feistel4StrongMultiKeyAdversary`,
  `Cslib.Crypto.LubyRackoff.feistel4StrongReduction`: the keyed four-round cipher, its
  bidirectional four-channel adapter, and its hybrid PRF reductions.

## Main results

* `Cslib.Crypto.LubyRackoff.isQueryBounded_feistel3Reduction`,
  `Cslib.Crypto.LubyRackoff.isQueryBounded_feistel4StrongReduction`: the reductions make at most
  three (four) queries per query of the adversary.
* `Cslib.Crypto.LubyRackoff.advantage_feistel3RandomRounds_prfIdealExperiment_le`,
  `Cslib.Crypto.LubyRackoff.advantage_feistel3RandomRounds_prpIdealExperiment_le`,
  `Cslib.Crypto.LubyRackoff.advantage_feistel4StrongRandomRounds_strongIdealExperiment_le`: the
  random-round bounds lifted to adversaries with private coins.

## Concrete finite steps toward the Luby–Rackoff theorems

* `Cslib.Crypto.LubyRackoff.prfAdvantage_feistel3Cipher_le`,
  `Cslib.Crypto.LubyRackoff.prpAdvantage_feistel3Cipher_le`: concrete finite-instance keyed
  three-round steps toward [BonehShoup2023], Theorem 4.9, with the PRF advantages of explicit
  query-bounded hybrid reductions (asymptotic theorem:
  `Cslib.Crypto.PseudorandomFunction.prp_lubyRackoffCipher` in
  `CslibFrontier/Crypto/Computational/LubyRackoff.lean`).
* `Cslib.Crypto.LubyRackoff.strongAdvantage_feistel4Cipher_le`: concrete finite-instance keyed
  four-round step toward the strong Luby–Rackoff theorem, with the PRF advantages of explicit
  query-bounded hybrid reductions (asymptotic theorem:
  `Cslib.Crypto.PseudorandomFunction.strongPRP_lubyRackoff4Cipher` in
  `CslibFrontier/Crypto/Computational/LubyRackoff.lean`).

## Implementation notes

The keyed ciphers use the finite PRF and PRP experiments of `Cslib.Crypto.PRF` and
`Cslib.Crypto.PRP`, whose adversaries have private coins. An adapter answers each block query of
the cipher by querying three (or four) PRF channels, one per round, and keeps no state. The
`j`-th hybrid reduction `PRF.multiKeyReduction F j` of the multi-key PRF hybrid then turns the
adapter into a single PRF adversary: it samples its own keys for the later rounds, forwards
round `j + 1` to its PRF challenger, and lazily samples the earlier rounds with a cache. This is
the hybrid argument of [BonehShoup2023], Exercise 4.26, which the proof of Theorem 4.9 uses for
the three round keys. Fixing private coins transfers the coin-free information-theoretic bounds
from `ThreeRound` and `FourRound` to randomized adversaries.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.1.3 and 4.5 (Theorem 4.9 and Exercise 4.15(b)), and
  Exercise 4.26 (parallel composition of PRFs).
* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988].
-/

@[expose] public section

namespace Cslib.Crypto.LubyRackoff

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete keyed 3-round cipher steps from a finite pseudorandom function -/

section Keyed3Core

variable {K G : Type} [AddGroup G]

/-- The three-round Luby–Rackoff cipher with three independent keys of a round function
`F : K → G → G`, one per round. -/
def feistel3Cipher (F : K → G → G) (keys : Fin 3 → K) : Equiv.Perm (G × G) :=
  feistel3 (F (keys 0)) (F (keys 1)) (F (keys 2))

/-- Answer one block query `(l, r)` of the three-round cipher through three PRF channels, channel
`i` providing round `i + 1`. -/
def feistel3ChannelQuery : G × G → ProbOracleComp (fun _ : Fin 3 × G => G) (G × G)
  | (l, r) => do
    let y₁ ← ProbOracleComp.query (spec := fun _ : Fin 3 × G => G) (0, r)
    let u := l + y₁
    let y₂ ← ProbOracleComp.query (spec := fun _ : Fin 3 × G => G) (1, u)
    let v := r + y₂
    let y₃ ← ProbOracleComp.query (spec := fun _ : Fin 3 × G => G) (2, v)
    return (v, u + y₃)

/-- Run a chosen-plaintext adversary of the three-round cipher against three PRF channels,
answering each block query with `feistel3ChannelQuery`. -/
def feistel3MultiKeyAdversary (A : PRF.Adversary (G × G) (G × G)) :
    PRF.MultiKeyAdversary 3 G G :=
  ProbOracleComp.simulate feistel3ChannelQuery A

/-- The adapter makes three channel queries per block query. -/
theorem isQueryBounded_feistel3MultiKeyAdversary {A : PRF.Adversary (G × G) (G × G)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) : (feistel3MultiKeyAdversary A).IsQueryBounded (3 * Q) := by
  let hq (i : Fin 3) (x : G) :=
    ProbOracleComp.IsQueryBounded.query (spec := fun _ : Fin 3 × G => G) (i, x)
  rw [feistel3MultiKeyAdversary, mul_comm]
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 3) ?_
    (hQ.mul_of_le (c := 3) fun q => by rcases q with _ | _ <;> simp)
  rintro ⟨l, r⟩
  exact (hq 0 r).bind fun y₁ => (hq 1 (l + y₁)).bind fun y₂ => (hq 2 (r + y₂)).bind fun y₃ =>
    OracleComp.IsCostBounded.pure (r + y₂, (l + y₁) + y₃) 0

/-- The adapter's channel queries compute the three-round network. -/
theorem run_feistel3ChannelQuery (f : Fin 3 → G → G) (p : G × G) :
    (feistel3ChannelQuery p).run (fun request => pure (f request.1 request.2)) =
      pure (feistel3 (f 0) (f 1) (f 2) p) := by
  obtain ⟨l, r⟩ := p
  simp [feistel3ChannelQuery, feistel3_apply]

/-- With keyed channels, the adapter plays the real chosen-plaintext experiment of the three-round
cipher. -/
theorem multiKeyRealExperiment_feistel3MultiKeyAdversary [Fintype K] [Nonempty K] (F : K → G → G)
    (A : PRF.Adversary (G × G) (G × G)) :
    PRF.multiKeyRealExperiment F (feistel3MultiKeyAdversary A) =
      PRP.realExperiment (feistel3Cipher F) A := by
  dsimp only [PRF.multiKeyRealExperiment, feistel3MultiKeyAdversary, PRP.realExperiment,
    PRF.realExperiment]
  simp only [ProbOracleComp.run_simulate]
  rfl

end Keyed3Core

section Keyed3Bounds

variable {K G : Type} [AddGroup G] [Fintype K] [Nonempty K] [DecidableEq G] [Fintype G]

/-- The `j`-th hybrid PRF reduction for the three-round cipher: the multi-key reduction of the
adapter. It samples keys for rounds after `j + 1`, forwards round `j + 1` to its PRF challenger
and lazily samples the rounds before it. -/
noncomputable abbrev feistel3Reduction
    (F : K → G → G) (j : ℕ) (A : PRF.Adversary (G × G) (G × G)) : PRF.Adversary G G :=
  PRF.multiKeyReduction F j (feistel3MultiKeyAdversary A)

/-- Each hybrid reduction makes at most three queries per query of the adversary. -/
theorem isQueryBounded_feistel3Reduction
    (F : K → G → G) (j : ℕ) {A : PRF.Adversary (G × G) (G × G)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) : (feistel3Reduction F j A).IsQueryBounded (3 * Q) :=
  PRF.isQueryBounded_multiKeyReduction F j (isQueryBounded_feistel3MultiKeyAdversary hQ)

/-- With random channels, the adapter runs the adversary against the three-round Feistel network
of three independent uniform random functions. -/
theorem eval_multiKeyIdealExperiment_feistel3MultiKeyAdversary
    (A : PRF.Adversary (G × G) (G × G)) :
    ProbComp.eval (PRF.multiKeyIdealExperiment (feistel3MultiKeyAdversary A)) =
      (PMF.uniformOfFintype (Fin 3 → G → G)).bind fun tables =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun p => PMF.pure (feistel3 (tables 0) (tables 1) (tables 2) p))) A := by
  rw [PRF.multiKeyIdealExperiment, feistel3MultiKeyAdversary, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  simp [ProbOracleComp.run_simulate, run_feistel3ChannelQuery, ProbOracleComp.eval_run]

/-- **Three random rounds against a random function**, for adversaries with private coins
([BonehShoup2023], proof of Theorem 4.9): with independent uniform random round functions, a
`Q`-query adversary distinguishes the three-round Feistel network from a uniform function on
`G × G` with advantage at most `2 * Q.choose 2 / |G|`. -/
theorem advantage_feistel3RandomRounds_prfIdealExperiment_le
    {A : PRF.Adversary (G × G) (G × G)} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (Game.advantage (ProbComp.eval (PRF.multiKeyIdealExperiment (feistel3MultiKeyAdversary A)))
      (ProbComp.eval (PRF.idealExperiment A)) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ := by
  -- Fix the adversary's private coins so each realization reduces to the coin-free 3-round bound.
  rw [eval_multiKeyIdealExperiment_feistel3MultiKeyAdversary, PRF.eval_idealExperiment,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind (PMF.uniformOfFintype (Fin 3 → G → G))
      (fun tables p => feistel3 (tables 0) (tables 1) (tables 2) p) A,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind (PMF.uniformOfFintype (G × G → G × G))
      (fun f p => f p) A]
  refine Game.advantage_bind_le _ _ _ fun ω => ?_
  rw [PMF.bind_uniformOfFintype_fin_three (fun f₁ f₂ f₃ => OracleComp.interpret
    (fun p => PMF.pure (feistel3 f₁ f₂ f₃ p)) (ProbOracleComp.fixCoins A ω))]
  simpa only [feistel3RandomRoundsGame, feistel3FixedGame, randomFunctionGame,
    Probability.PMF.monad_bind_eq_bind] using
    advantage_feistel3RandomRoundsGame_randomFunctionGame_le
      (ProbOracleComp.isQueryBounded_fixCoins hQ ω)

/-- **Three random rounds against a random permutation**, for adversaries with private coins
([BonehShoup2023], proof of Theorem 4.9): with independent uniform random round functions, a
`Q`-query adversary distinguishes the three-round Feistel network from a uniform permutation of
`G × G` with advantage at most `2 * Q.choose 2 / |G| + Q.choose 2 / |G| ^ 2`. -/
theorem advantage_feistel3RandomRounds_prpIdealExperiment_le
    {A : PRF.Adversary (G × G) (G × G)} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (Game.advantage (ProbComp.eval (PRF.multiKeyIdealExperiment (feistel3MultiKeyAdversary A)))
      (ProbComp.eval (PRP.idealExperiment A)) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ +
        (Q.choose 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹) ^ 2 := by
  -- Fix private coins and apply the coin-free 3-round PRP bound pointwise.
  rw [eval_multiKeyIdealExperiment_feistel3MultiKeyAdversary, PRP.eval_idealExperiment,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind (PMF.uniformOfFintype (Fin 3 → G → G))
      (fun tables p => feistel3 (tables 0) (tables 1) (tables 2) p) A,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind
      (PMF.uniformOfFintype (Equiv.Perm (G × G))) (fun π p => π p) A]
  refine Game.advantage_bind_le _ _ _ fun ω => ?_
  rw [PMF.bind_uniformOfFintype_fin_three (fun f₁ f₂ f₃ => OracleComp.interpret
    (fun p => PMF.pure (feistel3 f₁ f₂ f₃ p)) (ProbOracleComp.fixCoins A ω))]
  simpa only [feistel3RandomRoundsGame, feistel3FixedGame, idealPermGame,
    Probability.PMF.monad_bind_eq_bind] using advantage_feistel3RandomRoundsGame_idealPermGame_le
      (ProbOracleComp.isQueryBounded_fixCoins hQ ω)

/-- The keyed half of the three-round theorem: the chosen-plaintext real experiment of the
three-round cipher is within the sum of the three hybrid reductions' PRF advantages of the
adapter's random-rounds experiment. -/
private theorem advantage_feistel3Cipher_randomRounds_le (F : K → G → G)
    (A : PRF.Adversary (G × G) (G × G)) :
    (Game.advantage (ProbComp.eval (PRP.realExperiment (feistel3Cipher F) A))
      (ProbComp.eval (PRF.multiKeyIdealExperiment (feistel3MultiKeyAdversary A))) : ℝ) ≤
      ∑ j ∈ Finset.range 3, (PRF.advantage F (feistel3Reduction F j A) : ℝ) := by
  rw [← multiKeyRealExperiment_feistel3MultiKeyAdversary, ← NNReal.coe_sum, NNReal.coe_le_coe]
  exact PRF.multiKeyAdvantage_le_sum F (feistel3MultiKeyAdversary A)

/-- Concrete finite-instance step (not the cited theorem [BonehShoup2023], Theorem 4.9, or
[LubyRackoff1988]; see `CslibFrontier/Crypto/Computational/LubyRackoff.lean` and
`Cslib.Crypto.PseudorandomFunction.prp_lubyRackoffCipher` for the certified oracle-PPT asymptotic
theorem). Concrete PRF-advantage bound for one finite instance without running-time certificates:
against a `Q`-query adaptive chosen-plaintext adversary `A` with private coins, the PRF advantage
of the three-round cipher built from three independent uniform keys of `F` is at most the PRF
advantages of the three explicit hybrid reductions `feistel3Reduction F j A` plus
`2 * Q.choose 2 / |G|`. -/
theorem prfAdvantage_feistel3Cipher_le (F : K → G → G) {A : PRF.Adversary (G × G) (G × G)}
    {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (PRF.advantage (fun keys => ⇑(feistel3Cipher F keys)) A : ℝ) ≤
      ∑ j ∈ Finset.range 3, (PRF.advantage F (feistel3Reduction F j A) : ℝ) +
        2 * (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ :=
  Game.coe_advantage_triangle_add _ _ _ (advantage_feistel3Cipher_randomRounds_le F A)
    (advantage_feistel3RandomRounds_prfIdealExperiment_le hQ)

/-- Concrete finite-instance step (not the cited theorem [BonehShoup2023], Theorem 4.9, or
[LubyRackoff1988]; see `CslibFrontier/Crypto/Computational/LubyRackoff.lean` and
`Cslib.Crypto.PseudorandomFunction.prp_lubyRackoffCipher` for the certified oracle-PPT asymptotic
theorem). Concrete PRP-advantage bound for one finite instance without running-time certificates:
against a `Q`-query adaptive chosen-plaintext adversary `A` with private coins, the PRP advantage
of the three-round cipher built from three independent uniform keys of `F` is at most the PRF
advantages of the three explicit hybrid reductions `feistel3Reduction F j A` plus
`2 * Q.choose 2 / |G| + Q.choose 2 / |G| ^ 2`. Each reduction makes at most `3 * Q` queries
(`isQueryBounded_feistel3Reduction`). The PRF part deviates from Theorem 4.9, which has `3` times
the advantage of one reduction that picks the hybrid at random: by the triangle inequality the sum
of the three hybrid advantages is at least that quantity, so this bound follows from the book's
form and may be weaker. -/
theorem prpAdvantage_feistel3Cipher_le (F : K → G → G) {A : PRF.Adversary (G × G) (G × G)}
    {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (PRP.advantage (feistel3Cipher F) A : ℝ) ≤
      ∑ j ∈ Finset.range 3, (PRF.advantage F (feistel3Reduction F j A) : ℝ) +
        (2 * (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ +
          (Q.choose 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹) ^ 2) :=
  Game.coe_advantage_triangle_add _ _ _ (advantage_feistel3Cipher_randomRounds_le F A)
    (advantage_feistel3RandomRounds_prpIdealExperiment_le hQ)

end Keyed3Bounds

/-! ### Concrete keyed 4-round strong cipher steps from a finite pseudorandom function -/

/-- Tag each query of a coin-free bidirectional program with a Boolean, as the random-rounds game
`feistel4StrongRandomRoundsGame` expects: `false` for forward and `true` for inverse. -/
private def tagQueries {G : Type}
    (program : OracleComp (RandomPermutation.PermOracleSpec (G × G)) Bool) :
    OracleComp (fun _ : Bool × (G × G) => G × G) Bool :=
  OracleComp.interpret (fun
    | .forward x => OracleComp.query (spec := fun _ : Bool × (G × G) => G × G) (false, x)
    | .inverse y => OracleComp.query (spec := fun _ : Bool × (G × G) => G × G) (true, y))
    program

private theorem interpret_feistelStrongOracle_tagQueries {G : Type} (π : Equiv.Perm (G × G))
    (program : OracleComp (RandomPermutation.PermOracleSpec (G × G)) Bool) :
    OracleComp.interpret (feistelStrongOracle π) (tagQueries program) =
      OracleComp.interpret (fun q => PMF.pure (RandomPermutation.evalPerm π q)) program := by
  rw [tagQueries, OracleComp.interpret_interpret]
  congr 1
  funext q
  cases q <;> simp [feistelStrongOracle]

private theorem isQueryBounded_tagQueries {G : Type}
    {program : OracleComp (RandomPermutation.PermOracleSpec (G × G)) Bool}
    {Q : ℕ} (hQ : OracleComp.IsQueryBounded program Q) :
    OracleComp.IsQueryBounded (tagQueries program) Q :=
  hQ.interpret fun q => by cases q <;> exact OracleComp.IsCostBounded.query _

section Keyed4Core

open RandomPermutation (PermQuery PermOracleSpec evalPerm)

variable {K G : Type} [AddGroup G]

/-- The four-round Luby–Rackoff cipher with four independent keys of a round function
`F : K → G → G`, one per round. -/
def feistel4Cipher (F : K → G → G) (keys : Fin 4 → K) : Equiv.Perm (G × G) :=
  feistel4 (F (keys 0)) (F (keys 1)) (F (keys 2)) (F (keys 3))

/-- Answer one forward or inverse block query of the four-round cipher through four PRF channels,
channel `i` providing round `i + 1`. Inversion evaluates the round functions forwards, in reverse
order. -/
def feistel4StrongChannelQuery :
    PermQuery (G × G) → ProbOracleComp (fun _ : Fin 4 × G => G) (G × G)
  | .forward (l, r) => do
    let y₁ ← ProbOracleComp.query (spec := fun _ : Fin 4 × G => G) (0, r)
    let u := l + y₁
    let y₂ ← ProbOracleComp.query (spec := fun _ : Fin 4 × G => G) (1, u)
    let v := r + y₂
    let y₃ ← ProbOracleComp.query (spec := fun _ : Fin 4 × G => G) (2, v)
    let w := u + y₃
    let y₄ ← ProbOracleComp.query (spec := fun _ : Fin 4 × G => G) (3, w)
    return (w, v + y₄)
  | .inverse (w, z) => do
    let y₄ ← ProbOracleComp.query (spec := fun _ : Fin 4 × G => G) (3, w)
    let v := z - y₄
    let y₃ ← ProbOracleComp.query (spec := fun _ : Fin 4 × G => G) (2, v)
    let u := w - y₃
    let y₂ ← ProbOracleComp.query (spec := fun _ : Fin 4 × G => G) (1, u)
    let r := v - y₂
    let y₁ ← ProbOracleComp.query (spec := fun _ : Fin 4 × G => G) (0, r)
    return (u - y₁, r)

/-- Run a chosen-ciphertext adversary of the four-round cipher against four PRF channels,
answering each forward or inverse block query with `feistel4StrongChannelQuery`. -/
def feistel4StrongMultiKeyAdversary (A : PRP.StrongAdversary (G × G)) :
    PRF.MultiKeyAdversary 4 G G :=
  ProbOracleComp.simulate feistel4StrongChannelQuery A

/-- The adapter makes four channel queries per block query. -/
theorem isQueryBounded_feistel4StrongMultiKeyAdversary {A : PRP.StrongAdversary (G × G)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) : (feistel4StrongMultiKeyAdversary A).IsQueryBounded (4 * Q) := by
  let hq (i : Fin 4) (x : G) :=
    ProbOracleComp.IsQueryBounded.query (spec := fun _ : Fin 4 × G => G) (i, x)
  rw [feistel4StrongMultiKeyAdversary, mul_comm]
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 4) ?_
    (hQ.mul_of_le (c := 4) fun q => by rcases q with _ | _ <;> simp)
  rintro (⟨l, r⟩ | ⟨w, z⟩)
  · exact (hq 0 r).bind fun y₁ => (hq 1 (l + y₁)).bind fun y₂ =>
      (hq 2 (r + y₂)).bind fun y₃ => (hq 3 ((l + y₁) + y₃)).bind fun y₄ =>
        OracleComp.IsCostBounded.pure ((l + y₁) + y₃, (r + y₂) + y₄) 0
  · exact (hq 3 w).bind fun y₄ => (hq 2 (z - y₄)).bind fun y₃ =>
      (hq 1 (w - y₃)).bind fun y₂ => (hq 0 ((z - y₄) - y₂)).bind fun y₁ =>
        OracleComp.IsCostBounded.pure ((w - y₃) - y₁, (z - y₄) - y₂) 0

/-- The adapter's channel queries compute the four-round network in both directions. -/
theorem run_feistel4StrongChannelQuery (f : Fin 4 → G → G) (q : PermQuery (G × G)) :
    (feistel4StrongChannelQuery q).run (fun request => pure (f request.1 request.2)) =
      pure (evalPerm (feistel4 (f 0) (f 1) (f 2) (f 3)) q) := by
  rcases q with ⟨l, r⟩ | ⟨w, z⟩
  · simp [feistel4StrongChannelQuery, feistel4_apply, feistel3_apply, feistelRound]
  · simp [feistel4StrongChannelQuery, feistel4_symm_apply, feistel3_symm_apply, feistelInvRound]

/-- With keyed channels, the adapter plays the real chosen-ciphertext experiment of the four-round
cipher. -/
theorem multiKeyRealExperiment_feistel4StrongMultiKeyAdversary [Fintype K] [Nonempty K]
    (F : K → G → G) (A : PRP.StrongAdversary (G × G)) :
    PRF.multiKeyRealExperiment F (feistel4StrongMultiKeyAdversary A) =
      PRP.strongRealExperiment (feistel4Cipher F) A := by
  simp only [PRF.multiKeyRealExperiment, feistel4StrongMultiKeyAdversary,
    ProbOracleComp.run_simulate, PRP.strongRealExperiment]
  congr 1 with keys : 1
  congr 1
  funext q
  exact run_feistel4StrongChannelQuery (fun i => F (keys i)) q

end Keyed4Core

section Keyed4Bounds

open RandomPermutation (PermQuery PermOracleSpec evalPerm)

variable {K G : Type} [AddGroup G] [Fintype K] [Nonempty K] [DecidableEq G] [Fintype G]

/-- The `j`-th hybrid PRF reduction for the four-round cipher: the multi-key reduction of the
bidirectional adapter. -/
noncomputable abbrev feistel4StrongReduction
    (F : K → G → G) (j : ℕ) (A : PRP.StrongAdversary (G × G)) : PRF.Adversary G G :=
  PRF.multiKeyReduction F j (feistel4StrongMultiKeyAdversary A)

/-- Each hybrid reduction makes at most four queries per query of the adversary. -/
theorem isQueryBounded_feistel4StrongReduction
    (F : K → G → G) (j : ℕ) {A : PRP.StrongAdversary (G × G)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) : (feistel4StrongReduction F j A).IsQueryBounded (4 * Q) :=
  PRF.isQueryBounded_multiKeyReduction F j (isQueryBounded_feistel4StrongMultiKeyAdversary hQ)

/-- With random channels, the adapter runs the adversary against the four-round Feistel network of
four independent uniform random functions, in both directions. -/
theorem eval_multiKeyIdealExperiment_feistel4StrongMultiKeyAdversary
    (A : PRP.StrongAdversary (G × G)) :
    ProbComp.eval (PRF.multiKeyIdealExperiment (feistel4StrongMultiKeyAdversary A)) =
      (PMF.uniformOfFintype (Fin 4 → G → G)).bind fun tables =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun q => PMF.pure
            (evalPerm (feistel4 (tables 0) (tables 1) (tables 2) (tables 3)) q))) A := by
  rw [PRF.multiKeyIdealExperiment, feistel4StrongMultiKeyAdversary, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  simp [ProbOracleComp.run_simulate, run_feistel4StrongChannelQuery, ProbOracleComp.eval_run]

/-- **Four random rounds against a random permutation, in both directions**, for adversaries with
private coins ([LubyRackoff1988]): with independent uniform random round functions, a `Q`-query
chosen-ciphertext adversary distinguishes the four-round Feistel network from a uniform
permutation of `G × G` with advantage at most `2 * Q.choose 2 / |G| + 2 * Q.choose 2 / |G| ^ 2`.
The constant comes from this proof. -/
theorem advantage_feistel4StrongRandomRounds_strongIdealExperiment_le
    {A : PRP.StrongAdversary (G × G)} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (Game.advantage
      (ProbComp.eval (PRF.multiKeyIdealExperiment (feistel4StrongMultiKeyAdversary A)))
      (ProbComp.eval (PRP.strongIdealExperiment A)) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ +
        2 * (Q.choose 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹) ^ 2 := by
  -- Fix the adversary's private coins, then apply the coin-free 4-round bound via `tagQueries`.
  rw [eval_multiKeyIdealExperiment_feistel4StrongMultiKeyAdversary,
    PRP.strongIdealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [ProbOracleComp.eval_run, ProbComp.eval_pure]
  rw [ProbOracleComp.table_bind_interpret_eq_coinLaw_bind (PMF.uniformOfFintype (Fin 4 → G → G))
      (fun tables q => evalPerm (feistel4 (tables 0) (tables 1) (tables 2) (tables 3)) q) A,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind
      (PMF.uniformOfFintype (Equiv.Perm (G × G))) (fun π q => evalPerm π q) A]
  refine Game.advantage_bind_le _ _ _ fun ω => ?_
  have h := advantage_feistel4StrongRandomRoundsGame_idealStrongGame_le
    (isQueryBounded_tagQueries (ProbOracleComp.isQueryBounded_fixCoins hQ ω))
  rw [PMF.bind_uniformOfFintype_fin_four (fun f₁ f₂ f₃ f₄ => OracleComp.interpret
    (fun q => PMF.pure (evalPerm (feistel4 f₁ f₂ f₃ f₄) q)) (ProbOracleComp.fixCoins A ω))]
  simpa only [feistel4StrongRandomRoundsGame, idealStrongGame,
    interpret_feistelStrongOracle_tagQueries, Probability.PMF.monad_bind_eq_bind] using h

/-- Concrete finite-instance step (not the cited theorem [LubyRackoff1988]; see
`CslibFrontier/Crypto/Computational/LubyRackoff.lean` and
`Cslib.Crypto.PseudorandomFunction.strongPRP_lubyRackoff4Cipher` for the certified oracle-PPT
asymptotic theorem; strongly secure block ciphers as in [BonehShoup2023], Section 4.1.3). Concrete
strong-PRP-advantage bound for one finite instance without running-time certificates: against a
`Q`-query adaptive chosen-ciphertext adversary `A` with private coins, the strong PRP advantage of
the four-round cipher built from four independent uniform keys of `F` is at most the PRF advantages
of the four explicit hybrid reductions `feistel4StrongReduction F j A` plus
`2 * Q.choose 2 / |G| + 2 * Q.choose 2 / |G| ^ 2`. Each reduction makes at most `4 * Q` queries
(`isQueryBounded_feistel4StrongReduction`). The constant comes from this proof. -/
theorem strongAdvantage_feistel4Cipher_le (F : K → G → G) {A : PRP.StrongAdversary (G × G)}
    {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (PRP.strongAdvantage (feistel4Cipher F) A : ℝ) ≤
      ∑ j ∈ Finset.range 4, (PRF.advantage F (feistel4StrongReduction F j A) : ℝ) +
        (2 * (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ +
          2 * (Q.choose 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹) ^ 2) := by
  have h1 := PRF.multiKeyAdvantage_le_sum F (feistel4StrongMultiKeyAdversary A)
  simp only [multiKeyRealExperiment_feistel4StrongMultiKeyAdversary] at h1
  rw [PRP.strongAdvantage, ← NNReal.coe_sum]
  game_trans using [h1, advantage_feistel4StrongRandomRounds_strongIdealExperiment_le hQ]

end Keyed4Bounds

end Cslib.Crypto.LubyRackoff
