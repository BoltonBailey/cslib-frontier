/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IVStream.Reduction
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Crypto.Computational.Encryption.CTRMode
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized counter mode from a uniform pseudorandom function

Randomized counter mode ([BonehShoup2023], Section 5.4.2, printed p. 189) encrypts a message of
`v` blocks `m[0], …, m[v - 1]` under a key `k` by drawing a uniform initial value `x` and sending
`(x, c)` with `c[j] = F(k, x + j mod N) ⊕ m[j]`. Here the security parameter `n` is the block
length and `N = 2 ^ n`: the PRF `family` takes `n`-bit keys and `n`-bit inputs to `n`-bit outputs,
and the `j`-th counter block is `ctrWordCounter n x j`, the `n`-bit little-endian representation
of `x + j mod 2 ^ n`. A message is any word made of whole blocks. `ctrWordEncrypt` outputs the
word `x ++ c`, and `ctrWordDecrypt` inverts it; both are the shared envelope `ivStreamEncrypt`,
`ivStreamDecrypt` with the counter keystream `ctrWordKeystream`.

Security is many-query left-or-right CPA security (`SymmetricINDCPAOn`, Attack Game 5.2) on
equal-length pairs of whole blocks (`blockPairValid`), in the standard model, against uniform
strict oracle-PPT adversaries. The PRF distinguisher `ctrToPrfDistinguisher adversary bit` is the
shared stream reduction `ivStreamToPrfDistinguisher` with the counter keystream queries
`ctrKeystreamQueries`: it runs the adversary and answers each admissible request itself, drawing
the initial value and obtaining each keystream block with one query to its own function oracle,
keeping at most `n` bits of the reply.

1. It is uniform strict oracle PPT whenever the adversary is
   (`isOraclePPT_ctrToPrfDistinguisher`).
2. Against the keyed oracle, its output law is that of the adversary in the CPA game with
   challenge bit `bit` (`eval_prfRealGame_ctrToPrfDistinguisher`).
3. Against a uniform random function, it is the typed reduction `ctrReduction ctrModCounter` of
   `CTRMode.lean` run on the adversary read as a block-mode adversary (`blockModeWordAdversary`),
   and the typed collision
   bound `advantage_idealExperiment_ctrReduction_le` applies. This gives the concrete bound
   `advantage_ctrWordCPAGame_le` and then `PseudorandomFunction.indcpa_ctrWordEncrypt`.

## Deviations from Theorem 5.3

* **No cap on the number of blocks.** The source fixes a poly-bounded `ℓ` and the message space
  `Y^{≤ℓ}`. Here every whole-block length is admitted, which implies the statement for every `ℓ`.
  A PPT adversary can only write polynomially long requests.
* **Two fixed-bit distinguishers and a cruder collision term.** As for `prfCipher`, the bound uses
  the PRF advantages of `ctrToPrfDistinguisher adversary false` and
  `ctrToPrfDistinguisher adversary true` instead of one distinguisher that flips the bit. Its
  collision term is `2 (Q L) ^ 2 / 2 ^ n` for `Q` requests of at most `L` bits, rather than
  `2 Q ^ 2 ℓ / N`, because it bounds the blocks of all requests by `Q L` and the typed bound is
  quadratic in that total.

## Main definitions

* `Cslib.Crypto.ctrWordCounter`, `Cslib.Crypto.ctrWordKeystream`: counter blocks and keystream.
* `Cslib.Crypto.ctrWordEncrypt`, `Cslib.Crypto.ctrWordDecrypt`: the cipher on whole-block words.
* `Cslib.Crypto.ctrKeystreamStep`, `Cslib.Crypto.ctrKeystreamQueries`: the keystream from the
  function oracle.
* `Cslib.Crypto.ctrToPrfDistinguisher`: the reduction to the PRF game.

## Main results

* `Cslib.Crypto.ctrWordDecrypt_ctrWordEncrypt`: decryption inverts encryption.
* `Cslib.Crypto.isPPTOn_ctrWordEncrypt`, `Cslib.Crypto.computableInPolyTime_ctrWordDecrypt`:
  efficiency of the honest algorithms.
* `Cslib.Crypto.isOraclePPTOn_ctrKeystreamQueries`,
  `Cslib.Crypto.isOraclePPT_ctrToPrfDistinguisher`: the keystream queries and reduction are strict
  oracle PPT.
* `Cslib.Crypto.isQueryBounded_ctrKeystreamQueries`: `blocks` keystream blocks cost `blocks`
  function-oracle queries.
* `Cslib.Crypto.eval_prfRealGame_ctrToPrfDistinguisher`: the real PRF game of the reduction is
  the CPA game.
* `Cslib.Crypto.advantage_ctrWordCPAGame_le`: the concrete CPA bound.
* `Cslib.Crypto.PseudorandomFunction.indcpa_ctrWordEncrypt`: counter mode is CPA-secure for every
  `PseudorandomFunction`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.3 (Attack Game 5.2, printed pp. 181–182), Section 5.4.2 (printed p. 189) and
  Theorem 5.3 (printed p. 191).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-! ### The cipher -/

/-- The `j`-th counter block from initial value `iv`: the `n`-bit little-endian representation of
`iv + j mod 2 ^ n`, reading `iv` least significant bit first. -/
@[expose]
def ctrWordCounter (n : ℕ) (iv : List Bool) (j : ℕ) : List Bool :=
  BitString.lowBits n (BitString.lsbValue iv + j)

/-- The keystream of `blocks` blocks under `family k` from initial value `iv`: the outputs at the
counter blocks `0, …, blocks - 1`, concatenated. -/
@[expose]
def ctrWordKeystream (family : List Bool → List Bool → List Bool) (n : ℕ) (k iv : List Bool)
    (blocks : ℕ) : List Bool :=
  (List.range blocks).flatMap fun j => family k (ctrWordCounter n iv j)

/-- Randomized counter-mode encryption ([BonehShoup2023], Section 5.4.2): draw a uniform `n`-bit
initial value `iv` and output `iv` followed by the message XORed with the keystream of
`msg.length / n` blocks. -/
@[expose]
noncomputable def ctrWordEncrypt (family : List Bool → List Bool → List Bool) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  ivStreamEncrypt (ctrWordKeystream family)

/-- Counter-mode decryption: accept an `n`-bit initial value followed by whole blocks, and XOR the
blocks with the keystream from that initial value. -/
@[expose]
def ctrWordDecrypt (family : List Bool → List Bool → List Bool) :
    ℕ → List Bool → List Bool → Option (List Bool) :=
  ivStreamDecrypt (ctrWordKeystream family)

@[simp]
theorem length_ctrWordCounter (n : ℕ) (iv : List Bool) (j : ℕ) :
    (ctrWordCounter n iv j).length = n := by
  simp [ctrWordCounter, BitString.lowBits]

/-- Under a key of length `n`, a family with `n`-bit outputs on `n`-bit inputs produces a
keystream of `blocks * n` bits. -/
theorem length_ctrWordKeystream {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {k : List Bool} (hk : k.length = n) (iv : List Bool) (blocks : ℕ) :
    (ctrWordKeystream family n k iv blocks).length = blocks * n := by
  induction blocks with
  | zero => simp [ctrWordKeystream]
  | succ blocks ih =>
    have hblock : (family k (ctrWordCounter n iv blocks)).length = n := by
      rw [hlen k _ (by rw [length_ctrWordCounter, hk]), hk]
    rw [ctrWordKeystream, List.range_succ, List.flatMap_append, List.length_append,
      ← ctrWordKeystream, ih]
    simp [hblock, Nat.succ_mul]

/-- Decryption inverts encryption on whole-block messages under keys of length `n`. -/
theorem ctrWordDecrypt_ctrWordEncrypt {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {k : List Bool} (hk : k.length = n) {msg : List Bool} (hmsg : msg.length % n = 0)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (ctrWordEncrypt family n k msg)).support) :
    ctrWordDecrypt family n k ct = some msg :=
  ivStreamDecrypt_ivStreamEncrypt (fun iv _ => length_ctrWordKeystream hlen hk iv _) hmsg hct

/-! ### Efficiency of the honest algorithms -/

/-- Counter blocks are computable in polynomial time from a unary width, the initial value and a
unary offset. -/
theorem computableInPolyTime_ctrWordCounter {α : Type} {input : α ↪ List Bool}
    {n j : α → ℕ} {iv : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hiv : ComputableInPolyTime iv input encBits)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => ctrWordCounter (n a) (iv a) (j a)) input encBits := by
  simp only [ctrWordCounter, BitString.lsbValue_eq_binaryValue_reverse]
  exact ComputableInPolyTime.bitsLow hn (by realize_ppt)

attribute [local fun_prop] computableInPolyTime_ctrWordCounter

/-- The keystream is computable in polynomial time from the family's evaluator. -/
theorem computableInPolyTime_ctrWordKeystream {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {n blocks : α → ℕ} {k iv : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hk : ComputableInPolyTime k input encBits)
    (hiv : ComputableInPolyTime iv input encBits)
    (hblocks : ComputableInPolyTime blocks input encUnary) :
    ComputableInPolyTime (fun a => ctrWordKeystream family (n a) (k a) (iv a) (blocks a))
      input encBits := by
  unfold ctrWordKeystream
  exact ComputableInPolyTime.flatMapToBitsWithInput (by realize_ppt) (by realize_ppt)

/-- The keystream as a function of `(n, k, iv, blocks)` is computable in polynomial time. -/
private theorem computableInPolyTime_ctrWordKeystream_tuple
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun ((n, k, iv, blocks) : ℕ × List Bool × List Bool × ℕ) =>
        ctrWordKeystream family n k iv blocks)
      (encProd encUnary (encProd encBits (encProd encBits encUnary))) encBits :=
  computableInPolyTime_ctrWordKeystream hpoly (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- Counter-mode encryption is uniformly strict PPT in `(n, k, msg)`. -/
theorem isPPTOn_ctrWordEncrypt {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ((n, k, msg) : ℕ × List Bool × List Bool) => ctrWordEncrypt family n k msg) :=
  isPPTOn_ivStreamEncrypt (computableInPolyTime_ctrWordKeystream_tuple hpoly)

/-- Counter-mode decryption is computable in polynomial time on `(n, k, ct)`. -/
theorem computableInPolyTime_ctrWordDecrypt {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun ((n, k, ct) : ℕ × List Bool × List Bool) => ctrWordDecrypt family n k ct)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  computableInPolyTime_ivStreamDecrypt (computableInPolyTime_ctrWordKeystream_tuple hpoly)

/-! ### The reduction to the PRF game -/

/-- One keystream block from the function oracle: query the `j`-th counter block, keep at most
`n` bits of the reply and append them to the keystream so far. -/
@[expose]
def ctrKeystreamStep (n : ℕ) (iv : List Bool) (state : ℕ × List Bool) :
    FunctionOracleComp Unit (ℕ × List Bool) :=
  (fun block => (state.1 + 1, state.2 ++ block)) <$>
    (List.take n <$> ProbOracleComp.query ((), ctrWordCounter n iv state.1))

/-- The keystream of `blocks` blocks from the function oracle, with one query per block. -/
@[expose]
def ctrKeystreamQueries (n : ℕ) (iv : List Bool) (blocks : ℕ) : FunctionOracleComp Unit
    (List Bool) :=
  Prod.snd <$> OracleComp.iterate blocks (ctrKeystreamStep n iv) (0, [])

/-- Computing `blocks` keystream blocks issues at most `blocks` function-oracle queries. -/
theorem isQueryBounded_ctrKeystreamQueries (n : ℕ) (iv : List Bool) (blocks : ℕ) :
    (ctrKeystreamQueries n iv blocks).IsQueryBounded blocks := by
  have hstep : ∀ st : ℕ × List Bool, (ctrKeystreamStep n iv st).IsQueryBounded 1 := fun st => by
    dsimp only [ctrKeystreamStep]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _))
  have h := OracleComp.IsCostBounded.iterate hstep blocks (0, [])
  rw [mul_one] at h
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr h

/-- The PRF distinguisher built from a left-or-right CPA adversary against counter mode
([BonehShoup2023], proof of Theorem 5.3): the shared stream reduction
`ivStreamToPrfDistinguisher` with the counter keystream queries `ctrKeystreamQueries`. -/
noncomputable abbrev ctrToPrfDistinguisher (adversary : OracleDistinguisher) (bit : Bool) :
    OracleDistinguisher :=
  ivStreamToPrfDistinguisher ctrKeystreamQueries adversary bit

/-- Answered by a deterministic oracle `g` with `n`-bit answers on `n`-bit requests, the keystream
queries return the concatenated answers at the counter blocks. -/
theorem run_ctrKeystreamQueries_of_length {n : ℕ} {g : List Bool → List Bool}
    (hg : ∀ x, x.length = n → (g x).length = n) (iv : List Bool) (blocks : ℕ) :
    (ctrKeystreamQueries n iv blocks).run (fun request => pure (g request.2)) =
      pure ((List.range blocks).flatMap fun j => g (ctrWordCounter n iv j)) := by
  have hloop : ProbOracleComp.run (OracleComp.iterate blocks (ctrKeystreamStep n iv) (0, []))
      (fun request => pure (g request.2)) =
      pure (blocks, (List.range blocks).flatMap fun j => g (ctrWordCounter n iv j)) := by
    induction blocks with
    | zero => rfl
    | succ blocks ih =>
      have hblock : (g (ctrWordCounter n iv blocks)).length = n :=
        hg _ (length_ctrWordCounter n iv blocks)
      rw [OracleComp.iterate_succ, ProbOracleComp.run_bind, ih, pure_bind, ctrKeystreamStep]
      simp [List.take_of_length_le hblock.le, List.range_succ]
  rw [ctrKeystreamQueries, ProbOracleComp.run_map, hloop, map_pure]

/-- Answered by the keyed oracle under a key of length `n`, the keystream queries compute the
keystream. -/
theorem run_ctrKeystreamQueries {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {k : List Bool} (hk : k.length = n) (iv : List Bool) (blocks : ℕ) :
    (ctrKeystreamQueries n iv blocks).run (fun request => pure (prfOracle family n k request.2)) =
      pure (ctrWordKeystream family n k iv blocks) := by
  rw [run_ctrKeystreamQueries_of_length (fun x hx => by
    rw [prfOracle, ite_eq_left hx, hlen k x (by rw [hx, hk]), hk])]
  simp [ctrWordKeystream, prfOracle]

/-- **Real game.** Against the keyed oracle, `ctrToPrfDistinguisher adversary bit` has the output
law of `adversary` in the counter-mode CPA game with challenge bit `bit`. -/
theorem eval_prfRealGame_ctrToPrfDistinguisher {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (ctrToPrfDistinguisher adversary bit) n) =
      ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) adversary bit n) :=
  eval_prfRealGame_ivStreamToPrfDistinguisher
    (fun _ hk iv _ blocks => run_ctrKeystreamQueries hlen hk iv blocks) adversary bit

private def ctrKeystreamStepWith (post : ℕ → List Bool → List Bool) (n : ℕ) (iv : List Bool)
    (state : ℕ × List Bool) : FunctionOracleComp Unit (ℕ × List Bool) :=
  (fun raw => (state.1 + 1, state.2 ++ post n raw)) <$>
    (List.take n <$> ProbOracleComp.query ((), ctrWordCounter n iv state.1))

private def ctrKeystreamQueriesWith (post : ℕ → List Bool → List Bool) (n : ℕ) (iv : List Bool)
    (blocks : ℕ) : FunctionOracleComp Unit (List Bool) :=
  Prod.snd <$> OracleComp.iterate blocks (ctrKeystreamStepWith post n iv) (0, [])

private theorem isOraclePPTOn_ctrKeystreamQueriesWith {α : Type} {input : α ↪ List Bool}
    (post : ℕ → List Bool → List Bool)
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpostLen : ∀ n r, r.length ≤ n → (post n r).length ≤ n)
    {n blocks : α → ℕ} {iv : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hiv : ComputableInPolyTime iv input encBits)
    (hblocks : ComputableInPolyTime blocks input encUnary) :
    IsOraclePPTOn (Operation := Unit) input encBits
      (fun a => ctrKeystreamQueriesWith post (n a) (iv a) (blocks a)) := by
  have _ : ComputableInPolyTime
      (fun p : ℕ × List Bool × ℕ => ctrWordCounter p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encUnary)) encBits :=
    computableInPolyTime_ctrWordCounter (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have _ := IsOraclePPTOn.iterateWith_of_bounded_growth
    (stateEncoding := encProd encUnary encBits)
    (initial := fun _ => ((0 : ℕ), ([] : List Bool))) (count := blocks)
    (step := fun a state => ctrKeystreamStepWith post (n a) (iv a) state)
    hblocks (ComputableInPolyTime.const _) (by realize_ppt [ctrKeystreamStepWith])
    (growth := fun a => n a + 2) (by growth_poly)
    (fun a state next hnext => by
      supp_cases hnext [ctrKeystreamStepWith] with ⟨raw, ⟨reply, -, rfl⟩, rfl⟩
      have hlen := hpostLen (n a) (reply.take (n a)) (List.length_take_le (n a) reply)
      simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply,
        List.length_append]
      omega)
  realize_ppt [ctrKeystreamQueriesWith]

/-- The keystream queries are strict oracle PPT: each step makes one charged query and grows the
encoded state by at most `n + 2` bits. -/
theorem isOraclePPTOn_ctrKeystreamQueries {α : Type} {input : α ↪ List Bool}
    {n blocks : α → ℕ} {iv : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hiv : ComputableInPolyTime iv input encBits)
    (hblocks : ComputableInPolyTime blocks input encUnary) :
    IsOraclePPTOn (Operation := Unit) input encBits
      (fun a => ctrKeystreamQueries (n a) (iv a) (blocks a)) :=
  isOraclePPTOn_ctrKeystreamQueriesWith (fun _ c => c) (by realize_ppt) (fun _ _ h => h)
    hn hiv hblocks

/-- **Efficiency of the reduction.** For every uniform strict oracle-PPT adversary,
`ctrToPrfDistinguisher adversary bit` is uniform strict oracle PPT. -/
theorem isOraclePPT_ctrToPrfDistinguisher {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool (ctrToPrfDistinguisher adversary bit) :=
  isOraclePPT_ivStreamToPrfDistinguisher
    (isOraclePPTOn_ctrKeystreamQueries (by fun_prop) (by fun_prop) (by fun_prop)) hadversary bit

/-! ### The ideal game -/

/-- The word counter at the bits of `iv` is the bits of `ctrModCounter iv j`. -/
private theorem ctrWordCounter_ofFn {n : ℕ} (iv : BitString n) (j : ℕ) :
    ctrWordCounter n (List.ofFn iv) j = List.ofFn (ctrModCounter iv j) := by
  rw [ctrWordCounter, BitString.lsbValue_ofFn, ctrModCounter,
    ← BitString.lowBits_eq_ofFn_equivFin_symm, BitString.lowBits_mod_two_pow]

/-- Answered by the oracle of a fixed function `f`, the keystream queries from the bits of `iv`
compute the bits of the typed mask blocks `ctrMaskBlocks f ctrModCounter iv blocks`. -/
private theorem run_ctrKeystreamQueries_randomFunction {n : ℕ} (f : BitString n → BitString n)
    (iv : BitString n) (blocks : ℕ) :
    (ctrKeystreamQueries n (List.ofFn iv) blocks).run
        (fun request => pure (randomFunctionOracle n f request.2)) =
      pure ((ctrMaskBlocks f ctrModCounter iv blocks).flatMap List.ofFn) := by
  rw [run_ctrKeystreamQueries_of_length fun x hx => by simp [randomFunctionOracle, hx]]
  simp [ctrMaskBlocks, ctrWordCounter_ofFn, randomFunctionOracle, List.flatMap_map]

/-- Against the random-function oracle of any table `f`, `ctrToPrfDistinguisher adversary bit` has
the law of `ctrReduction ctrModCounter ℓ bit (blockModeWordAdversary adversary n)` run against `f`,
when requests have at most `ℓ` bits. This single identity covers both `prfIdealGame` (uniform `f`)
and `prfRealGame` for any length-preserving family via `randomFunctionOracle_keyed`. -/
private theorem eval_run_ctrToPrfDistinguisher (adversary : OracleDistinguisher) (bit : Bool)
    {n ℓ : ℕ} (hℓ : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ ℓ)
    (f : BitString n → BitString n) :
    ProbComp.eval (((ctrToPrfDistinguisher adversary bit) n []).run
        fun request => pure (randomFunctionOracle n f request.2)) =
      ProbComp.eval
        ((ctrReduction ctrModCounter ℓ bit (blockModeWordAdversary adversary n)).run
          fun x => pure (f x)) :=
  eval_run_ivStreamToPrfDistinguisher
    (keystreamBlocks := fun iv blocks => ctrMaskBlocks f ctrModCounter iv blocks)
    (fun iv blocks => length_ctrMaskBlocks f ctrModCounter iv blocks)
    (fun iv blocks => run_ctrMaskQueriesFrom_zero f ctrModCounter iv blocks)
    (run_ctrKeystreamQueries_randomFunction f) adversary bit
    (hℓ.mono fun _ h => (Nat.div_le_self _ _).trans ((length_undelimit_le _).trans h))

/-- Against a uniform random function, the reduction for an adversary whose requests have at most
`ℓ` bits is the typed CTR reduction for the block-mode adversary. -/
private theorem eval_prfIdealGame_ctrToPrfDistinguisher (adversary : OracleDistinguisher)
    (bit : Bool) {n ℓ : ℕ}
    (hℓ : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ ℓ) :
    ProbComp.eval (prfIdealGame id id (ctrToPrfDistinguisher adversary bit) n) =
      ProbComp.eval (PRF.idealExperiment
        (ctrReduction ctrModCounter ℓ bit (blockModeWordAdversary adversary n))) := by
  simp only [prfIdealGame, id_eq, PRF.idealExperiment, ProbComp.eval_bind]
  exact congrArg _ (funext fun f => eval_run_ctrToPrfDistinguisher adversary bit hℓ f)

/-- **Concrete CPA bound for counter mode**, after [BonehShoup2023], Theorem 5.3, (5.14). At
parameter `n`, an adversary making at most `Q` requests of at most `L ≤ 2 ^ n` bits has CPA
advantage against `ctrWordEncrypt family` at most the PRF advantages of
`ctrToPrfDistinguisher adversary false` and `ctrToPrfDistinguisher adversary true` plus
`2 (Q L) ^ 2 / 2 ^ n`. Requests of `L` bits ask for at most `L` blocks, so `Q L` bounds the blocks
encrypted in total. This is not the bound (5.14), which has one distinguisher with a factor `2`
and the collision term `2 Q ^ 2 ℓ / N` for `ℓ` blocks per request; see the module's deviations. -/
theorem advantage_ctrWordCPAGame_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n Q L : ℕ} (hQ : (adversary n []).IsQueryBounded Q)
    (hL : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ L)
    (hLn : L ≤ 2 ^ n) :
    (Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) adversary false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) adversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (prfRealGame id family (ctrToPrfDistinguisher adversary false) n))
        (ProbComp.eval (prfIdealGame id id (ctrToPrfDistinguisher adversary false) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (prfRealGame id family (ctrToPrfDistinguisher adversary true) n))
        (ProbComp.eval (prfIdealGame id id (ctrToPrfDistinguisher adversary true) n)) : ℝ) +
      2 * ((Q : ℝ) * L) ^ 2 / 2 ^ n := by
  rw [← eval_prfRealGame_ctrToPrfDistinguisher hlen adversary false n,
    ← eval_prfRealGame_ctrToPrfDistinguisher hlen adversary true n]
  have hcost := isCostBounded_blockModeWordAdversary hQ L
  have hintra : ∀ iv i j, i < L → j < L → i ≠ j → ctrModCounter iv i ≠ ctrModCounter iv j :=
    fun iv _ _ hi hj hij => ctrModCounter_injOn hLn iv hi hj hij
  have hiv : ∀ i < L, Function.Injective (fun iv : BitString n => ctrModCounter iv i) :=
    fun i _ => ctrModCounter_injective_left i
  have h₀ := advantage_idealExperiment_ctrReduction_le ctrModCounter L false hcost hintra hiv
  have h₁ := advantage_idealExperiment_ctrReduction_le ctrModCounter L true hcost hintra hiv
  rw [← eval_prfIdealGame_ctrToPrfDistinguisher adversary false hL] at h₀
  rw [← eval_prfIdealGame_ctrToPrfDistinguisher adversary true hL] at h₁
  refine (advantage_le_four _
    (ProbComp.eval (prfIdealGame id id (ctrToPrfDistinguisher adversary false) n))
    (ProbComp.eval (blockModeIdealExperiment L (blockModeWordAdversary adversary n)))
    (ProbComp.eval (prfIdealGame id id (ctrToPrfDistinguisher adversary true) n)) _).trans ?_
  rw [Nat.cast_mul] at h₀ h₁
  have hsplit : 2 * ((Q : ℝ) * L) ^ 2 / 2 ^ n =
      ((Q : ℝ) * L) ^ 2 / 2 ^ n + ((Q : ℝ) * L) ^ 2 / 2 ^ n := by ring
  rw [hsplit]
  linarith

private abbrev ctrKeystreamStepPad (n : ℕ) (iv : List Bool) :=
  ctrKeystreamStepWith (fun n r => BitString.listRow n 0 r) n iv

private abbrev ctrKeystreamQueriesPad (n : ℕ) (iv : List Bool) (blocks : ℕ) :=
  ctrKeystreamQueriesWith (fun n r => BitString.listRow n 0 r) n iv blocks

private theorem runWith_ctrMaskQueriesFrom_eq_pad {n : ℕ} {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (iv : BitString n) :
    ∀ (bs : List (BitString n)) (i : ℕ) (pre ksAcc : List Bool) (_ : ksAcc.length = pre.length)
      (state : State),
      ProbOracleComp.runWith oracle
          ((fun ms => List.zipWith xor ksAcc pre ++ (ms.zipWith (· + ·) bs).flatMap List.ofFn) <$>
            ProbOracleComp.simulate
              (fun x : BitString n => BitString.ofList n <$> ProbOracleComp.query ((), List.ofFn x))
              (ctrMaskQueriesFrom ctrModCounter iv i bs.length)) state =
        ProbOracleComp.runWith oracle
          ((fun st => List.zipWith xor st.2 (pre ++ bs.flatMap List.ofFn)) <$>
            OracleComp.iterate bs.length (ctrKeystreamStepPad n (List.ofFn iv)) (i, ksAcc)) state
  | [], i, pre, ksAcc, _, state => by simp [ctrMaskQueriesFrom, ProbOracleComp.runWith_pure]
  | b :: bs, i, pre, ksAcc, hpre, state => by
    simp only [List.length_cons, List.flatMap_cons, ctrMaskQueriesFrom,
      OracleComp.iterate_succ_bind, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ctrKeystreamStepPad, ctrKeystreamStepWith, ctrWordCounter_ofFn,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg ((oracle ((), List.ofFn (ctrModCounter iv i)) state).bind ·)
      (funext fun ⟨y, s⟩ => ?_)
    dsimp only [Prod.map_apply, id_eq]
    rw [BitString.listRow_zero, BitString.ofList_take]
    have ih := runWith_ctrMaskQueriesFrom_eq_pad oracle iv bs (i + 1)
      (pre ++ List.ofFn b) (ksAcc ++ List.ofFn (BitString.ofList n y)) (by simp [hpre]) s
    rw [List.zipWith_append hpre, ← BitString.ofFn_add] at ih
    simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.map, PMF.pure_bind, Prod.map,
      id_eq, List.zipWith_cons_cons, List.flatMap_cons, List.append_assoc, Function.comp_def]
      using ih

private theorem isOraclePPT_ctrReduction {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool fun n _ =>
      ProbOracleComp.simulate
        (fun x : BitString n => BitString.ofList n <$> ProbOracleComp.query ((), List.ofFn x))
        (ctrReduction ctrModCounter (L n) bit (blockModeWordAdversary adversary n)) := by
  have hpad : IsOraclePPT encBool fun n _ =>
      ProbOracleComp.simulate (fun request =>
        let m0 := undelimit request.2
        let m1 := dropDelimited request.2
        if blockPairValid n m0 m1 then do
          let iv ← ProbOracleComp.sample (BitString.sampleList n)
          if m0.length / n ≤ L n then
            let msg := if bit then m1 else m0
            (fun ks => iv ++ List.zipWith xor ks msg) <$>
              ctrKeystreamQueriesPad n iv (msg.length / n)
          else pure iv
        else pure []) (adversary n []) := by
    have _ := isOraclePPTOn_ctrKeystreamQueriesWith (fun n r => BitString.listRow n 0 r)
      (by realize_ppt) (fun n r _ => (BitString.length_listRow n 0 r).le)
      (input := encProd encUnary (encProd encBits encUnary))
      (n := fun p => p.1) (iv := fun p => p.2.1) (blocks := fun p => p.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
    cases bit <;> realize_oracle_ppt [blockPairValid]
  refine hpad.congr fun n _ _ oracle state => ?_
  simp only [ctrReduction, blockModeReduction, blockModeWordAdversary,
    ProbOracleComp.runWith_simulate]
  congr 2 with request s : 2
  unfold blockModeWordQuery
  set m0 := undelimit request.2
  set m1 := dropDelimited request.2
  dsimp only
  by_cases hvalid : blockPairValid n m0 m1 = true
  · simp only [hvalid, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      blockModeQueryProgram, ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList,
      BitString.uniformList, ProbComp.eval_uniform, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg ((PMF.uniformOfFintype (BitString n)).bind ·) (funext fun iv => ?_)
    have ⟨hlenEq, hm0⟩ : m0.length = m1.length ∧ m0.length % n = 0 := by
      simpa [blockPairValid] using hvalid
    have hmod : (if bit then m1 else m0).length % n = 0 := by cases bit <;> simp [← hlenEq, hm0]
    by_cases hcap : m0.length / n ≤ L n
    · have hsel := blockModeSelect_toBlocks bit hvalid hcap
      set msg := if bit then m1 else m0
      simp only [hcap, ↓reduceIte, hsel, BitString.length_toBlocks, ctrKeystreamQueriesPad,
        ctrKeystreamQueriesWith, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp, Prod.map, id_eq,
        Function.comp_def]
      have hks := congrArg (PMF.map fun p => (List.ofFn iv ++ p.1, p.2))
        (runWith_ctrMaskQueriesFrom_eq_pad oracle iv (BitString.toBlocks n msg) 0 [] [] rfl s)
      rw [BitString.length_toBlocks,
        BitString.flatMap_ofFn_toBlocks (Nat.dvd_of_mod_eq_zero hmod)] at hks
      simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate, PMF.map_comp,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Prod.map, id_eq, List.nil_append,
        List.zipWith_nil_left, Function.comp_def] using hks.symm
    · simp [hcap, blockModeSelect, BitString.length_toBlocks, ctrMaskQueriesFrom,
        ProbOracleComp.runWith_pure]
  · simp [hvalid]

/-- **Counter mode is CPA-secure for a pseudorandom function** ([BonehShoup2023], Section 5.4.2,
Theorem 5.3): if `family` is a `PseudorandomFunction`, randomized counter mode with `n`-bit
blocks at security parameter `n` has negligible many-query left-or-right CPA advantage on
equal-length pairs of whole blocks, against every uniform strict oracle-PPT adversary. The
source fixes a poly-bounded cap `ℓ` on the number of blocks; here there is no cap, which implies
the statement for every `ℓ`. -/
theorem PseudorandomFunction.indcpa_ctrWordEncrypt {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    SymmetricINDCPAOn blockPairValid BitString.sampleList (ctrWordEncrypt family) := by
  intro adversary hadversary
  obtain ⟨P, hPcomp, hP, hbounds⟩ := hadversary.exists_computable_queryBound
  have hq (n : ℕ) : (adversary n []).IsQueryBounded (P n) := by
    simpa only [List.length_nil, Nat.add_zero] using (hbounds n []).1
  have hl (n : ℕ) : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ P n := by
    simpa only [List.length_nil, Nat.add_zero] using (hbounds n []).2
  have hprfBit (bit : Bool) : Negligible fun n =>
      Game.advantage
        (ProbComp.eval (prfRealGame id family (ctrToPrfDistinguisher adversary bit) n))
        (ProbComp.eval (prfIdealGame id id (ctrToPrfDistinguisher adversary bit) n)) := by
    let D : OracleDistinguisher := fun n _ =>
      ProbOracleComp.simulate
        (fun x : BitString n => BitString.ofList n <$> ProbOracleComp.query ((), List.ofFn x))
        (ctrReduction ctrModCounter (P n) bit (blockModeWordAdversary adversary n))
    have hD := hprf.secure D (isOraclePPT_ctrReduction hPcomp hadversary bit)
    have hEq (n : ℕ) :
        ProbComp.eval (prfRealGame id family (ctrToPrfDistinguisher adversary bit) n) =
          ProbComp.eval (prfRealGame id family D n) ∧
        ProbComp.eval (prfIdealGame id id (ctrToPrfDistinguisher adversary bit) n) =
          ProbComp.eval (prfIdealGame id id D n) := by
      have hsim (f : BitString n → BitString n) :
          ProbComp.eval ((D n []).run fun req => pure (randomFunctionOracle n f req.2)) =
            ProbComp.eval ((ctrReduction ctrModCounter (P n) bit
              (blockModeWordAdversary adversary n)).run fun x => pure (f x)) := by
        simp only [D, ProbOracleComp.run_simulate, ProbOracleComp.run_map, ProbOracleComp.run_query,
          map_pure, randomFunctionOracle, List.length_ofFn, ↓reduceIte, BitString.ofList_ofFn]
      constructor
      · simp only [prfRealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList,
          BitString.uniformList, PMF.bind_map, Function.comp_def]
        refine congrArg _ (funext fun key => ?_)
        have hlen : ∀ k q, k.length = n → q.length = n → (family k q).length = n :=
          fun k q hk hq => (hprf.length_eq k q (hq.trans hk.symm)).trans hk
        simp_rw [← randomFunctionOracle_keyed hlen key]
        exact (eval_run_ctrToPrfDistinguisher adversary bit (hl n) _).trans (hsim _).symm
      · simp only [prfIdealGame, id_eq, ProbComp.eval_bind]
        exact congrArg _ (funext fun f =>
          (eval_run_ctrToPrfDistinguisher adversary bit (hl n) f).trans (hsim f).symm)
    simpa only [fun n => (hEq n).1, fun n => (hEq n).2] using hD
  have hprf₀ := hprfBit false
  have hprf₁ := hprfBit true
  negligible eventually (hP.eventually_lt_two_pow.mono fun n hn =>
    advantage_ctrWordCPAGame_le hprf.length_eq adversary (hq n) (hl n) hn.le)

end Cslib.Crypto
