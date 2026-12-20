/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IVStream.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.Encryption.OFBMode
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Output feedback mode from a uniform pseudorandom function

Output feedback (OFB) mode ([BonehShoup2023], Exercise 5.15(b), printed p. 212) encrypts a message
of `v` blocks `m[1], …, m[v]` under a key `k` by drawing a uniform initial value `x₀` and sending
`(x₀, c[1], …, c[v])` with `xᵢ = F(k, xᵢ₋₁)` and `c[i] = m[i] ⊕ xᵢ`. Here the security parameter
`n` is the block length: the PRF `family` takes `n`-bit keys and `n`-bit inputs to `n`-bit
outputs. A message is any word made of whole blocks. `ofbWordEncrypt` outputs the word
`x₀ ++ c`, and `ofbWordDecrypt` inverts it; both are the shared envelope `ivStreamEncrypt`,
`ivStreamDecrypt` with the chain keystream `ofbWordKeystream`. Each chain value is truncated to
`n` bits (`ofbWordStep`). For keys of length `n` this changes nothing; for other keys it keeps
the chain, and so encryption, polynomial-time.

Security is many-query left-or-right CPA security (`SymmetricINDCPAOn`, Attack Game 5.2) on
equal-length pairs of whole blocks (`blockPairValid`), in the standard model, against uniform
strict oracle-PPT adversaries. The PRF distinguisher `ofbToPrfDistinguisher adversary bit` is the
shared stream reduction `ivStreamToPrfDistinguisher` with the chain keystream queries
`ofbKeystreamQueries`: it runs the adversary and answers each admissible request itself, drawing
the initial value and obtaining each chain value with one query to its own function oracle on the
previous one, keeping at most `n` bits of the reply.

1. It is uniform strict oracle PPT whenever the adversary is
   (`isOraclePPT_ofbToPrfDistinguisher`).
2. Against the keyed oracle, its output law is that of the adversary in the CPA game with
   challenge bit `bit` (`eval_prfRealGame_ofbToPrfDistinguisher`).
3. Against a uniform random function, it is the typed reduction `ofbReduction` of `OFBMode.lean`
   run on the adversary read as a block-mode adversary (`blockModeWordAdversary`), and the typed
   chain-collision bound `advantage_idealExperiment_ofbReduction_le` applies. This gives the
   concrete bound `advantage_ofbWordCPAGame_le` and then
   `PseudorandomFunction.indcpa_ofbWordEncrypt`.

## Deviations from Exercise 5.15(b)

* **Any number of blocks.** The exercise fixes a poly-bounded `ℓ` and the message space `X^ℓ`.
  Here every whole-block length is admitted, which implies the statement for every `ℓ`.
* **Two fixed-bit distinguishers.** As for `prfCipher`, the bound uses the PRF advantages of
  `ofbToPrfDistinguisher adversary false` and `ofbToPrfDistinguisher adversary true`. Its collision
  term is `2 (Q B) (Q B + B) / 2 ^ n` for `Q` requests whose left messages have at most `B` blocks,
  from the typed bound `K (K + ℓ) / 2 ^ n` with `K = Q B` blocks in total and at most `ℓ = B` per
  request.

## Main definitions

* `Cslib.Crypto.ofbWordStep`, `Cslib.Crypto.ofbWordKeystream`: chain steps and keystream.
* `Cslib.Crypto.ofbWordEncrypt`, `Cslib.Crypto.ofbWordDecrypt`: the cipher on whole-block words.
* `Cslib.Crypto.ofbKeystreamStep`, `Cslib.Crypto.ofbKeystreamQueries`: the keystream from the
  function oracle.
* `Cslib.Crypto.ofbToPrfDistinguisher`: the reduction to the PRF game.

## Main results

* `Cslib.Crypto.ofbWordDecrypt_ofbWordEncrypt`: decryption inverts encryption.
* `Cslib.Crypto.isPPTOn_ofbWordEncrypt`, `Cslib.Crypto.computableInPolyTime_ofbWordDecrypt`:
  efficiency of the honest algorithms.
* `Cslib.Crypto.isOraclePPT_ofbToPrfDistinguisher`: the reduction is uniform strict oracle PPT.
* `Cslib.Crypto.eval_prfRealGame_ofbToPrfDistinguisher`: the real PRF game of the reduction is
  the CPA game.
* `Cslib.Crypto.advantage_ofbWordCPAGame_le`: the concrete CPA bound.
* `Cslib.Crypto.PseudorandomFunction.indcpa_ofbWordEncrypt`: OFB mode is CPA-secure for every
  `PseudorandomFunction`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.3 (Attack Game 5.2, printed pp. 181–182) and Exercise 5.15 (printed p. 212).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-! ### The cipher -/

/-- One OFB chain step under `family k`: the next chain value is the image of the current one,
truncated to `n` bits, and it is appended to the keystream so far. -/
@[expose]
def ofbWordStep (family : List Bool → List Bool → List Bool) (n : ℕ) (k : List Bool)
    (state : List Bool × List Bool) : List Bool × List Bool :=
  ((family k state.1).take n, state.2 ++ (family k state.1).take n)

/-- The keystream of `blocks` blocks under `family k` from initial value `iv`: the chain values
`x₁, …, x_blocks` after `x₀ = iv`, concatenated. -/
@[expose]
def ofbWordKeystream (family : List Bool → List Bool → List Bool) (n : ℕ) (k iv : List Bool)
    (blocks : ℕ) : List Bool :=
  ((ofbWordStep family n k)^[blocks] (iv, [])).2

/-- OFB encryption ([BonehShoup2023], Exercise 5.15(b)): draw a uniform `n`-bit initial value
`iv` and output `iv` followed by the message XORed with the keystream of `msg.length / n`
blocks. -/
@[expose]
noncomputable def ofbWordEncrypt (family : List Bool → List Bool → List Bool) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  ivStreamEncrypt (ofbWordKeystream family)

/-- OFB decryption: accept an `n`-bit initial value followed by whole blocks, and XOR the blocks
with the keystream from that initial value. -/
@[expose]
def ofbWordDecrypt (family : List Bool → List Bool → List Bool) :
    ℕ → List Bool → List Bool → Option (List Bool) :=
  ivStreamDecrypt (ofbWordKeystream family)

/-- Under a key of length `n`, a family with `n`-bit outputs on `n`-bit inputs produces a
keystream of `blocks * n` bits from an `n`-bit initial value. -/
theorem length_ofbWordKeystream {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {k : List Bool} (hk : k.length = n) {iv : List Bool} (hiv : iv.length = n)
    (blocks : ℕ) :
    (ofbWordKeystream family n k iv blocks).length = blocks * n := by
  have hstep (state : List Bool × List Bool) (hstate : state.1.length = n) :
      (ofbWordStep family n k state).1.length = n ∧
        (ofbWordStep family n k state).2.length = state.2.length + n := by
    have hy : (family k state.1).length = n := by rw [hlen k _ (by rw [hstate, hk]), hk]
    simp [ofbWordStep, hy]
  have hloop : ∀ (b : ℕ) (state : List Bool × List Bool), state.1.length = n →
      ((ofbWordStep family n k)^[b] state).2.length = state.2.length + b * n := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      intro state hstate
      rw [Function.iterate_succ_apply, ih _ (hstep state hstate).1, (hstep state hstate).2]
      ring
  simpa [ofbWordKeystream] using hloop blocks (iv, []) hiv

/-- Decryption inverts encryption on whole-block messages under keys of length `n`. -/
theorem ofbWordDecrypt_ofbWordEncrypt {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {k : List Bool} (hk : k.length = n) {msg : List Bool} (hmsg : msg.length % n = 0)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (ofbWordEncrypt family n k msg)).support) :
    ofbWordDecrypt family n k ct = some msg :=
  ivStreamDecrypt_ivStreamEncrypt (fun _ hiv => length_ofbWordKeystream hlen hk hiv _) hmsg hct

/-! ### Efficiency of the honest algorithms -/

/-- The keystream is computable in polynomial time from the family's evaluator: every chain value
has at most `n` bits, so each step grows the encoded state by at most `3 n` bits. -/
theorem computableInPolyTime_ofbWordKeystream {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {n blocks : α → ℕ} {k iv : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hk : ComputableInPolyTime k input encBits)
    (hiv : ComputableInPolyTime iv input encBits)
    (hblocks : ComputableInPolyTime blocks input encUnary) :
    ComputableInPolyTime (fun a => ofbWordKeystream family (n a) (k a) (iv a) (blocks a))
      input encBits := by
  have hloop := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (encState := encProd encBits encBits) (count := blocks)
    (init := fun a => (iv a, ([] : List Bool)))
    (step := fun a state => ofbWordStep family (n a) (k a) state)
    hblocks (by realize_ppt) (by realize_ppt [ofbWordStep])
    (growth := fun a => n a * 3)
    ⟨by growth_poly, fun a state => by
      have htake := List.length_take_le (n a) (family (k a) state.1)
      enc_len [ofbWordStep]⟩
  exact (ComputableInPolyTime.snd _ _).comp hloop

/-- The keystream as a function of `(n, k, iv, blocks)` is computable in polynomial time. -/
private theorem computableInPolyTime_ofbWordKeystream_tuple
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun ((n, k, iv, blocks) : ℕ × List Bool × List Bool × ℕ) =>
        ofbWordKeystream family n k iv blocks)
      (encProd encUnary (encProd encBits (encProd encBits encUnary))) encBits :=
  computableInPolyTime_ofbWordKeystream hpoly (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- OFB encryption is uniformly strict PPT in `(n, k, msg)`. -/
theorem isPPTOn_ofbWordEncrypt {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ((n, k, msg) : ℕ × List Bool × List Bool) => ofbWordEncrypt family n k msg) :=
  isPPTOn_ivStreamEncrypt (computableInPolyTime_ofbWordKeystream_tuple hpoly)

/-- OFB decryption is computable in polynomial time on `(n, k, ct)`. -/
theorem computableInPolyTime_ofbWordDecrypt {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun ((n, k, ct) : ℕ × List Bool × List Bool) => ofbWordDecrypt family n k ct)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  computableInPolyTime_ivStreamDecrypt (computableInPolyTime_ofbWordKeystream_tuple hpoly)

/-! ### The reduction to the PRF game -/

/-- One chain value from the function oracle: query the current chain value, keep at most `n`
bits of the reply as the next one and append it to the keystream so far. -/
@[expose]
def ofbKeystreamStep (n : ℕ) (state : List Bool × List Bool) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  (fun y => (y, state.2 ++ y)) <$> (List.take n <$> ProbOracleComp.query ((), state.1))

/-- The keystream of `blocks` blocks from the function oracle, with one query per block. -/
@[expose]
def ofbKeystreamQueries (n : ℕ) (iv : List Bool) (blocks : ℕ) :
    FunctionOracleComp Unit (List Bool) :=
  Prod.snd <$> OracleComp.iterate blocks (ofbKeystreamStep n) (iv, [])

/-- The PRF distinguisher built from a left-or-right CPA adversary against OFB mode: the shared
stream reduction `ivStreamToPrfDistinguisher` with the chain keystream queries
`ofbKeystreamQueries`. -/
noncomputable abbrev ofbToPrfDistinguisher (adversary : OracleDistinguisher) (bit : Bool) :
    OracleDistinguisher :=
  ivStreamToPrfDistinguisher ofbKeystreamQueries adversary bit

/-- Answered by a deterministic oracle `g`, the keystream queries iterate the chain step that
replaces the chain value by `g` of it, truncated to `n` bits. -/
theorem run_ofbKeystreamQueries {n : ℕ} (g : List Bool → List Bool) (iv : List Bool)
    (blocks : ℕ) :
    (ofbKeystreamQueries n iv blocks).run (fun request => pure (g request.2)) =
      pure (((fun state : List Bool × List Bool =>
        ((g state.1).take n, state.2 ++ (g state.1).take n))^[blocks] (iv, [])).2) := by
  have hloop (b : ℕ) (state : List Bool × List Bool) :
      ProbOracleComp.run (OracleComp.iterate b (ofbKeystreamStep n) state)
        (fun request => pure (g request.2)) =
      pure ((fun state : List Bool × List Bool =>
        ((g state.1).take n, state.2 ++ (g state.1).take n))^[b] state) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.run_bind, ih, pure_bind, ofbKeystreamStep,
        Function.iterate_succ_apply']
      simp
  rw [ofbKeystreamQueries, ProbOracleComp.run_map, hloop, map_pure]

/-- Answered by the keyed oracle under a key of length `n`, the keystream queries from an `n`-bit
initial value compute the keystream. -/
theorem run_ofbKeystreamQueries_prfOracle {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {k : List Bool} (hk : k.length = n) {iv : List Bool} (hiv : iv.length = n)
    (blocks : ℕ) :
    (ofbKeystreamQueries n iv blocks).run (fun request => pure (prfOracle family n k request.2)) =
      pure (ofbWordKeystream family n k iv blocks) := by
  have hchain : ∀ (b : ℕ) (state : List Bool × List Bool), state.1.length = n →
      (fun state : List Bool × List Bool =>
        ((prfOracle family n k state.1).take n,
          state.2 ++ (prfOracle family n k state.1).take n))^[b] state =
        (ofbWordStep family n k)^[b] state := by
    intro b
    induction b with
    | zero => intro _ _; rfl
    | succ b ih =>
      intro state hstate
      have hy : (family k state.1).length = n := by rw [hlen k _ (by rw [hstate, hk]), hk]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [prfOracle, hstate, ↓reduceIte]
      exact ih _ (by simp [hy])
  rw [run_ofbKeystreamQueries, hchain _ _ hiv, ofbWordKeystream]

/-- **Real game.** Against the keyed oracle, `ofbToPrfDistinguisher adversary bit` has the output
law of `adversary` in the OFB CPA game with challenge bit `bit`. -/
theorem eval_prfRealGame_ofbToPrfDistinguisher {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary bit) n) =
      ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt family) adversary bit n) :=
  eval_prfRealGame_ivStreamToPrfDistinguisher
    (fun _ hk _ hiv blocks => run_ofbKeystreamQueries_prfOracle hlen hk hiv blocks) adversary bit

private def ofbKeystreamStepWith (post : ℕ → List Bool → List Bool) (n : ℕ)
    (state : List Bool × List Bool) : FunctionOracleComp Unit (List Bool × List Bool) :=
  (fun raw => let y := post n raw; (y, state.2 ++ y)) <$>
    (List.take n <$> ProbOracleComp.query ((), state.1))

private def ofbKeystreamQueriesWith (post : ℕ → List Bool → List Bool) (n : ℕ) (iv : List Bool)
    (blocks : ℕ) : FunctionOracleComp Unit (List Bool) :=
  Prod.snd <$> OracleComp.iterate blocks (ofbKeystreamStepWith post n) (iv, [])

private theorem isOraclePPTOn_ofbKeystreamQueriesWith {α : Type} {input : α ↪ List Bool}
    (post : ℕ → List Bool → List Bool)
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpostLen : ∀ n r, r.length ≤ n → (post n r).length ≤ n)
    {n blocks : α → ℕ} {iv : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hiv : ComputableInPolyTime iv input encBits)
    (hblocks : ComputableInPolyTime blocks input encUnary) :
    IsOraclePPTOn (Operation := Unit) input encBits
      (fun a => ofbKeystreamQueriesWith post (n a) (iv a) (blocks a)) := by
  have _ := IsOraclePPTOn.iterateWith_of_bounded_growth
    (stateEncoding := encProd encBits encBits)
    (initial := fun a => (iv a, ([] : List Bool))) (count := blocks)
    (step := fun a state => ofbKeystreamStepWith post (n a) state)
    hblocks (by realize_ppt) (by realize_ppt [ofbKeystreamStepWith])
    (growth := fun a => n a * 3) (by growth_poly)
    (fun a state next hnext => by
      supp_cases hnext [ofbKeystreamStepWith] with ⟨raw, ⟨reply, -, rfl⟩, rfl⟩
      have hlen := hpostLen (n a) (reply.take (n a)) (List.length_take_le (n a) reply)
      enc_len)
  realize_ppt [ofbKeystreamQueriesWith]

/-- The keystream queries are strict oracle PPT: each step makes one charged query and grows the
encoded state by at most `3 n` bits. -/
private theorem isOraclePPTOn_ofbKeystreamQueries {α : Type} {input : α ↪ List Bool}
    {n blocks : α → ℕ} {iv : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hiv : ComputableInPolyTime iv input encBits)
    (hblocks : ComputableInPolyTime blocks input encUnary) :
    IsOraclePPTOn (Operation := Unit) input encBits
      (fun a => ofbKeystreamQueries (n a) (iv a) (blocks a)) :=
  isOraclePPTOn_ofbKeystreamQueriesWith (fun _ c => c) (by realize_ppt) (fun _ _ h => h)
    hn hiv hblocks

/-- **Efficiency of the reduction.** For every uniform strict oracle-PPT adversary,
`ofbToPrfDistinguisher adversary bit` is uniform strict oracle PPT. -/
theorem isOraclePPT_ofbToPrfDistinguisher {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool (ofbToPrfDistinguisher adversary bit) :=
  isOraclePPT_ivStreamToPrfDistinguisher
    (isOraclePPTOn_ofbKeystreamQueries (by fun_prop) (by fun_prop) (by fun_prop)) hadversary bit

/-! ### The ideal game -/

/-- From the bits of `x`, the chain against a random table `f` produces the bits of the typed
chain `ofbChain f x`. -/
private theorem iterate_randomFunction_ofFn {n : ℕ} (f : BitString n → BitString n) (b : ℕ)
    (x : BitString n) (acc : List Bool) :
    ((fun state : List Bool × List Bool =>
        ((randomFunctionOracle n f state.1).take n,
          state.2 ++ (randomFunctionOracle n f state.1).take n))^[b] (List.ofFn x, acc)).2 =
      acc ++ (ofbChain f x b).flatMap List.ofFn := by
  induction b generalizing x acc with
  | zero => simp [ofbChain]
  | succ b ih =>
    rw [Function.iterate_succ_apply]
    simp only [take_randomFunctionOracle_ofFn]
    rw [ih, ofbChain, List.flatMap_cons, List.append_assoc]

/-- Answered by the oracle of a fixed function `f`, the keystream queries from the bits of `iv`
compute the bits of the typed chain `ofbChain f iv blocks`. -/
private theorem run_ofbKeystreamQueries_randomFunction {n : ℕ} (f : BitString n → BitString n)
    (iv : BitString n) (blocks : ℕ) :
    (ofbKeystreamQueries n (List.ofFn iv) blocks).run
        (fun request => pure (randomFunctionOracle n f request.2)) =
      pure ((ofbChain f iv blocks).flatMap List.ofFn) := by
  rw [run_ofbKeystreamQueries, iterate_randomFunction_ofFn, List.nil_append]

/-- Against the random-function oracle of any table `f`, `ofbToPrfDistinguisher adversary bit` has
the law of `ofbReduction B bit (blockModeWordAdversary adversary n)` run against `f`, when left
messages have at most `B` blocks. This single identity covers both `prfIdealGame` (uniform `f`) and
`prfRealGame` for any length-preserving family via `randomFunctionOracle_keyed`. -/
private theorem eval_run_ofbToPrfDistinguisher (adversary : OracleDistinguisher) (bit : Bool)
    {n B : ℕ} (hB : (adversary n []).QueriesSatisfy fun request =>
      (undelimit request.2).length / n ≤ B)
    (f : BitString n → BitString n) :
    ProbComp.eval (((ofbToPrfDistinguisher adversary bit) n []).run
        fun request => pure (randomFunctionOracle n f request.2)) =
      ProbComp.eval
        ((ofbReduction B bit (blockModeWordAdversary adversary n)).run fun x => pure (f x)) :=
  eval_run_ivStreamToPrfDistinguisher
    (keystreamBlocks := fun iv blocks => ofbChain f iv blocks)
    (fun iv blocks => length_ofbChain f iv blocks)
    (fun iv blocks => run_ofbChainQueries f iv blocks)
    (run_ofbKeystreamQueries_randomFunction f) adversary bit hB

/-- Against a uniform random function, the reduction for an adversary whose left messages have at
most `B` blocks is the typed OFB reduction for the block-mode adversary. -/
private theorem eval_prfIdealGame_ofbToPrfDistinguisher (adversary : OracleDistinguisher)
    (bit : Bool) {n B : ℕ}
    (hB : (adversary n []).QueriesSatisfy fun request => (undelimit request.2).length / n ≤ B) :
    ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary bit) n) =
      ProbComp.eval (PRF.idealExperiment
        (ofbReduction B bit (blockModeWordAdversary adversary n))) := by
  simp only [prfIdealGame, id_eq, PRF.idealExperiment, ProbComp.eval_bind]
  exact congrArg _ (funext fun f => eval_run_ofbToPrfDistinguisher adversary bit hB f)

/-- **Concrete CPA bound for OFB mode**, after [BonehShoup2023], Exercise 5.15(b), which asks for
CPA security and states no concrete bound. At parameter `n`, an adversary making at most `Q`
requests whose left messages have at most `B` blocks has CPA advantage against
`ofbWordEncrypt family` at most the PRF advantages of `ofbToPrfDistinguisher adversary false` and
`ofbToPrfDistinguisher adversary true` plus `2 (Q B) (Q B + B) / 2 ^ n`, from the typed
chain-collision bound. -/
theorem advantage_ofbWordCPAGame_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n Q B : ℕ} (hQ : (adversary n []).IsQueryBounded Q)
    (hB : (adversary n []).QueriesSatisfy fun request => (undelimit request.2).length / n ≤ B) :
    (Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt family) adversary false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt family) adversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary false) n))
        (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary false) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary true) n))
        (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary true) n)) : ℝ) +
      2 * ((Q : ℝ) * B) * ((Q : ℝ) * B + B) / 2 ^ n := by
  rw [← eval_prfRealGame_ofbToPrfDistinguisher hlen adversary false n,
    ← eval_prfRealGame_ofbToPrfDistinguisher hlen adversary true n]
  have hcost := isCostBounded_blockModeWordAdversary hQ B
  have h₀ := advantage_idealExperiment_ofbReduction_le B false hcost
  have h₁ := advantage_idealExperiment_ofbReduction_le B true hcost
  rw [← eval_prfIdealGame_ofbToPrfDistinguisher adversary false hB] at h₀
  rw [← eval_prfIdealGame_ofbToPrfDistinguisher adversary true hB] at h₁
  refine (advantage_le_four _
    (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary false) n))
    (ProbComp.eval (blockModeIdealExperiment B (blockModeWordAdversary adversary n)))
    (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary true) n)) _).trans ?_
  rw [Nat.cast_mul] at h₀ h₁
  ring_nf at h₀ h₁ ⊢
  linarith

private abbrev ofbKeystreamStepPad (n : ℕ) :=
  ofbKeystreamStepWith (fun n r => BitString.listRow n 0 r) n

private abbrev ofbKeystreamQueriesPad (n : ℕ) (iv : List Bool) (blocks : ℕ) :=
  ofbKeystreamQueriesWith (fun n r => BitString.listRow n 0 r) n iv blocks

private theorem runWith_ofbChainQueries_eq_pad {n : ℕ} {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) :
    ∀ (bs : List (BitString n)) (x : BitString n) (pre ksAcc : List Bool)
      (_ : ksAcc.length = pre.length) (state : State),
      ProbOracleComp.runWith oracle
          ((fun ms => List.zipWith xor ksAcc pre ++ (ms.zipWith (· + ·) bs).flatMap List.ofFn) <$>
            ProbOracleComp.simulate
              (fun y : BitString n => BitString.ofList n <$> ProbOracleComp.query ((), List.ofFn y))
              (ofbChainQueries x bs.length)) state =
        ProbOracleComp.runWith oracle
          ((fun st => List.zipWith xor st.2 (pre ++ bs.flatMap List.ofFn)) <$>
            OracleComp.iterate bs.length (ofbKeystreamStepPad n) (List.ofFn x, ksAcc)) state
  | [], x, pre, ksAcc, _, state => by simp [ofbChainQueries, ProbOracleComp.runWith_pure]
  | b :: bs, x, pre, ksAcc, hpre, state => by
    simp only [List.length_cons, List.flatMap_cons, ofbChainQueries, OracleComp.iterate_succ_bind,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ofbKeystreamStepPad, ofbKeystreamStepWith, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg ((oracle ((), List.ofFn x) state).bind ·) (funext fun ⟨y, s⟩ => ?_)
    dsimp only [Prod.map_apply, id_eq]
    rw [BitString.listRow_zero, BitString.ofList_take]
    have ih := runWith_ofbChainQueries_eq_pad oracle bs (BitString.ofList n y)
      (pre ++ List.ofFn b) (ksAcc ++ List.ofFn (BitString.ofList n y)) (by simp [hpre]) s
    rw [List.zipWith_append hpre, ← BitString.ofFn_add] at ih
    simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.map, PMF.pure_bind, Prod.map,
      id_eq, List.zipWith_cons_cons, List.flatMap_cons, List.append_assoc, Function.comp_def]
      using ih

private theorem isOraclePPT_ofbReduction {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool fun n _ =>
      ProbOracleComp.simulate
        (fun x : BitString n => BitString.ofList n <$> ProbOracleComp.query ((), List.ofFn x))
        (ofbReduction (L n) bit (blockModeWordAdversary adversary n)) := by
  have hpad : IsOraclePPT encBool fun n _ =>
      ProbOracleComp.simulate (fun request =>
        let m0 := undelimit request.2
        let m1 := dropDelimited request.2
        if blockPairValid n m0 m1 then do
          let iv ← ProbOracleComp.sample (BitString.sampleList n)
          if m0.length / n ≤ L n then
            let msg := if bit then m1 else m0
            (fun ks => iv ++ List.zipWith xor ks msg) <$>
              ofbKeystreamQueriesPad n iv (msg.length / n)
          else pure iv
        else pure []) (adversary n []) := by
    have _ := isOraclePPTOn_ofbKeystreamQueriesWith (fun n r => BitString.listRow n 0 r)
      (by realize_ppt) (fun n r _ => (BitString.length_listRow n 0 r).le)
      (input := encProd encUnary (encProd encBits encUnary))
      (n := fun p => p.1) (iv := fun p => p.2.1) (blocks := fun p => p.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
    cases bit <;> realize_oracle_ppt [blockPairValid]
  refine hpad.congr fun n _ _ oracle state => ?_
  simp only [ofbReduction, blockModeReduction, blockModeWordAdversary,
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
      simp only [hcap, ↓reduceIte, hsel, BitString.length_toBlocks, ofbKeystreamQueriesPad,
        ofbKeystreamQueriesWith, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp, Prod.map, id_eq,
        Function.comp_def]
      have hks := congrArg (PMF.map fun p => (List.ofFn iv ++ p.1, p.2))
        (runWith_ofbChainQueries_eq_pad oracle (BitString.toBlocks n msg) iv [] [] rfl s)
      rw [BitString.length_toBlocks,
        BitString.flatMap_ofFn_toBlocks (Nat.dvd_of_mod_eq_zero hmod)] at hks
      simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate, PMF.map_comp,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Prod.map, id_eq, List.nil_append,
        List.zipWith_nil_left, Function.comp_def] using hks.symm
    · simp [hcap, blockModeSelect, BitString.length_toBlocks, ofbChainQueries,
        ProbOracleComp.runWith_pure]
  · simp [hvalid]

/-- **OFB mode is CPA-secure for a pseudorandom function** ([BonehShoup2023], Exercise 5.15(b)):
if `family` is a `PseudorandomFunction`, OFB mode with `n`-bit blocks at security parameter `n`
has negligible many-query left-or-right CPA advantage on equal-length pairs of whole blocks,
against every uniform strict oracle-PPT adversary. The exercise fixes the number of blocks `ℓ`;
here every number of blocks is admitted. -/
theorem PseudorandomFunction.indcpa_ofbWordEncrypt {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    SymmetricINDCPAOn blockPairValid BitString.sampleList (ofbWordEncrypt family) := by
  intro adversary hadversary
  obtain ⟨c, d, hbounds⟩ := hadversary.query_bounds
  let P : ℕ → ℕ := fun n => c * (n + 2) ^ d
  have hPcomp : ComputableInPolyTime P encUnary encUnary := by realize_ppt
  have hq (n : ℕ) : (adversary n []).IsQueryBounded (P n) := by
    simpa only [P, List.length_nil, Nat.add_zero] using (hbounds n []).1
  have hl (n : ℕ) : (adversary n []).QueriesSatisfy fun request =>
      (undelimit request.2).length / n ≤ P n := by
    have hbit : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ P n := by
      simpa only [P, List.length_nil, Nat.add_zero] using (hbounds n []).2
    exact hbit.mono fun _ h => (Nat.div_le_self _ _).trans ((length_undelimit_le _).trans h)
  have hprfBit (bit : Bool) : Negligible fun n =>
      Game.advantage
        (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary bit) n))
        (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary bit) n)) := by
    let D : OracleDistinguisher := fun n _ =>
      ProbOracleComp.simulate
        (fun x : BitString n => BitString.ofList n <$> ProbOracleComp.query ((), List.ofFn x))
        (ofbReduction (P n) bit (blockModeWordAdversary adversary n))
    have hD := hprf.secure D (isOraclePPT_ofbReduction hPcomp hadversary bit)
    have hEq (n : ℕ) :
        ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary bit) n) =
          ProbComp.eval (prfRealGame id family D n) ∧
        ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary bit) n) =
          ProbComp.eval (prfIdealGame id id D n) := by
      have hsim (f : BitString n → BitString n) :
          ProbComp.eval ((D n []).run fun req => pure (randomFunctionOracle n f req.2)) =
            ProbComp.eval ((ofbReduction (P n) bit (blockModeWordAdversary adversary n)).run
              fun x => pure (f x)) := by
        simp only [D, ProbOracleComp.run_simulate, ProbOracleComp.run_map, ProbOracleComp.run_query,
          map_pure, randomFunctionOracle, List.length_ofFn, ↓reduceIte, BitString.ofList_ofFn]
      constructor
      · simp only [prfRealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList,
          BitString.uniformList, PMF.bind_map, Function.comp_def]
        refine congrArg _ (funext fun key => ?_)
        have hlen : ∀ k q, k.length = n → q.length = n → (family k q).length = n :=
          fun k q hk hq => (hprf.length_eq k q (hq.trans hk.symm)).trans hk
        simp_rw [← randomFunctionOracle_keyed hlen key]
        exact (eval_run_ofbToPrfDistinguisher adversary bit (hl n) _).trans (hsim _).symm
      · simp only [prfIdealGame, id_eq, ProbComp.eval_bind]
        exact congrArg _ (funext fun f =>
          (eval_run_ofbToPrfDistinguisher adversary bit (hl n) f).trans (hsim f).symm)
    simpa only [fun n => (hEq n).1, fun n => (hEq n).2] using hD
  have hprf₀ := hprfBit false
  have hprf₁ := hprfBit true
  negligible using fun n => advantage_ofbWordCPAGame_le hprf.length_eq adversary (hq n) (hl n)

end Cslib.Crypto
