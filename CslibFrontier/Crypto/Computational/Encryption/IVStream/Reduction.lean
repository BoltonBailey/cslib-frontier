/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.BlockModeWord
public import CslibFrontier.Crypto.Computational.Encryption.IVStream
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizeOraclePPT

/-!
# The PRF reduction for random-IV modes

A random-IV mode encrypts as the envelope `ivModeEncrypt body` of `IVStream.lean`: it draws a
uniform `n`-bit initial value `iv` and outputs `iv` followed by a body computed from the key,
`iv` and the message. Randomized counter mode and output feedback mode are the stream case, whose
body XORs the message with a keystream. The reduction of the proof of [BonehShoup2023],
Theorem 5.3, written there for counter mode, works for any such mode built from a pseudorandom
function: the PRF distinguisher runs the CPA adversary and answers each admissible left-or-right
request itself, drawing the initial value and computing the body with queries to its own function
oracle. The modes differ only in the program `bodyQueries n iv msg` that computes the body of
message `msg` from initial value `iv`; the program may depend on the message, as CBC mode's does.
`ivModeToPrfDistinguisher bodyQueries` is the reduction for any such program.

1. The distinguisher is uniform strict oracle PPT whenever the adversary is and `bodyQueries` is
   strict oracle PPT on `(1ⁿ, iv, msg)` (`isOraclePPT_ivModeToPrfDistinguisher`).
2. Against the keyed oracle, if the body queries compute `body n k iv msg` from every `n`-bit
   initial value on whole-block messages, its output law is that of the adversary in the CPA game
   of `ivModeEncrypt body` (`eval_prfRealGame_ivModeToPrfDistinguisher`).
3. Against a uniform random function, if the body queries compute the bits of the blocks that a
   typed per-query program computes, it is that program simulated on the adversary read as a
   block-mode adversary (`blockModeWordAdversary`)
   (`eval_prfIdealGame_ivModeToPrfDistinguisher`). The typed collision bounds of each mode then
   apply.

The stream case `ivStreamToPrfDistinguisher keystreamQueries` takes a program
`keystreamQueries n iv blocks` that obtains the keystream of `blocks` blocks; its three results
(`isOraclePPT_ivStreamToPrfDistinguisher`, `eval_prfRealGame_ivStreamToPrfDistinguisher`,
`eval_prfIdealGame_ivStreamToPrfDistinguisher`) are instances of the three above.

## Main definitions

* `Cslib.Crypto.ivModeToPrfDistinguisher`: the PRF distinguisher built from a CPA adversary.
* `Cslib.Crypto.ivStreamToPrfDistinguisher`: the stream case, for keystream queries.

## Main results

* `Cslib.Crypto.isOraclePPT_ivModeToPrfDistinguisher`,
  `Cslib.Crypto.isOraclePPT_ivModeToPrfDistinguisher_blockLen`,
  `Cslib.Crypto.isOraclePPT_ivStreamToPrfDistinguisher`: the reduction is uniform strict oracle
  PPT.
* `Cslib.Crypto.isQueryBounded_ivModeToPrfDistinguisher`,
  `Cslib.Crypto.isQueryBounded_ivStreamToPrfDistinguisher`: explicit oracle query bounds for the
  reduction.
* `Cslib.Crypto.eval_prfRealGame_ivModeToPrfDistinguisher`,
  `Cslib.Crypto.eval_prfRealGame_ivStreamToPrfDistinguisher`: the real PRF game of the reduction
  is the CPA game.
* `Cslib.Crypto.eval_run_ivModeToPrfDistinguisher`,
  `Cslib.Crypto.eval_run_ivStreamToPrfDistinguisher`: table-level comparison against any fixed
  random-function table `f`.
* `Cslib.Crypto.eval_prfIdealGame_ivModeToPrfDistinguisher`,
  `Cslib.Crypto.eval_prfIdealGame_ivStreamToPrfDistinguisher`: the ideal PRF game of the reduction
  is a typed block-mode reduction against a random function, specialized from the table-level laws.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 5.3 (printed p. 191).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- The reduction's answer to one left-or-right request, for a program `bodyQueries n iv msg` that
computes the body of `msg` from initial value `iv` with queries to the function oracle
([BonehShoup2023], proof of Theorem 5.3): on an admissible pair, draw a uniform `n`-bit initial
value and output it followed by the body of the message selected by `bit`; answer inadmissible
requests with `[]` and no query. -/
private noncomputable def ivModePrfHandler
    (bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)) (n : ℕ)
    (bit : Bool) (request : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let m0 := undelimit request.2
  let m1 := dropDelimited request.2
  if blockPairValid n m0 m1 then do
    let iv ← ProbOracleComp.sample (BitString.sampleList n)
    (iv ++ ·) <$> bodyQueries n iv (if bit then m1 else m0)
  else
    pure []

/-- The PRF distinguisher built from a left-or-right CPA adversary against a random-IV mode with
body queries `bodyQueries` ([BonehShoup2023], proof of Theorem 5.3): run the adversary and answer
every request itself. On an admissible pair it draws a uniform `n`-bit initial value and answers
with that value followed by the body that `bodyQueries` computes, with queries to the function
oracle, for the message selected by `bit`; it answers an inadmissible request with `[]` and no
query. -/
noncomputable def ivModeToPrfDistinguisher
    (bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool))
    (adversary : OracleDistinguisher) (bit : Bool) : OracleDistinguisher :=
  fun n _ => ProbOracleComp.simulate (ivModePrfHandler bodyQueries n bit) (adversary n [])

/-! ### Efficiency -/

/-- **Efficiency of the reduction at a reindexed block length.** When `blockLen` is computable in
polynomial time in unary, running `ivModeToPrfDistinguisher` at block width `blockLen n` on
`adversary n []` is uniform strict oracle PPT whenever `adversary` is. -/
theorem isOraclePPT_ivModeToPrfDistinguisher_blockLen
    {blockLen : ℕ → ℕ} (hblock : ComputableInPolyTime blockLen encUnary encUnary)
    {bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)}
    (hbody : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => bodyQueries n iv msg))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool fun n aux =>
      ivModeToPrfDistinguisher bodyQueries (fun _ _ => adversary n []) bit (blockLen n) aux := by
  cases bit <;>
    realize_oracle_ppt [ivModeToPrfDistinguisher, ivModePrfHandler, blockPairValid]

/-- **Efficiency of the reduction.** If the body queries are strict oracle PPT on
`(1ⁿ, iv, msg)`, then for every uniform strict oracle-PPT adversary,
`ivModeToPrfDistinguisher bodyQueries adversary bit` is uniform strict oracle PPT. -/
theorem isOraclePPT_ivModeToPrfDistinguisher
    {bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)}
    (hbody : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => bodyQueries n iv msg))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool (ivModeToPrfDistinguisher bodyQueries adversary bit) :=
  isOraclePPT_ivModeToPrfDistinguisher_blockLen ComputableInPolyTime.id' hbody hadversary bit

/-- **Query budget of `ivModeToPrfDistinguisher`.** If `bodyQueries n iv msg` makes at most
`K (msg.length / n)` oracle queries, and `adversary n []` makes at most `Q` CPA requests each
incurring cost at most `L` on admissible pairs, then the reduction makes at most `Q * L` oracle
queries. -/
theorem isQueryBounded_ivModeToPrfDistinguisher
    {bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)}
    {K : ℕ → ℕ} {n : ℕ}
    (hbody : ∀ iv msg, (bodyQueries n iv msg).IsQueryBounded (K (msg.length / n)))
    {adversary : OracleDistinguisher} (bit : Bool) (aux : List Bool) {Q L : ℕ}
    (hQ : (adversary n []).IsQueryBounded Q)
    (hL : (adversary n []).QueriesSatisfy fun request =>
      blockPairValid n (undelimit request.2) (dropDelimited request.2) = true →
        K ((undelimit request.2).length / n) ≤ L) :
    ((ivModeToPrfDistinguisher bodyQueries adversary bit) n aux).IsQueryBounded (Q * L) := by
  let cost : Unit × List Bool → ℕ := fun request =>
    if blockPairValid n (undelimit request.2) (dropDelimited request.2) = true then
      K ((undelimit request.2).length / n)
    else 0
  have hhandler : ∀ request : Unit × List Bool,
      (ivModePrfHandler bodyQueries n bit request).IsQueryBounded (cost request) := by
    intro request
    dsimp only [ivModePrfHandler, cost]
    by_cases hvalid : blockPairValid n (undelimit request.2) (dropDelimited request.2) = true
    · have hm : (undelimit request.2).length = (dropDelimited request.2).length := by
        simpa [blockPairValid] using ((Bool.and_eq_true _ _).mp hvalid).1
      have heq : (if bit then dropDelimited request.2 else undelimit request.2).length =
          (undelimit request.2).length := by
        cases bit <;> simp [hm]
      simp only [hvalid, ↓reduceIte]
      have hbd := OracleComp.IsCostBounded.bind
        (ProbOracleComp.isCostBounded_sample (spec := fun _ : Unit × List Bool => List Bool)
          (fun _ => 1) (BitString.sampleList n))
        fun iv => by
          have hb := (OracleComp.isCostBounded_map_iff (iv ++ ·)
            (bodyQueries n iv (if bit then dropDelimited request.2 else undelimit request.2))
            _).mpr (hbody iv _)
          rwa [heq] at hb
      simpa only [Nat.zero_add] using hbd
    · simp only [hvalid]
      exact OracleComp.IsCostBounded.pure [] 0
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (adversary n []) (Q * L) :=
    hQ.mul_of_le_of_queriesSatisfy hL fun q hq => by
      cases q with
      | inl _ => exact Nat.zero_le _
      | inr req =>
        dsimp only [Sum.elim_inr, cost]
        split_ifs with hv
        · exact (hq hv).trans (Nat.le_mul_of_pos_left L Nat.zero_lt_one)
        · exact Nat.zero_le _
  exact ProbOracleComp.isCostBounded_simulate hhandler hcost

/-! ### The real game -/

/-- The message that an admissible pair selects has whole blocks. -/
private theorem length_select_mod_of_blockPairValid {n : ℕ} {m₀ m₁ : List Bool}
    (hvalid : blockPairValid n m₀ m₁ = true) (bit : Bool) :
    (if bit then m₁ else m₀).length % n = 0 := by
  obtain ⟨hlenEq, hmod⟩ := (by
    simpa only [blockPairValid, Bool.and_eq_true, beq_iff_eq] using hvalid)
  cases bit <;> simp [← hlenEq, hmod]

/-- Under a key `k`, if the body queries answered by the keyed oracle compute `body n k iv msg`
from every `n`-bit initial value `iv` on whole-block messages, the handler answers each request
with the law of the CPA oracle of `ivModeEncrypt body`. -/
private theorem eval_run_ivModePrfHandler
    {bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)}
    {body : ℕ → List Bool → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool} {n : ℕ} {k : List Bool}
    (hbody : ∀ iv : List Bool, iv.length = n → ∀ msg : List Bool, msg.length % n = 0 →
      (bodyQueries n iv msg).run (fun request => pure (prfOracle family n k request.2)) =
        pure (body n k iv msg))
    (bit : Bool) (request : Unit × List Bool) :
    ProbComp.eval ((ivModePrfHandler bodyQueries n bit request).run
        fun request => pure (prfOracle family n k request.2)) =
      ProbComp.eval
        (symmetricCPAReplyOn blockPairValid (ivModeEncrypt body) n k bit request) := by
  unfold ivModePrfHandler symmetricCPAReplyOn
  dsimp only
  by_cases hvalid : blockPairValid n (undelimit request.2) (dropDelimited request.2) = true
  · have hmod := length_select_mod_of_blockPairValid hvalid bit
    simp only [hvalid, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_map, ivModeEncrypt, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun iv hiv => ?_
    rw [hbody iv (BitString.length_of_mem_support_uniformList hiv) _ hmod, ProbComp.eval_pure,
      PMF.pure_map]
  · simp [hvalid]

/-- **Real game.** If, under every key of length `n`, the body queries answered by the keyed
oracle compute `body n k iv msg` from every `n`-bit initial value `iv` on every whole-block
message `msg`, then against the keyed oracle `ivModeToPrfDistinguisher bodyQueries adversary bit`
has the output law of `adversary` in the CPA game of `ivModeEncrypt body` with challenge bit
`bit`. -/
theorem eval_prfRealGame_ivModeToPrfDistinguisher
    {bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)}
    {body : ℕ → List Bool → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hbody : ∀ k : List Bool, k.length = n → ∀ iv : List Bool, iv.length = n →
      ∀ msg : List Bool, msg.length % n = 0 →
        (bodyQueries n iv msg).run (fun request => pure (prfOracle family n k request.2)) =
          pure (body n k iv msg))
    (adversary : OracleDistinguisher) (bit : Bool) :
    ProbComp.eval (prfRealGame id family (ivModeToPrfDistinguisher bodyQueries adversary bit) n) =
      ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ivModeEncrypt body) adversary bit n) := by
  simp only [prfRealGame, id_eq, symmetricCPAGameOn, ivModeToPrfDistinguisher,
    ProbOracleComp.run_simulate, ProbComp.eval_bind, BitString.eval_sampleList]
  exact PMF.bind_congr_on_support _ _ _ fun k hk =>
    (ProbOracleComp.QueriesSatisfy.of_forall (p := fun _ => True) (fun _ => trivial)
      (adversary n [])).eval_run_congr fun request _ =>
        eval_run_ivModePrfHandler (hbody k (BitString.length_of_mem_support_uniformList hk))
          bit request

/-! ### The ideal game -/

/-- Against a fixed function `f`, suppose the typed program `program q` answers each block-mode
query as the block-mode oracle of `bodyBlocks` does, and the body queries from the bits of `iv`
on a whole-block message compute the bits of the blocks that `bodyBlocks` computes. Then the
handler answers a request whose left message has at most `ℓ` blocks as `program` answers its block
query. -/
private theorem eval_run_ivModePrfHandler_randomFunction
    {bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)} {n ℓ : ℕ}
    {bit : Bool}
    {program : BlockModeQuery n →
      ProbOracleComp (fun _ : BitString n => BitString n) (BitString n × List (BitString n))}
    {f : BitString n → BitString n}
    {bodyBlocks : BitString n → List (BitString n) → List (BitString n)}
    (hprogram : ∀ q, (program q).run (fun x => pure (f x)) = blockModeOracle bodyBlocks ℓ bit q)
    (hword : ∀ iv m, m.length % n = 0 → (bodyQueries n (List.ofFn iv) m).run
        (fun request => pure (randomFunctionOracle n f request.2)) =
          pure ((bodyBlocks iv (BitString.toBlocks n m)).flatMap List.ofFn))
    (request : Unit × List Bool) (hℓ : (undelimit request.2).length / n ≤ ℓ) :
    ProbComp.eval ((ivModePrfHandler bodyQueries n bit request).run
        fun r => pure (randomFunctionOracle n f r.2)) =
      ProbComp.eval ((blockModeWordQuery n request).run
        fun q => (program q).run fun x => pure (f x)) := by
  unfold ivModePrfHandler blockModeWordQuery
  dsimp only
  by_cases hvalid : blockPairValid n (undelimit request.2) (dropDelimited request.2) = true
  · have hmod := length_select_mod_of_blockPairValid hvalid bit
    have hsel := blockModeSelect_toBlocks bit hvalid hℓ
    simp only [hvalid, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_map, ProbOracleComp.run_query, hprogram, blockModeOracle, hsel,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform,
      BitString.eval_sampleList, BitString.uniformList, PMF.bind_map, PMF.map_bind,
      Function.comp_def, PMF.pure_map, hword _ _ hmod]
  · simp [hvalid]

/-- **Table-level comparison.** Against the random-function oracle of any function `f`,
`ivModeToPrfDistinguisher bodyQueries adversary bit` has the law of `program` simulated on
`blockModeWordAdversary adversary n` against `f`, for an adversary whose requests have left
messages of at most `ℓ` blocks. -/
theorem eval_run_ivModeToPrfDistinguisher
    {bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)} {n ℓ : ℕ}
    {bit : Bool}
    {program : BlockModeQuery n →
      ProbOracleComp (fun _ : BitString n => BitString n) (BitString n × List (BitString n))}
    {f : BitString n → BitString n}
    {bodyBlocks : BitString n → List (BitString n) → List (BitString n)}
    (hprogram : ∀ q, (program q).run (fun x => pure (f x)) = blockModeOracle bodyBlocks ℓ bit q)
    (hword : ∀ iv m, m.length % n = 0 → (bodyQueries n (List.ofFn iv) m).run
        (fun request => pure (randomFunctionOracle n f request.2)) =
          pure ((bodyBlocks iv (BitString.toBlocks n m)).flatMap List.ofFn))
    (adversary : OracleDistinguisher)
    (hℓ : (adversary n []).QueriesSatisfy fun request => (undelimit request.2).length / n ≤ ℓ) :
    ProbComp.eval (((ivModeToPrfDistinguisher bodyQueries adversary bit) n []).run
        fun r => pure (randomFunctionOracle n f r.2)) =
      ProbComp.eval ((ProbOracleComp.simulate program (blockModeWordAdversary adversary n)).run
        fun x => pure (f x)) := by
  simp only [ivModeToPrfDistinguisher, blockModeWordAdversary, ProbOracleComp.run_simulate]
  exact hℓ.eval_run_congr fun request hrequest =>
    eval_run_ivModePrfHandler_randomFunction hprogram hword request hrequest

/-- **Ideal game.** Suppose that against every function `f`, the typed program `program q`
answers each block-mode query as the block-mode oracle of `bodyBlocks f` with cap `ℓ` and
challenge bit `bit` does, and the body queries from the bits of `iv`, answered by the
random-function oracle of `f`, compute on every whole-block message `m` the bits of
`bodyBlocks f iv` applied to the blocks of `m`. Then against a uniform random function, the
reduction is `program` simulated on the block-mode adversary, for an adversary whose requests
have left messages of at most `ℓ` blocks. The hypothesis `hℓ` constrains every request,
admissible or not. -/
theorem eval_prfIdealGame_ivModeToPrfDistinguisher
    {bodyQueries : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)} {n ℓ : ℕ}
    {bit : Bool}
    {program : BlockModeQuery n →
      ProbOracleComp (fun _ : BitString n => BitString n) (BitString n × List (BitString n))}
    {bodyBlocks : (BitString n → BitString n) → BitString n → List (BitString n) →
      List (BitString n)}
    (hprogram : ∀ f q, (program q).run (fun x => pure (f x)) =
      blockModeOracle (bodyBlocks f) ℓ bit q)
    (hword : ∀ f iv m, m.length % n = 0 → (bodyQueries n (List.ofFn iv) m).run
        (fun request => pure (randomFunctionOracle n f request.2)) =
          pure ((bodyBlocks f iv (BitString.toBlocks n m)).flatMap List.ofFn))
    (adversary : OracleDistinguisher)
    (hℓ : (adversary n []).QueriesSatisfy fun request => (undelimit request.2).length / n ≤ ℓ) :
    ProbComp.eval (prfIdealGame id id (ivModeToPrfDistinguisher bodyQueries adversary bit) n) =
      ProbComp.eval (PRF.idealExperiment
        (ProbOracleComp.simulate program (blockModeWordAdversary adversary n))) := by
  simp only [prfIdealGame, id_eq, PRF.idealExperiment, ProbComp.eval_bind]
  exact congrArg _ (funext fun f =>
    eval_run_ivModeToPrfDistinguisher (hprogram f) (hword f) adversary hℓ)

/-! ### Stream encryption -/

/-- The body of stream encryption from keystream queries: obtain the keystream of
`msg.length / n` blocks and XOR it with the message. -/
private noncomputable def ivStreamBodyQueries
    (keystreamQueries : ℕ → List Bool → ℕ → FunctionOracleComp Unit (List Bool)) (n : ℕ)
    (iv msg : List Bool) : FunctionOracleComp Unit (List Bool) :=
  (fun ks => List.zipWith xor ks msg) <$> keystreamQueries n iv (msg.length / n)

/-- The PRF distinguisher built from a left-or-right CPA adversary against stream encryption with
keystream queries `keystreamQueries` ([BonehShoup2023], proof of Theorem 5.3): the random-IV
reduction `ivModeToPrfDistinguisher` whose body obtains the keystream of `msg.length / n` blocks
and XORs it with the message. -/
noncomputable def ivStreamToPrfDistinguisher
    (keystreamQueries : ℕ → List Bool → ℕ → FunctionOracleComp Unit (List Bool))
    (adversary : OracleDistinguisher) (bit : Bool) : OracleDistinguisher :=
  ivModeToPrfDistinguisher (ivStreamBodyQueries keystreamQueries) adversary bit

/-- Strict-oracle-PPT certificate for the keystream-XOR body program of
`ivStreamToPrfDistinguisher`. -/
theorem isOraclePPTOn_ivStreamBodyQueries
    {keystreamQueries : ℕ → List Bool → ℕ → FunctionOracleComp Unit (List Bool)}
    (hks : IsOraclePPTOn (encProd encUnary (encProd encBits encUnary)) encBits
      (fun ((n, iv, blocks) : ℕ × List Bool × ℕ) => keystreamQueries n iv blocks)) :
    IsOraclePPTOn (encKeyedInput encBits) encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) =>
        (fun ks => List.zipWith xor ks msg) <$> keystreamQueries n iv (msg.length / n)) := by
  realize_ppt

/-- **Efficiency of the reduction.** If the keystream queries are strict oracle PPT on
`(1ⁿ, iv, 1^blocks)`, then for every uniform strict oracle-PPT adversary,
`ivStreamToPrfDistinguisher keystreamQueries adversary bit` is uniform strict oracle PPT. -/
theorem isOraclePPT_ivStreamToPrfDistinguisher
    {keystreamQueries : ℕ → List Bool → ℕ → FunctionOracleComp Unit (List Bool)}
    (hks : IsOraclePPTOn (encProd encUnary (encProd encBits encUnary)) encBits
      (fun ((n, iv, blocks) : ℕ × List Bool × ℕ) => keystreamQueries n iv blocks))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool (ivStreamToPrfDistinguisher keystreamQueries adversary bit) :=
  isOraclePPT_ivModeToPrfDistinguisher (isOraclePPTOn_ivStreamBodyQueries hks) hadversary bit

/-- **Query budget of `ivStreamToPrfDistinguisher`.** If `keystreamQueries n iv blocks` makes at
most `K blocks` oracle queries, then an adversary making at most `Q` requests each costing at most
`L` keystream queries induces at most `Q * L` PRF queries. -/
theorem isQueryBounded_ivStreamToPrfDistinguisher
    {keystreamQueries : ℕ → List Bool → ℕ → FunctionOracleComp Unit (List Bool)}
    {K : ℕ → ℕ} {n : ℕ}
    (hks : ∀ iv blocks, (keystreamQueries n iv blocks).IsQueryBounded (K blocks))
    {adversary : OracleDistinguisher} (bit : Bool) (aux : List Bool) {Q L : ℕ}
    (hQ : (adversary n []).IsQueryBounded Q)
    (hL : (adversary n []).QueriesSatisfy fun request =>
      blockPairValid n (undelimit request.2) (dropDelimited request.2) = true →
        K ((undelimit request.2).length / n) ≤ L) :
    ((ivStreamToPrfDistinguisher keystreamQueries adversary bit) n aux).IsQueryBounded (Q * L) :=
  isQueryBounded_ivModeToPrfDistinguisher
    (fun iv msg => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hks iv (msg.length / n)))
    bit aux hQ hL

/-- **Real game.** If, under every key of length `n`, the keystream queries answered by the keyed
oracle compute `keystream n k iv blocks` from every `n`-bit initial value `iv`, then against the
keyed oracle `ivStreamToPrfDistinguisher keystreamQueries adversary bit` has the output law of
`adversary` in the CPA game of `ivStreamEncrypt keystream` with challenge bit `bit`. -/
theorem eval_prfRealGame_ivStreamToPrfDistinguisher
    {keystreamQueries : ℕ → List Bool → ℕ → FunctionOracleComp Unit (List Bool)}
    {keystream : ℕ → List Bool → List Bool → ℕ → List Bool}
    {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hks : ∀ k : List Bool, k.length = n → ∀ iv : List Bool, iv.length = n → ∀ blocks,
      (keystreamQueries n iv blocks).run (fun request => pure (prfOracle family n k request.2)) =
        pure (keystream n k iv blocks))
    (adversary : OracleDistinguisher) (bit : Bool) :
    ProbComp.eval (prfRealGame id family (ivStreamToPrfDistinguisher keystreamQueries adversary bit)
        n) =
      ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ivStreamEncrypt keystream) adversary bit n) :=
  eval_prfRealGame_ivModeToPrfDistinguisher (fun k hk iv hiv _ _ => by
    rw [ivStreamBodyQueries, ProbOracleComp.run_map, hks k hk iv hiv, map_pure]) adversary bit

/-- **Table-level stream comparison.** Against the random-function oracle of any function `f`,
`ivStreamToPrfDistinguisher keystreamQueries adversary bit` has the law of
`blockModeReduction typedQueries ℓ bit (blockModeWordAdversary adversary n)` run against `f`, for
an adversary whose left messages have at most `ℓ` blocks. -/
theorem eval_run_ivStreamToPrfDistinguisher
    {keystreamQueries : ℕ → List Bool → ℕ → FunctionOracleComp Unit (List Bool)} {n : ℕ}
    {typedQueries : BitString n → ℕ →
      ProbOracleComp (fun _ : BitString n => BitString n) (List (BitString n))}
    {f : BitString n → BitString n}
    {keystreamBlocks : BitString n → ℕ → List (BitString n)}
    (hlen : ∀ iv blocks, (keystreamBlocks iv blocks).length = blocks)
    (htyped : ∀ iv blocks,
      (typedQueries iv blocks).run (fun x => pure (f x)) = pure (keystreamBlocks iv blocks))
    (hword : ∀ iv blocks, (keystreamQueries n (List.ofFn iv) blocks).run
        (fun request => pure (randomFunctionOracle n f request.2)) =
          pure ((keystreamBlocks iv blocks).flatMap List.ofFn))
    (adversary : OracleDistinguisher) (bit : Bool) {ℓ : ℕ}
    (hℓ : (adversary n []).QueriesSatisfy fun request => (undelimit request.2).length / n ≤ ℓ) :
    ProbComp.eval
        (((ivStreamToPrfDistinguisher keystreamQueries adversary bit) n []).run
          fun request => pure (randomFunctionOracle n f request.2)) =
      ProbComp.eval
        ((blockModeReduction typedQueries ℓ bit (blockModeWordAdversary adversary n)).run
          fun x => pure (f x)) :=
  eval_run_ivModeToPrfDistinguisher
    (bodyBlocks := fun iv ms => List.zipWith (· + ·) (keystreamBlocks iv ms.length) ms)
    (fun q => by
      simp only [blockModeQueryProgram, blockModeOracle, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, htyped, pure_bind, ProbOracleComp.run_pure])
    (fun iv m hm => by
      rw [ivStreamBodyQueries, ProbOracleComp.run_map, hword, map_pure,
        BitString.flatMap_ofFn_zipWith_add _ _ (by rw [hlen]),
        BitString.flatMap_ofFn_toBlocks (Nat.dvd_of_mod_eq_zero hm), BitString.length_toBlocks])
    adversary hℓ

/-- **Ideal game.** Suppose that against every function `f`, the typed keystream program
`typedQueries iv blocks` computes the `blocks` blocks `keystreamBlocks f iv blocks`, and the
keystream queries from the bits of `iv`, answered by the random-function oracle of `f`, compute
the bits of those blocks. Then against a uniform random function, the reduction for an adversary
whose left messages have at most `ℓ` blocks is the typed reduction
`blockModeReduction typedQueries ℓ bit` for the block-mode adversary. -/
theorem eval_prfIdealGame_ivStreamToPrfDistinguisher
    {keystreamQueries : ℕ → List Bool → ℕ → FunctionOracleComp Unit (List Bool)} {n : ℕ}
    {typedQueries : BitString n → ℕ →
      ProbOracleComp (fun _ : BitString n => BitString n) (List (BitString n))}
    {keystreamBlocks : (BitString n → BitString n) → BitString n → ℕ → List (BitString n)}
    (hlen : ∀ f iv blocks, (keystreamBlocks f iv blocks).length = blocks)
    (htyped : ∀ f iv blocks,
      (typedQueries iv blocks).run (fun x => pure (f x)) = pure (keystreamBlocks f iv blocks))
    (hword : ∀ f iv blocks, (keystreamQueries n (List.ofFn iv) blocks).run
        (fun request => pure (randomFunctionOracle n f request.2)) =
          pure ((keystreamBlocks f iv blocks).flatMap List.ofFn))
    (adversary : OracleDistinguisher) (bit : Bool) {ℓ : ℕ}
    (hℓ : (adversary n []).QueriesSatisfy fun request => (undelimit request.2).length / n ≤ ℓ) :
    ProbComp.eval
        (prfIdealGame id id (ivStreamToPrfDistinguisher keystreamQueries adversary bit) n) =
      ProbComp.eval (PRF.idealExperiment
        (blockModeReduction typedQueries ℓ bit (blockModeWordAdversary adversary n))) := by
  simp only [prfIdealGame, id_eq, PRF.idealExperiment, ProbComp.eval_bind]
  exact congrArg _ (funext fun f =>
    eval_run_ivStreamToPrfDistinguisher (hlen f) (htyped f) (hword f) adversary bit hℓ)

end Cslib.Crypto
