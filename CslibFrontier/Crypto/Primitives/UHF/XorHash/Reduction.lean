/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListCollision
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Primitives.UHF.Computational
public import CslibFrontier.Crypto.Primitives.UHF.XorHash.PRF
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Crypto.Primitives.UHF.XorHash.Word
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.HashFamily.Collisions
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizeOraclePPT
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Computational security of XOR-hash

The collision adversary sees the unary security parameter, also used as deterministic
public setup so the key and digest types can depend on it.
The wrapper checks the two messages' block counts and block widths before hashing them
through the same function oracle. The ideal random function restricts to a uniform table on
tagged blocks, giving the statistical collision bound. The resulting uniform strict PPT
reduction proves the single-pair guarantee in Boneh–Shoup v0.6, §7.2.3, Theorem 7.6
(printed pp. 261–262), including equation (7.12).
For Exercise 7.28, the direct multi-query wrapper retains at most `Q` messages, uses at most
`Q * ℓ` queries, and incurs an ideal-table loss of at most `Q.choose 2 / |Y|` (and hence at most
`Q² / (2 |Y|)`).

## Main results

* `Cslib.Crypto.UHF.isOraclePPT_xorHashWordCollisionReduction`: certify the explicit wrapper.
* `Cslib.Crypto.UHF.interpret_xorHashWordCollisionReduction_eq_xorHashCollisionReduction`: law
  agreement with `xorHashCollisionReduction` against any oracle table.
* `Cslib.Crypto.UHF.succProbability_xorHashWordFamily_le`: the concrete PRF-plus-collision bound.
* `Cslib.Crypto.UHF.isComputationalUHF_xorHashWordFamily`: the asymptotic security guarantee.
* `Cslib.Crypto.UHF.isOraclePPT_xorHashWordMultiQueryReduction`: the bounded-list wrapper is
  uniform strict oracle PPT.
* `Cslib.Crypto.UHF.interpret_xorHashWordMultiQueryReduction_eq_xorHashMultiQueryReduction`: law
  agreement with `xorHashMultiQueryReduction` against any oracle table.
* `Cslib.Crypto.UHF.isQueryBounded_xorHashWordMultiQueryReduction`: its `Q * ℓ` query budget.
* `Cslib.Crypto.UHF.eval_prfIdealGame_xorHashWordMultiQueryReduction_le`: the unordered-pair
  ideal-table bound `Q.choose 2 / |Y|` on `prfIdealGame`.
* `Cslib.Crypto.UHF.succProbability_multiQueryGame_xorHashWordFamily_choose_le`: the direct
  multi-query advantage bound with the unordered-pair ideal term `Q.choose 2 / |Y|`.
* `Cslib.Crypto.UHF.succProbability_multiQueryGame_xorHashWordFamily_le`: the relaxed
  `Q² / (2 |Y|)` multi-query advantage bound (Boneh–Shoup Exercise 7.28).
* `Cslib.Crypto.UHF.randomFunctionOracle_xorHashTaggedWord`: the table reply on a tagged block.
* `Cslib.Crypto.UHF.ofFn_xorHashWordFromTable_eq_listXor`: the table digest as a word XOR.
-/

public section

namespace Cslib.Crypto.UHF

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Valid XOR-hash messages contain at most `ℓ` blocks, all of exactly `blockWidth` bits. -/
@[expose] def xorHashWordValid (ℓ blockWidth : ℕ) (m : List (List Bool)) : Bool :=
  decide (m.length ≤ ℓ) && m.all fun block => decide (block.length = blockWidth)

/-- Decode the first `ℓ` blocks into a bounded XOR-hash message. Each block is
zero-padded or truncated to `blockWidth`. -/
@[expose] def decodeXorHashWord (ℓ blockWidth : ℕ) (m : List (List Bool)) :
    {xs : List (BitString blockWidth) // xs.length ≤ ℓ} :=
  ⟨(m.take ℓ).map (BitString.ofList blockWidth), by
    simpa only [List.length_map] using List.length_take_le ℓ m⟩

private theorem decodeXorHashWord_map_ofFn {ℓ blockWidth : ℕ}
    {m : List (List Bool)} (hm : ∀ b ∈ m.take ℓ, b.length = blockWidth) :
    (decodeXorHashWord ℓ blockWidth m).val.map List.ofFn = m.take ℓ := by
  simp only [decodeXorHashWord, List.map_map]
  calc
    _ = (m.take ℓ).map id := List.map_congr_left fun b hb => BitString.ofFn_ofList (hm b hb)
    _ = m.take ℓ := List.map_id _

/-- Hash the bounded prefix, interpreting each block at `blockWidth` and encoding the
position as in the function-oracle evaluator. On valid messages no truncation or padding occurs. -/
@[expose] def xorHashWordFromTable {width : ℕ} (ℓ blockWidth : ℕ)
    (table : List Bool → BitString width) (m : List (List Bool)) : BitString width :=
  xorHash (ℓ := ℓ) (Y := BitString width)
    (fun (block, i) => table (xorHashTaggedWord ℓ (List.ofFn block) i.val))
    (decodeXorHashWord ℓ blockWidth m)

/-- On complete blocks, the table digest is the word XOR of the position-tagged replies.
The list XOR reads every reply at the declared width. -/
theorem ofFn_xorHashWordFromTable_eq_listXor {ℓ blockWidth width : ℕ}
    {blocks : List (List Bool)}
    (hblocks : ∀ block ∈ blocks.take ℓ, block.length = blockWidth)
    (reply : List Bool → List Bool) :
    List.ofFn (xorHashWordFromTable ℓ blockWidth
      (fun q => BitString.ofList width (reply q)) blocks) =
      BitString.listXor width ((blocks.take ℓ).zipIdx.map
        fun (block, i) => reply (xorHashTaggedWord ℓ block i)) := by
  let packed := decodeXorHashWord ℓ blockWidth blocks
  have hdecode : packed.val.map List.ofFn = blocks.take ℓ :=
    decodeXorHashWord_map_ofFn hblocks
  let replies := (packed.val.map List.ofFn).zipIdx.map
    fun (block, i) => reply (xorHashTaggedWord ℓ block i)
  rw [← hdecode]
  change List.ofFn (xorHash (fun (block, i) =>
    BitString.ofList width (reply (xorHashTaggedWord ℓ (List.ofFn block) i.val))) packed) =
      BitString.listXor width replies
  rw [← List.ofFn_getElem (xs := replies), BitString.listXor_eq_ofFn_sum]
  apply congrArg List.ofFn
  unfold xorHash
  have hlen : packed.val.length = replies.length := by simp [replies]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
  change BitString.ofList width
    (reply (xorHashTaggedWord ℓ (List.ofFn packed.val[i.val]) i.val)) = _
  simp only [replies, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, finCongr_apply,
    Fin.val_cast]

/-- Instantiate XOR-hash with a word PRF whose input width is the block cap plus the block
width. The security parameter fixes the private key width and all other dimensions. -/
@[expose] def xorHashWordFamily (ℓ blockWidth width : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n : ℕ) (key : BitString n) :
    List (List Bool) → BitString (width n) :=
  xorHashWordFromTable (ℓ n) (blockWidth n)
    (fun req => BitString.ofList (width n) (family (List.ofFn key) req))

/-- Test a collision by evaluating the two valid messages through the same oracle.
The auxiliary input of the PRF game is unused. -/
@[expose] def xorHashWordCollisionReduction (ℓ blockWidth width : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (CollisionGuess (List (List Bool)))) : OracleDistinguisher :=
  fun n _ => do
    let guess ← ProbOracleComp.sample (A (n, n))
    if xorHashWordValid (ℓ n) (blockWidth n) guess.first &&
        xorHashWordValid (ℓ n) (blockWidth n) guess.second then
      let first ← xorHashWordQueries (ℓ n) (width n) guess.first
      let second ← xorHashWordQueries (ℓ n) (width n) guess.second
      return decide (guess.first ≠ guess.second ∧ first = second)
    else
      return false

/-- Evaluate the valid messages in the first `Q n` entries of the adversary's list,
using one shared function oracle. Accept exactly when distinct retained messages have the
same digest. Repeated messages alone cannot give a collision. -/
@[expose] def xorHashWordMultiQueryReduction (ℓ blockWidth width Q : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) : OracleDistinguisher :=
  fun n _ => do
    let guesses ← ProbOracleComp.sample (A (n, n))
    let ms := (guesses.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))
    let ds ← ms.mapM (xorHashWordQueries (ℓ n) (width n))
    return hasDistinctCollision (ds.zip ms)

/-- Each retained valid message costs at most `ℓ n` oracle calls, even for arbitrary replies. -/
theorem isQueryBounded_xorHashWordMultiQueryReduction (ℓ blockWidth width Q : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) (n : ℕ) (aux : List Bool) :
    (xorHashWordMultiQueryReduction ℓ blockWidth width Q A n aux).IsQueryBounded (Q n * ℓ n) :=
  ProbOracleComp.isCostBounded_sample_bind fun _ =>
    (OracleComp.IsCostBounded.mapM fun m _ =>
      isQueryBounded_xorHashWordQueries (ℓ n) (width n) m).bind_pure.mono
      (Nat.mul_le_mul_right (ℓ n) ((List.length_filter_le _ _).trans (List.length_take_le _ _)))

/-- The multi-query wrapper is strict oracle PPT whenever its adversary is strict PPT and
its dimensions and list cap are polynomial-time computable in unary. -/
theorem isOraclePPT_xorHashWordMultiQueryReduction {ℓ blockWidth width Q : ℕ → ℕ}
    {A : ℕ × ℕ → ProbComp (List (List (List Bool)))}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hb : ComputableInPolyTime blockWidth encUnary encUnary)
    (hw : ComputableInPolyTime width encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hA : IsPPTOn (encProd encUnary encUnary) (encList (encList encBits)) A) :
    IsOraclePPT encBool (xorHashWordMultiQueryReduction ℓ blockWidth width Q A) := by
  have _ := polyTime_hasDistinctCollision encBits (encList encBits)
  have _ := isOraclePPTOn_xorHashWordQueries
  realize_oracle_ppt [xorHashWordMultiQueryReduction, xorHashWordValid]

/-- A strict PPT collision adversary gives a uniform strict PPT function-oracle
distinguisher. The cap and both widths are computed from the unary parameter. -/
theorem isOraclePPT_xorHashWordCollisionReduction {ℓ blockWidth width : ℕ → ℕ}
    {A : ℕ × ℕ → ProbComp (CollisionGuess (List (List Bool)))}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hb : ComputableInPolyTime blockWidth encUnary encUnary)
    (hw : ComputableInPolyTime width encUnary encUnary)
    (hA : IsPPTOn (encProd encUnary encUnary) (encCollisionGuess (encList encBits)) A) :
    IsOraclePPT encBool (xorHashWordCollisionReduction ℓ blockWidth width A) := by
  have _ := isOraclePPTOn_xorHashWordQueries
  realize_ppt [xorHashWordCollisionReduction, xorHashWordValid]

private theorem xorHashWordValid_spec {ℓ blockWidth : ℕ}
    {m : List (List Bool)} (hm : xorHashWordValid ℓ blockWidth m = true) :
    m.length ≤ ℓ ∧ ∀ b ∈ m, b.length = blockWidth := by
  simpa only [xorHashWordValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using hm

private theorem xorHashWordValid_widths_take {ℓ blockWidth : ℕ}
    {m : List (List Bool)} (hm : xorHashWordValid ℓ blockWidth m = true) :
    ∀ b ∈ m.take ℓ, b.length = blockWidth :=
  fun b hb => (xorHashWordValid_spec hm).2 b (List.mem_of_mem_take hb)

private theorem decode_encode_xorHashWord {ℓ blockWidth : ℕ}
    {m : List (List Bool)} (hm : xorHashWordValid ℓ blockWidth m = true) :
    (decodeXorHashWord ℓ blockWidth m).val.map List.ofFn = m := by
  rw [decodeXorHashWord_map_ofFn (xorHashWordValid_widths_take hm),
    List.take_of_length_le (xorHashWordValid_spec hm).1]

private theorem eq_of_decodeXorHashWord_eq {ℓ blockWidth : ℕ} {m m' : List (List Bool)}
    (hm : xorHashWordValid ℓ blockWidth m = true) (hm' : xorHashWordValid ℓ blockWidth m' = true)
    (heq : decodeXorHashWord ℓ blockWidth m = decodeXorHashWord ℓ blockWidth m') : m = m' :=
  calc
    m = (decodeXorHashWord ℓ blockWidth m).val.map List.ofFn :=
      (decode_encode_xorHashWord hm).symm
    _ = (decodeXorHashWord ℓ blockWidth m').val.map List.ofFn :=
      congrArg (fun x => x.val.map List.ofFn) heq
    _ = m' := decode_encode_xorHashWord hm'

/-- The word XOR digest agrees with the table digest when every block in the first
`ℓ` entries has the declared width and the oracle agrees on the tagged blocks. -/
theorem run_xorHashWordQueries_of_blockWidth {ℓ blockWidth width : ℕ}
    {m : List (List Bool)} (hm : ∀ b ∈ m.take ℓ, b.length = blockWidth)
    (table : List Bool → BitString width) (oracle : List Bool → List Bool)
    (h : ∀ (b : BitString blockWidth) (i : Fin ℓ),
      oracle (xorHashTaggedWord ℓ (List.ofFn b) i.val) =
        List.ofFn (table (xorHashTaggedWord ℓ (List.ofFn b) i.val))) :
    (xorHashWordQueries ℓ width m).run (fun q => pure (oracle q.2)) =
      pure (List.ofFn (xorHashWordFromTable ℓ blockWidth table m)) := by
  have hrun := run_xorHashWordQueries (decodeXorHashWord ℓ blockWidth m) List.ofFn
    (fun (block, i) => table (xorHashTaggedWord ℓ (List.ofFn block) i.val)) oracle h
  rw [decodeXorHashWord_map_ofFn hm] at hrun
  simpa only [xorHashWordQueries, List.take_take, Nat.min_self, xorHashWordFromTable] using hrun

/-- With fixed-width matching replies on valid requests, the word reduction checks the
same event as the bounded-block collision game. -/
theorem run_xorHashWordCollisionReduction (ℓ blockWidth width : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (CollisionGuess (List (List Bool)))) (n : ℕ) (aux : List Bool)
    (table : List Bool → BitString (width n)) (oracle : List Bool → List Bool)
    (h : ∀ (b : BitString (blockWidth n)) (i : Fin (ℓ n)),
      oracle (xorHashTaggedWord (ℓ n) (List.ofFn b) i.val) =
        List.ofFn (table (xorHashTaggedWord (ℓ n) (List.ofFn b) i.val))) :
    (xorHashWordCollisionReduction ℓ blockWidth width A n aux).run (fun q => pure (oracle q.2)) =
      (do
        let guess ← A (n, n)
        return decide (guess.first ≠ guess.second ∧
          xorHashWordValid (ℓ n) (blockWidth n) guess.first = true ∧
          xorHashWordValid (ℓ n) (blockWidth n) guess.second = true ∧
          xorHashWordFromTable (ℓ n) (blockWidth n) table guess.first =
            xorHashWordFromTable (ℓ n) (blockWidth n) table guess.second)) := by
  simp only [xorHashWordCollisionReduction, ProbOracleComp.run_bind, ProbOracleComp.run_sample]
  refine bind_congr fun guess => ?_
  by_cases hfirst : xorHashWordValid (ℓ n) (blockWidth n) guess.first = true
  · by_cases hsecond : xorHashWordValid (ℓ n) (blockWidth n) guess.second = true
    · simp [hfirst, hsecond, List.ofFn_injective.eq_iff,
        run_xorHashWordQueries_of_blockWidth (xorHashWordValid_widths_take hfirst) table oracle h,
        run_xorHashWordQueries_of_blockWidth (xorHashWordValid_widths_take hsecond) table oracle h]
    · simp [hfirst, hsecond]
  · simp [hfirst]

private theorem run_xorHashWordMultiQueryReduction (ℓ blockWidth width Q : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) (n : ℕ)
    (table : List Bool → BitString (width n)) (oracle : List Bool → List Bool)
    (h : ∀ (b : BitString (blockWidth n)) (i : Fin (ℓ n)),
      oracle (xorHashTaggedWord (ℓ n) (List.ofFn b) i.val) =
        List.ofFn (table (xorHashTaggedWord (ℓ n) (List.ofFn b) i.val))) :
    (xorHashWordMultiQueryReduction ℓ blockWidth width Q A n []).run
      (fun q => pure (oracle q.2)) = (do
        let gs ← A (n, n)
        let ms := (gs.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))
        return decide (∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧
          xorHashWordFromTable (ℓ n) (blockWidth n) table m =
            xorHashWordFromTable (ℓ n) (blockWidth n) table m')) := by
  let digest := xorHashWordFromTable (ℓ n) (blockWidth n) table
  have hmap (ms : List (List (List Bool)))
      (hm : ∀ m ∈ ms, xorHashWordValid (ℓ n) (blockWidth n) m = true) :
      (ms.mapM (xorHashWordQueries (ℓ n) (width n))).run (fun q => pure (oracle q.2)) =
        pure (ms.map (List.ofFn ∘ digest)) := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.mapM_cons, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
        run_xorHashWordQueries_of_blockWidth
          (xorHashWordValid_widths_take (hm m List.mem_cons_self)) table oracle h, pure_bind,
        ih (fun m hm' => hm m (List.mem_cons_of_mem _ hm')), List.map_cons,
        Function.comp_def, digest]
  simp only [xorHashWordMultiQueryReduction, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_pure]
  refine bind_congr fun gs => ?_
  let ms := (gs.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))
  rw [hmap ms (fun m hm => (List.mem_filter.mp hm).2), pure_bind, List.zip_map_left,
    List.zip_eq_zipWith, List.zipWith_self]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [hasDistinctCollision, List.map_map, List.any_map, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Function.comp_def, Prod.map_apply, id_eq,
    List.ofFn_injective.eq_iff, and_comm, ms, digest]

private theorem taggedRequest_length {ℓ blockWidth : ℕ} (p : BitString blockWidth × Fin ℓ) :
    (xorHashTaggedWord ℓ (List.ofFn p.1) p.2.val).length = ℓ + blockWidth := by
  rw [length_xorHashTaggedWord p.2.isLt.le, List.length_ofFn]

/-- A position-tagged block has the table's input width, so the function oracle returns
the encoded table entry for that block. -/
theorem randomFunctionOracle_xorHashTaggedWord {ℓ blockWidth width : ℕ}
    (table : BitString (ℓ + blockWidth) → BitString width)
    (block : BitString blockWidth) (i : Fin ℓ) :
    let req := xorHashTaggedWord ℓ (List.ofFn block) i.val
    randomFunctionOracle (ℓ + blockWidth) table req =
      List.ofFn (table (BitString.ofList (ℓ + blockWidth) req)) := by
  simp only [randomFunctionOracle, taggedRequest_length (block, i), ite_true]

private theorem prfOracle_xorHashTaggedWord {ℓ blockWidth width : ℕ}
    (family : List Bool → List Bool → List Bool) (key : List Bool)
    (hlength : ∀ req, req.length = ℓ + blockWidth → (family key req).length = width)
    (block : BitString blockWidth) (i : Fin ℓ) :
    let req := xorHashTaggedWord ℓ (List.ofFn block) i.val
    prfOracle family (ℓ + blockWidth) key req =
      List.ofFn (BitString.ofList width (family key req)) := by
  simp only [prfOracle, taggedRequest_length (block, i), ite_true,
    BitString.ofFn_ofList (hlength _ (taggedRequest_length (block, i)))]

/-- With the security parameter as public setup, running the reduction in the real PRF game gives
exactly the computational collision game's law. The length hypothesis is the PRF's
declared output-width condition. -/
theorem eval_prfRealGame_xorHashWordCollisionReduction {ℓ blockWidth width : ℕ → ℕ}
    (family : List Bool → List Bool → List Bool)
    (hlength : ∀ key query, query.length = ℓ key.length + blockWidth key.length →
      (family key query).length = width key.length)
    (A : ℕ × ℕ → ProbComp (CollisionGuess (List (List Bool)))) (n : ℕ) :
    ProbComp.eval (prfRealGame (fun k => ℓ k + blockWidth k) family
      (xorHashWordCollisionReduction ℓ blockWidth width A) n) =
      collisionGame (fun k => pure k) (fun _ k => xorHashWordValid (ℓ k) (blockWidth k))
        (fun _ => xorHashWordFamily ℓ blockWidth width family) A n := by
  let table (key : BitString n) (req : List Bool) :=
    BitString.ofList (width n) (family (List.ofFn key) req)
  have hreal (key : BitString n) := run_xorHashWordCollisionReduction ℓ blockWidth width
    A n [] (table key) (prfOracle family (ℓ n + blockWidth n) (List.ofFn key))
    (prfOracle_xorHashTaggedWord family (List.ofFn key)
      (by simpa only [List.length_ofFn] using hlength (List.ofFn key)))
  simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList,
    PMF.bind_map, Function.comp_def, hreal, collisionGame, ProbComp.eval_pure,
    Game.withSetup_pure, ProbComp.eval_uniform, table, xorHashWordFamily]
  rw [PMF.bind_comm]
  rfl

/-- For adversaries whose supported lists fit the cap, the real PRF game has the same
law as the full multi-query collision game. Malformed messages are ignored in both games. -/
theorem eval_prfRealGame_xorHashWordMultiQueryReduction {ℓ blockWidth width Q : ℕ → ℕ}
    (family : List Bool → List Bool → List Bool)
    (hlength : ∀ key query, query.length = ℓ key.length + blockWidth key.length →
      (family key query).length = width key.length)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) (n : ℕ)
    (hQ : ∀ ms ∈ (ProbComp.eval (A (n, n))).support, ms.length ≤ Q n) :
    ProbComp.eval (prfRealGame (fun k => ℓ k + blockWidth k) family
      (xorHashWordMultiQueryReduction ℓ blockWidth width Q A) n) =
      multiQueryGame (fun k => pure k) (fun _ k => xorHashWordValid (ℓ k) (blockWidth k))
        (fun _ => xorHashWordFamily ℓ blockWidth width family) A n := by
  let table (key : BitString n) (req : List Bool) :=
    BitString.ofList (width n) (family (List.ofFn key) req)
  have hreal (key : BitString n) := run_xorHashWordMultiQueryReduction ℓ blockWidth width Q
    A n (table key) (prfOracle family (ℓ n + blockWidth n) (List.ofFn key))
    (prfOracle_xorHashTaggedWord family (List.ofFn key)
      (by simpa only [List.length_ofFn] using hlength (List.ofFn key)))
  simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList,
    PMF.bind_map, Function.comp_def, hreal, multiQueryGame, ProbComp.eval_pure,
    Game.withSetup_pure, ProbComp.eval_uniform, table, xorHashWordFamily]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ms hms => ?_
  rw [List.take_of_length_le (hQ ms hms)]
  refine congrArg ((PMF.uniformOfFintype (BitString n)).bind ·)
    (funext fun key => congrArg PMF.pure (decide_eq_decide.mpr ?_))
  simp only [List.mem_filter]; grind

/-- For every oracle table `T` on tagged-request words, running `xorHashWordCollisionReduction`
against `randomFunctionOracle (ℓ n + blockWidth n) T` has the exact law of the finite collision
reduction `xorHashCollisionReduction` on the decoded guess (falling back to a repeating empty
guess when either word message fails `xorHashWordValid`), run against the restriction of `T` to
tagged blocks. This covers both `prfIdealGame` (uniform `T`) and `prfRealGame` (encoded keyed
family via `randomFunctionOracle_keyed`). -/
theorem interpret_xorHashWordCollisionReduction_eq_xorHashCollisionReduction
    (ℓ blockWidth width : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (CollisionGuess (List (List Bool)))) (n : ℕ)
    (T : BitString (ℓ n + blockWidth n) → BitString (width n)) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun q : Unit × List Bool =>
            PMF.pure (randomFunctionOracle (ℓ n + blockWidth n) T q.2)))
        (xorHashWordCollisionReduction ℓ blockWidth width A n []) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          fun p : BitString (blockWidth n) × Fin (ℓ n) =>
            PMF.pure (T (BitString.ofList (ℓ n + blockWidth n)
              (xorHashTaggedWord (ℓ n) (List.ofFn p.1) p.2.val))))
        (xorHashCollisionReduction (A (n, n) >>= fun guess =>
          if xorHashWordValid (ℓ n) (blockWidth n) guess.first &&
              xorHashWordValid (ℓ n) (blockWidth n) guess.second then
            pure ⟨decodeXorHashWord (ℓ n) (blockWidth n) guess.first,
              decodeXorHashWord (ℓ n) (blockWidth n) guess.second⟩
          else
            pure ⟨⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩)) := by
  let dec := decodeXorHashWord (ℓ n) (blockWidth n)
  rw [ProbOracleComp.interpret_pure_eq_eval_run, ProbOracleComp.interpret_pure_eq_eval_run]
  have hrun := run_xorHashWordCollisionReduction ℓ blockWidth width A n []
    (fun q => T (BitString.ofList (ℓ n + blockWidth n) q))
    (randomFunctionOracle (ℓ n + blockWidth n) T)
    (randomFunctionOracle_xorHashTaggedWord T)
  rw [hrun]
  simp only [xorHashCollisionReduction, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, run_xorHashQueries, ProbOracleComp.run_pure, pure_bind,
    ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg ((ProbComp.eval (A (n, n))).bind ·) (funext fun guess => ?_)
  by_cases h1 : xorHashWordValid (ℓ n) (blockWidth n) guess.first = true <;>
    by_cases h2 : xorHashWordValid (ℓ n) (blockWidth n) guess.second = true
  · simp only [h1, h2, Bool.and_self, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
    simp only [true_and, xorHashWordFromTable]
    exact and_congr_left' (Iff.symm ⟨fun h heq => h (congrArg dec heq),
      fun h heq => h (eq_of_decodeXorHashWord_eq h1 h2 heq)⟩)
  all_goals simp [h1, h2]

/-- For every oracle table `T` on tagged-request words, running `xorHashWordMultiQueryReduction`
against `randomFunctionOracle (ℓ n + blockWidth n) T` has the exact law of the finite multi-query
reduction `xorHashMultiQueryReduction (Q n)` applied to the valid messages among the first
`Q n` entries of `A (n, n)`, run against the restriction of `T` to tagged blocks. This covers
both `prfIdealGame` (uniform `T`) and `prfRealGame` (encoded keyed family via
`randomFunctionOracle_keyed`). -/
theorem interpret_xorHashWordMultiQueryReduction_eq_xorHashMultiQueryReduction
    (ℓ blockWidth width Q : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) (n : ℕ)
    (T : BitString (ℓ n + blockWidth n) → BitString (width n)) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun q : Unit × List Bool =>
            PMF.pure (randomFunctionOracle (ℓ n + blockWidth n) T q.2)))
        (xorHashWordMultiQueryReduction ℓ blockWidth width Q A n []) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          fun p : BitString (blockWidth n) × Fin (ℓ n) =>
            PMF.pure (T (BitString.ofList (ℓ n + blockWidth n)
              (xorHashTaggedWord (ℓ n) (List.ofFn p.1) p.2.val))))
        (xorHashMultiQueryReduction (Q n)
          ((fun gs => ((gs.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))).map
              (decodeXorHashWord (ℓ n) (blockWidth n))) <$> A (n, n))) := by
  let dec := decodeXorHashWord (ℓ n) (blockWidth n)
  rw [ProbOracleComp.interpret_pure_eq_eval_run, ProbOracleComp.interpret_pure_eq_eval_run]
  have hrun := run_xorHashWordMultiQueryReduction ℓ blockWidth width Q A n
    (fun q => T (BitString.ofList (ℓ n + blockWidth n) q))
    (randomFunctionOracle (ℓ n + blockWidth n) T)
    (randomFunctionOracle_xorHashTaggedWord T)
  rw [hrun]
  simp only [xorHashMultiQueryReduction, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_mapM, ProbOracleComp.run_map,
    run_xorHashQueries, ProbOracleComp.run_pure, map_pure, List.mapM_pure, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  refine congrArg ((ProbComp.eval (A (n, n))).bind ·) (funext fun gs => ?_)
  rw [show List.take (Q n)
      (((gs.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))).map dec) = _ from
    List.take_of_length_le (by
      simpa only [List.length_map] using
        (List.length_filter_le _ _).trans (List.length_take_le (Q n) gs))]
  refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
  simp only [List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨m, hm, m', hm', hne, heq⟩
    refine ⟨dec m, _, ⟨dec m, ⟨m, hm, rfl⟩, rfl, rfl⟩,
      dec m', _, ⟨dec m', ⟨m', hm', rfl⟩, rfl, rfl⟩,
      fun hdec => hne (eq_of_decodeXorHashWord_eq
        (List.mem_filter.mp hm).2 (List.mem_filter.mp hm').2 hdec), ?_⟩
    simpa only [xorHashWordFromTable, dec] using heq
  · rintro ⟨_, _, ⟨_, ⟨m, hm, rfl⟩, rfl, rfl⟩, _, _, ⟨_, ⟨m', hm', rfl⟩, rfl, rfl⟩, hne, heq⟩
    refine ⟨m, hm, m', hm', fun h => hne (congrArg dec h), ?_⟩
    simpa only [xorHashWordFromTable, dec] using heq

private def taggedRequestEmbedding (ℓ blockWidth : ℕ) :
    BitString blockWidth × Fin ℓ ↪ BitString (ℓ + blockWidth) where
  toFun p := BitString.ofList (ℓ + blockWidth) (xorHashTaggedWord ℓ (List.ofFn p.1) p.2.val)
  inj' := by
    intro p q hpq
    have hword := BitString.ofList_injOn _ (taggedRequest_length p) (taggedRequest_length q) hpq
    have hpair : (List.ofFn p.1, p.2) = (List.ofFn q.1, q.2) :=
      xorHashTaggedWord_injective ℓ hword
    exact Prod.ext (List.ofFn_injective (congrArg Prod.fst hpair))
      (congrArg (fun v : List Bool × Fin ℓ => v.2) hpair)

private theorem isUniversalHash_taggedRequest (ℓ blockWidth width : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (BitString (ℓ + blockWidth) → BitString width))
      (fun f m => xorHash (fun p => f (taggedRequestEmbedding ℓ blockWidth p)) m)
      (Fintype.card (BitString width) : ℝ≥0∞)⁻¹ := by
  exact IsUniversalHash.precompose_seed _ _ <| by
    simpa only [Probability.PMF.uniformOfFintype_pi_map_comp_embedding] using
      isDeltaUniversalHash_xorHash.isUniversalHash

/-- A uniform table on fixed-width tagged requests gives the XOR digest its pairwise
collision bound on valid block lists. -/
theorem isUniversalHash_xorHashWordFromTable (ℓ blockWidth width : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (BitString (ℓ + blockWidth) → BitString width))
      (fun table (m : {m : List (List Bool) // xorHashWordValid ℓ blockWidth m = true}) =>
        xorHashWordFromTable ℓ blockWidth (fun q => table (BitString.ofList (ℓ + blockWidth) q))
          m.val)
      (Fintype.card (BitString width) : ℝ≥0∞)⁻¹ := by
  intro m m' hne
  exact isUniversalHash_taggedRequest ℓ blockWidth width
    (decodeXorHashWord ℓ blockWidth m.val) (decodeXorHashWord ℓ blockWidth m'.val)
    (fun h => hne (Subtype.ext (eq_of_decodeXorHashWord_eq m.property m'.property h)))

private theorem eval_prfIdealGame_xorHashWordCollisionReduction_le
    (ℓ blockWidth width : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (CollisionGuess (List (List Bool)))) (n : ℕ) :
    ProbComp.eval (prfIdealGame (fun k => ℓ k + blockWidth k) width
      (xorHashWordCollisionReduction ℓ blockWidth width A) n) true ≤
      (Fintype.card (BitString (width n)) : ℝ≥0∞)⁻¹ := by
  have hU := isUniversalHash_taggedRequest (ℓ n) (blockWidth n) (width n)
  have hrun (f : BitString (ℓ n + blockWidth n) → BitString (width n)) :=
    run_xorHashWordCollisionReduction ℓ blockWidth width A n []
      (fun q => f (BitString.ofList (ℓ n + blockWidth n) q))
      (randomFunctionOracle (ℓ n + blockWidth n) f)
      (randomFunctionOracle_xorHashTaggedWord f)
  simp only [prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform, hrun, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun guess _ => ?_
  rw [Probability.PMF.bind_pure_decide_apply_true]
  let decode := decodeXorHashWord (ℓ n) (blockWidth n)
  by_cases hd : decode guess.first = decode guess.second
  · refine (MeasureTheory.measure_mono (t := ∅) ?_).trans (by simp)
    exact fun _ ⟨hne, h₁, h₂, _⟩ => hne (eq_of_decodeXorHashWord_eq h₁ h₂ hd)
  · refine (MeasureTheory.measure_mono ?_).trans (hU (decode guess.first) (decode guess.second) hd)
    exact fun _ ⟨_hne, _h₁, _h₂, heq⟩ => heq

theorem eval_prfIdealGame_xorHashWordMultiQueryReduction_le
    (ℓ blockWidth width Q : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) (n : ℕ) :
    ProbComp.eval (prfIdealGame (fun k => ℓ k + blockWidth k) width
      (xorHashWordMultiQueryReduction ℓ blockWidth width Q A) n) true ≤
      ((Q n).choose 2 : ℕ) * (Fintype.card (BitString (width n)) : ℝ≥0∞)⁻¹ := by
  classical
  have hU := isUniversalHash_taggedRequest (ℓ n) (blockWidth n) (width n)
  let seed := PMF.uniformOfFintype (BitString (ℓ n + blockWidth n) → BitString (width n))
  have hrun (f : BitString (ℓ n + blockWidth n) → BitString (width n)) :=
    run_xorHashWordMultiQueryReduction ℓ blockWidth width Q A n
      (fun q => f (BitString.ofList (ℓ n + blockWidth n) q))
      (randomFunctionOracle (ℓ n + blockWidth n) f)
      (randomFunctionOracle_xorHashTaggedWord f)
  simp only [prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform, hrun, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun gs _ => ?_
  rw [Probability.PMF.bind_pure_decide_apply_true]
  let ms := (gs.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))
  let decode := decodeXorHashWord (ℓ n) (blockWidth n)
  let ds := ms.map decode
  refine (seed.toOuterMeasure.mono ?_).trans
    ((hU.toOuterMeasure_not_injOn_le ds.toFinset).trans ?_)
  · intro f ⟨m, hm, m', hm', hne, heq⟩ hinj
    exact hne (eq_of_decodeXorHashWord_eq (List.mem_filter.mp hm).2 (List.mem_filter.mp hm').2
      (hinj (List.mem_toFinset.mpr (List.mem_map_of_mem hm))
        (List.mem_toFinset.mpr (List.mem_map_of_mem hm')) heq))
  · gcongr
    exact ds.toFinset_card_le.trans ((List.length_map _).le.trans
      ((List.length_filter_le _ _).trans (List.length_take_le _ _)))

/-- The concrete bound (7.12) of Boneh–Shoup v0.6, §7.2.3, p. 261, for the explicit
word distinguisher. The ideal-table contribution is the reciprocal of the digest cardinality. -/
theorem succProbability_xorHashWordFamily_le {ℓ blockWidth width : ℕ → ℕ}
    (family : List Bool → List Bool → List Bool)
    (hlength : ∀ key query, query.length = ℓ key.length + blockWidth key.length →
      (family key query).length = width key.length)
    (A : ℕ × ℕ → ProbComp (CollisionGuess (List (List Bool)))) (n : ℕ) :
    Game.succProbability
        (collisionGame (fun k => pure k) (fun _ k => xorHashWordValid (ℓ k) (blockWidth k))
          (fun _ => xorHashWordFamily ℓ blockWidth width family) A n) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame (fun k => ℓ k + blockWidth k) family
          (xorHashWordCollisionReduction ℓ blockWidth width A) n))
        (ProbComp.eval (prfIdealGame (fun k => ℓ k + blockWidth k) width
          (xorHashWordCollisionReduction ℓ blockWidth width A) n)) +
      ((2 : ℝ≥0) ^ width n)⁻¹ := by
  have hideal : Game.succProbability
      (ProbComp.eval (prfIdealGame (fun k => ℓ k + blockWidth k) width
        (xorHashWordCollisionReduction ℓ blockWidth width A) n)) ≤ ((2 : ℝ≥0) ^ width n)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      eval_prfIdealGame_xorHashWordCollisionReduction_le ℓ blockWidth width A n
  rw [← eval_prfRealGame_xorHashWordCollisionReduction family hlength A n]
  game_trans using [le_rfl, hideal]

/-- Sharp unordered-pair bound for Boneh–Shoup v0.6, Exercise 7.28, printed p. 285. A
`Q`-message adversary's collision success is at most the advantage of the direct word PRF wrapper
plus `Q.choose 2 / |Y|`. The wrapper uses at most `Q * ℓ` calls and is strict oracle PPT for a
strict PPT adversary and unary polynomial-time schedules. -/
theorem succProbability_multiQueryGame_xorHashWordFamily_choose_le
    {ℓ blockWidth width Q : ℕ → ℕ}
    (family : List Bool → List Bool → List Bool)
    (hlength : ∀ key query, query.length = ℓ key.length + blockWidth key.length →
      (family key query).length = width key.length)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) (n : ℕ)
    (hQ : ∀ ms ∈ (ProbComp.eval (A (n, n))).support, ms.length ≤ Q n) :
    Game.succProbability
        (multiQueryGame (fun k => pure k) (fun _ k => xorHashWordValid (ℓ k) (blockWidth k))
          (fun _ => xorHashWordFamily ℓ blockWidth width family) A n) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame (fun k => ℓ k + blockWidth k) family
          (xorHashWordMultiQueryReduction ℓ blockWidth width Q A) n))
        (ProbComp.eval (prfIdealGame (fun k => ℓ k + blockWidth k) width
          (xorHashWordMultiQueryReduction ℓ blockWidth width Q A) n)) +
      ((Q n).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ width n)⁻¹ := by
  let I : Game := ProbComp.eval (prfIdealGame (fun k => ℓ k + blockWidth k) width
    (xorHashWordMultiQueryReduction ℓ blockWidth width Q A) n)
  have hideal : I.succProbability ≤ ((Q n).choose 2 : ℕ) * ((2 : ℝ≥0) ^ width n)⁻¹ := by
    ennreal_to_nnreal [I, Game.succProbability, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      eval_prfIdealGame_xorHashWordMultiQueryReduction_le ℓ blockWidth width Q A n
  rw [← eval_prfRealGame_xorHashWordMultiQueryReduction family hlength A n hQ]
  game_trans using [le_rfl, hideal]

/-- Boneh–Shoup v0.6, Exercise 7.28, printed p. 285. A `Q`-message adversary's collision success
is at most the advantage of the direct word PRF wrapper plus `Q² / (2 |Y|)` (relaxed from
`succProbability_multiQueryGame_xorHashWordFamily_choose_le` via `Q.choose 2 ≤ Q² / 2`). The
wrapper uses at most `Q * ℓ` calls and is strict oracle PPT for a strict PPT adversary and unary
polynomial-time schedules. -/
theorem succProbability_multiQueryGame_xorHashWordFamily_le
    {ℓ blockWidth width Q : ℕ → ℕ}
    (family : List Bool → List Bool → List Bool)
    (hlength : ∀ key query, query.length = ℓ key.length + blockWidth key.length →
      (family key query).length = width key.length)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) (n : ℕ)
    (hQ : ∀ ms ∈ (ProbComp.eval (A (n, n))).support, ms.length ≤ Q n) :
    Game.succProbability
        (multiQueryGame (fun k => pure k) (fun _ k => xorHashWordValid (ℓ k) (blockWidth k))
          (fun _ => xorHashWordFamily ℓ blockWidth width family) A n) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame (fun k => ℓ k + blockWidth k) family
          (xorHashWordMultiQueryReduction ℓ blockWidth width Q A) n))
        (ProbComp.eval (prfIdealGame (fun k => ℓ k + blockWidth k) width
          (xorHashWordMultiQueryReduction ℓ blockWidth width Q A) n)) +
      ((Q n : ℝ≥0) ^ 2 / 2) * ((2 : ℝ≥0) ^ width n)⁻¹ := by
  have hchoose : ((Q n).choose 2 : ℝ≥0) ≤ (Q n : ℝ≥0) ^ 2 / 2 := by
    simpa using Nat.choose_le_pow_div (α := ℝ≥0) 2 (Q n)
  exact (succProbability_multiQueryGame_xorHashWordFamily_choose_le family hlength A n hQ).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hchoose zero_le) _)

/-- Boneh–Shoup v0.6, Theorem 7.6, §7.2.3, printed pp. 261–262, for word PRFs with
`n`-bit keys, fixed-width bit blocks, and a fixed-width unary position prefix. If
the PRF is secure and the digest space has negligible reciprocal cardinality, XOR-hash
is computationally universal against uniform strict PPT collision adversaries. All
dimensions are polynomial-time computable in unary. -/
theorem isComputationalUHF_xorHashWordFamily {ℓ blockWidth width : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hPRF : PseudorandomFunctionOver (fun n => ℓ n + blockWidth n) width family)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hb : ComputableInPolyTime blockWidth encUnary encUnary)
    (hout : Negligible (fun n => ((2 : ℝ≥0) ^ width n)⁻¹)) :
    IsComputationalUHF encUnary (encList encBits) (fun n => pure n)
      (fun _ n => xorHashWordValid (ℓ n) (blockWidth n))
      (fun _ => xorHashWordFamily ℓ blockWidth width family) := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A hA => ?_
  have hinput : ComputableInPolyTime (fun n => ℓ n + blockWidth n) encUnary encUnary := by fun_prop
  exact negligible_of_le
    ((hPRF.secure _ (isOraclePPT_xorHashWordCollisionReduction hℓ hb
      (hPRF.outLen_polyTime hinput) hA)).add hout)
    (succProbability_xorHashWordFamily_le family hPRF.length_eq A)

end Cslib.Crypto.UHF
