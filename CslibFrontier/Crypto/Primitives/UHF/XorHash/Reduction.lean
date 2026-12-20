/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Primitives.UHF.Computational
public import CslibFrontier.Crypto.Primitives.UHF.XorHash.PRF
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Crypto.Primitives.UHF.XorHash.Word
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListCollision
import CslibFrontier.Computability.Probabilistic.Fold
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.HashFamily.Collisions
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases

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

/-- Test a collision by wrapping the canonical finite reduction `xorHashCollisionReduction` on the
decoded guess (defaulting to an empty non-colliding guess when either word is invalid) and
simulating its tagged-block queries on the word oracle. -/
@[expose] def xorHashWordCollisionReduction (ℓ blockWidth width : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (CollisionGuess (List (List Bool)))) : OracleDistinguisher :=
  fun n _ =>
    ProbOracleComp.simulate
      (fun p : BitString (blockWidth n) × Fin (ℓ n) =>
        BitString.ofList (width n) <$>
          ProbOracleComp.query ((), xorHashTaggedWord (ℓ n) (List.ofFn p.1) p.2.val))
      (xorHashCollisionReduction (A (n, n) >>= fun guess =>
        if xorHashWordValid (ℓ n) (blockWidth n) guess.first &&
            xorHashWordValid (ℓ n) (blockWidth n) guess.second then
          pure ⟨decodeXorHashWord (ℓ n) (blockWidth n) guess.first,
            decodeXorHashWord (ℓ n) (blockWidth n) guess.second⟩
        else
          pure ⟨⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩))

/-- Evaluate the valid messages in the first `Q n` entries of the adversary's list by wrapping the
canonical finite reduction `xorHashMultiQueryReduction (Q n)` and simulating its tagged-block
queries on the word oracle. -/
@[expose] def xorHashWordMultiQueryReduction (ℓ blockWidth width Q : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) : OracleDistinguisher :=
  fun n _ =>
    ProbOracleComp.simulate
      (fun p : BitString (blockWidth n) × Fin (ℓ n) =>
        BitString.ofList (width n) <$>
          ProbOracleComp.query ((), xorHashTaggedWord (ℓ n) (List.ofFn p.1) p.2.val))
      (xorHashMultiQueryReduction (Q n)
        ((fun gs => ((gs.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))).map
            (decodeXorHashWord (ℓ n) (blockWidth n))) <$> A (n, n)))

/-- Each retained valid message costs at most `ℓ n` oracle calls, even for arbitrary replies. -/
theorem isQueryBounded_xorHashWordMultiQueryReduction (ℓ blockWidth width Q : ℕ → ℕ)
    (A : ℕ × ℕ → ProbComp (List (List (List Bool)))) (n : ℕ) (aux : List Bool) :
    (xorHashWordMultiQueryReduction ℓ blockWidth width Q A n aux).IsQueryBounded (Q n * ℓ n) :=
  ProbOracleComp.isCostBounded_simulate
    (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (isQueryBounded_xorHashMultiQueryReduction (Q n) _)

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

private def xorHashWordQueriesPad (ℓ width : ℕ) (blocks : List (List Bool)) :
    FunctionOracleComp Unit (List Bool) :=
  let requests := (blocks.take ℓ).zipIdx.map fun (block, i) => xorHashTaggedWord ℓ block i
  requests.foldlM (fun acc request =>
    (fun reply => List.zipWith Bool.xor acc (BitString.listRow acc.length 0 reply)) <$>
      (List.take acc.length <$> ProbOracleComp.query ((), request))) (List.replicate width false)

private theorem isOraclePPTOn_xorHashWordQueriesPad :
    IsOraclePPTOn (encProd (encProd encUnary encUnary) (encList encBits)) encBits
      (fun p : (ℕ × ℕ) × List (List Bool) => xorHashWordQueriesPad p.1.1 p.1.2 p.2) := by
  have hstep : IsOraclePPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        (fun reply => List.zipWith Bool.xor p.1 (BitString.listRow p.1.length 0 reply)) <$>
          (List.take p.1.length <$> ProbOracleComp.query ((), p.2))) := by
    realize_ppt
  refine IsOraclePPTOn.foldlM_of_bounded_growth [] (by realize_ppt) (by realize_ppt) hstep
    (growth := 0) fun acc _ _ hnext => ?_
  supp_cases hnext with ⟨reply, -, rfl⟩
  simpa only [encBits_apply, List.length_zipWith, Nat.add_zero] using
    Nat.min_le_left acc.length (BitString.listRow acc.length 0 reply).length

private theorem runWith_mapM_sum_eq_foldlM_pad {α State : Type} {width : ℕ}
    (req : α → List Bool) (oracle : Unit × List Bool → StateT State PMF (List Bool)) :
    ∀ (xs : List α) (acc : BitString width) (state : State),
      ProbOracleComp.runWith oracle
          ((fun ys => List.ofFn (acc + ys.sum)) <$>
            xs.mapM fun x => BitString.ofList width <$>
              (ProbOracleComp.query ((), req x) : FunctionOracleComp Unit (List Bool))) state =
        ProbOracleComp.runWith oracle
          ((xs.map req).foldlM (fun a r =>
            (fun reply => List.zipWith Bool.xor a (BitString.listRow a.length 0 reply)) <$>
              (List.take a.length <$> ProbOracleComp.query ((), r))) (List.ofFn acc)) state
  | [], acc, state => by simp [ProbOracleComp.runWith_pure]
  | x :: xs, acc, state => by
    simp only [List.mapM_cons, List.map_cons, List.foldlM_cons, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.bind_map, PMF.pure_map, Prod.map_apply, id_eq, Function.comp_def]
    refine congrArg ((oracle ((), req x) state).bind ·) (funext fun ⟨y, s⟩ => ?_)
    dsimp only [Prod.map_apply, id_eq]
    have hstep : List.zipWith Bool.xor (List.ofFn acc)
        (BitString.listRow (List.ofFn acc).length 0 (y.take (List.ofFn acc).length)) =
        List.ofFn (acc + BitString.ofList width y) := by
      rw [List.length_ofFn, BitString.listRow_zero, BitString.ofList_take, ← BitString.ofFn_add]
    rw [hstep]
    simpa only [ProbOracleComp.runWith_map, PMF.map, PMF.pure_bind, Prod.map, id_eq,
      Function.comp_def, List.sum_cons, add_assoc] using
      runWith_mapM_sum_eq_foldlM_pad req oracle xs (acc + BitString.ofList width y) s

private theorem runWith_xorHashQueries_eq_pad {ℓ blockWidth width : ℕ}
    {m : List (List Bool)} (hm : xorHashWordValid ℓ blockWidth m = true) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith oracle
        (List.ofFn <$> ProbOracleComp.simulate
          (fun p : BitString blockWidth × Fin ℓ =>
            BitString.ofList width <$>
              ProbOracleComp.query ((), xorHashTaggedWord ℓ (List.ofFn p.1) p.2.val))
          (xorHashQueries (decodeXorHashWord ℓ blockWidth m))) state =
      ProbOracleComp.runWith oracle (xorHashWordQueriesPad ℓ width m) state := by
  have hrequests :
      (m.take ℓ).zipIdx.map (fun (block, i) => xorHashTaggedWord ℓ block i) =
        (List.ofFn (xorHashQueryAt (decodeXorHashWord ℓ blockWidth m))).map
          (fun (block, i) => xorHashTaggedWord ℓ (List.ofFn block) i.val) := by
    rw [← decodeXorHashWord_map_ofFn (xorHashWordValid_widths_take hm)]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, xorHashQueryAt,
      Function.Embedding.coeFn_mk, Fin.val_castLE, Nat.zero_add, Fin.getElem_fin]
  have hzero : List.ofFn (0 : BitString width) = List.replicate width false :=
    List.ofFn_const width false
  unfold xorHashWordQueriesPad
  dsimp only
  rw [hrequests, ← hzero,
    ← runWith_mapM_sum_eq_foldlM_pad
      (fun (block, i) => xorHashTaggedWord ℓ (List.ofFn block) i.val) oracle
      (List.ofFn (xorHashQueryAt (decodeXorHashWord ℓ blockWidth m))) 0 state]
  simp only [xorHashQueries, ProbOracleComp.simulate_map, ProbOracleComp.simulate_mapM,
    ProbOracleComp.simulate_query, Functor.map_map, zero_add]

private theorem runWith_mapM_xorHashQueries_eq_pad {ℓ blockWidth width : ℕ} {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) :
    ∀ (ms : List (List (List Bool))) (_ : ∀ m ∈ ms, xorHashWordValid ℓ blockWidth m = true)
      (state : State),
      (ProbOracleComp.runWith oracle
          ((ms.map (decodeXorHashWord ℓ blockWidth)).mapM fun m =>
            (m, ·) <$> ProbOracleComp.simulate
              (fun p : BitString blockWidth × Fin ℓ =>
                BitString.ofList width <$>
                  ProbOracleComp.query ((), xorHashTaggedWord ℓ (List.ofFn p.1) p.2.val))
              (xorHashQueries m)) state).map
        (fun p => (p.1.map fun e => (List.ofFn e.2, e.1.val.map List.ofFn), p.2)) =
      (ProbOracleComp.runWith oracle (ms.mapM (xorHashWordQueriesPad ℓ width)) state).map
        (fun p => (p.1.zip ms, p.2))
  | [], _, state => by simp [ProbOracleComp.runWith_pure]
  | m :: ms, hms, state => by
    have hm := hms m List.mem_cons_self
    have hrest := fun m' hm' => hms m' (List.mem_cons_of_mem m hm')
    simp only [List.map_cons, List.mapM_cons, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
      PMF.pure_map, Function.comp_def]
    rw [← runWith_xorHashQueries_eq_pad hm oracle state, ProbOracleComp.runWith_map, PMF.bind_map]
    refine congrArg ((ProbOracleComp.runWith oracle _ state).bind ·) (funext fun p => ?_)
    have ih := congrArg (PMF.map fun q => ((List.ofFn p.1, m) :: q.1, q.2))
      (runWith_mapM_xorHashQueries_eq_pad (width := width) oracle ms hrest p.2)
    simpa only [PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind, Prod.map_fst, Prod.map_snd,
      id_eq, Function.comp_def, List.map_cons, List.zip_cons_cons,
      decode_encode_xorHashWord hm] using ih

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
  have hpad : IsOraclePPT encBool fun n _ => do
      let guesses ← ProbOracleComp.sample (A (n, n))
      let ms := (guesses.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))
      let ds ← ms.mapM (xorHashWordQueriesPad (ℓ n) (width n))
      return hasDistinctCollision (ds.zip ms) := by
    have _ := polyTime_hasDistinctCollision encBits (encList encBits)
    have _ := isOraclePPTOn_xorHashWordQueriesPad
    realize_oracle_ppt [xorHashWordValid]
  refine hpad.congr fun n _ _ oracle state => ?_
  simp only [xorHashWordMultiQueryReduction, xorHashMultiQueryReduction,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_mapM,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_sample_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg ((ProbComp.eval (A (n, n))).bind ·) (funext fun gs => ?_)
  set ms := (gs.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))
  have hms : ∀ m ∈ ms, xorHashWordValid (ℓ n) (blockWidth n) m = true :=
    fun m hm => (List.mem_filter.mp hm).2
  have htake : (ms.map (decodeXorHashWord (ℓ n) (blockWidth n))).take (Q n) =
      ms.map (decodeXorHashWord (ℓ n) (blockWidth n)) :=
    List.take_of_length_le (by
      simpa only [List.length_map] using
        (List.length_filter_le _ _).trans (List.length_take_le (Q n) gs))
  have hmap := congrArg (PMF.map fun p => (hasDistinctCollision p.1, p.2))
    (runWith_mapM_xorHashQueries_eq_pad (width := width n) oracle ms hms state)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  rw [htake]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at hmap
  rw [← hmap]
  refine congrArg ((ProbOracleComp.runWith oracle _ state).bind ·) (funext fun ⟨tagged, st'⟩ => ?_)
  congr 1
  refine Prod.ext ?_ rfl
  rw [Bool.eq_iff_iff]
  simp only [hasDistinctCollision, List.any_eq_true, List.mem_map, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  have hmapInj : Function.Injective (List.map (List.ofFn : BitString (blockWidth n) → List Bool)) :=
    List.map_injective_iff.mpr List.ofFn_injective
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, heqD, hneM⟩
    exact ⟨a, ha, b, hb, fun h => hneM (congrArg (fun x => x.val.map List.ofFn) h),
      List.ofFn_injective heqD⟩
  · rintro ⟨a, ha, b, hb, hne, heq⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, congrArg List.ofFn heq,
      fun h => hne (Subtype.ext (hmapInj h))⟩

/-- A strict PPT collision adversary gives a uniform strict PPT function-oracle
distinguisher. The cap and both widths are computed from the unary parameter. -/
theorem isOraclePPT_xorHashWordCollisionReduction {ℓ blockWidth width : ℕ → ℕ}
    {A : ℕ × ℕ → ProbComp (CollisionGuess (List (List Bool)))}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hb : ComputableInPolyTime blockWidth encUnary encUnary)
    (hw : ComputableInPolyTime width encUnary encUnary)
    (hA : IsPPTOn (encProd encUnary encUnary) (encCollisionGuess (encList encBits)) A) :
    IsOraclePPT encBool (xorHashWordCollisionReduction ℓ blockWidth width A) := by
  have hpad : IsOraclePPT encBool fun n _ => do
      let guess ← ProbOracleComp.sample (A (n, n))
      if xorHashWordValid (ℓ n) (blockWidth n) guess.first &&
          xorHashWordValid (ℓ n) (blockWidth n) guess.second then
        let first ← xorHashWordQueriesPad (ℓ n) (width n) guess.first
        let second ← xorHashWordQueriesPad (ℓ n) (width n) guess.second
        return decide (guess.first ≠ guess.second ∧ first = second)
      else
        return false := by
    have _ := isOraclePPTOn_xorHashWordQueriesPad
    realize_ppt [xorHashWordValid]
  refine hpad.congr fun n _ _ oracle state => ?_
  simp only [xorHashWordCollisionReduction, xorHashCollisionReduction,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
    ProbOracleComp.runWith_sample_bind, ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg ((ProbComp.eval (A (n, n))).bind ·) (funext fun guess => ?_)
  by_cases h1 : xorHashWordValid (ℓ n) (blockWidth n) guess.first = true <;>
    by_cases h2 : xorHashWordValid (ℓ n) (blockWidth n) guess.second = true
  · simp only [h1, h2, Bool.and_self, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
    rw [← runWith_xorHashQueries_eq_pad h1 oracle state, ProbOracleComp.runWith_map, PMF.bind_map]
    refine congrArg ((ProbOracleComp.runWith oracle _ state).bind ·) (funext fun p₁ => ?_)
    dsimp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
    rw [← runWith_xorHashQueries_eq_pad h2 oracle p₁.2, ProbOracleComp.runWith_map, PMF.bind_map]
    refine congrArg ((ProbOracleComp.runWith oracle _ p₁.2).bind ·) (funext fun p₂ => ?_)
    dsimp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
    congr 1
    refine Prod.ext (decide_eq_decide.mpr ?_) rfl
    simp only [List.ofFn_injective.eq_iff]
    exact and_congr_left' ⟨fun h heq => h (eq_of_decodeXorHashWord_eq h1 h2 heq),
      fun h heq => h (congrArg (decodeXorHashWord (ℓ n) (blockWidth n)) heq)⟩
  all_goals
    simp [h1, h2, xorHashQueries, xorHashQueryAt, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure]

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

private lemma xorHashTaggedOracle_eq_table {ℓ blockWidth width : ℕ}
    (table : List Bool → BitString width) (oracle : List Bool → List Bool)
    (h : ∀ (b : BitString blockWidth) (i : Fin ℓ),
      oracle (xorHashTaggedWord ℓ (List.ofFn b) i.val) =
        List.ofFn (table (xorHashTaggedWord ℓ (List.ofFn b) i.val))) :
    (fun p : BitString blockWidth × Fin ℓ =>
        (pure (BitString.ofList width
          (oracle (xorHashTaggedWord ℓ (List.ofFn p.1) p.2.val))) :
          ProbComp (BitString width))) =
      fun p => pure (table (xorHashTaggedWord ℓ (List.ofFn p.1) p.2.val)) := by
  funext ⟨b, i⟩
  rw [h b i, BitString.ofList_ofFn]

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
  simp only [xorHashWordCollisionReduction, xorHashCollisionReduction, ProbOracleComp.run_simulate,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
    ProbOracleComp.run_query, map_pure, bind_assoc, xorHashTaggedOracle_eq_table table oracle h]
  refine bind_congr fun guess => ?_
  by_cases hfirst : xorHashWordValid (ℓ n) (blockWidth n) guess.first = true
  · by_cases hsecond : xorHashWordValid (ℓ n) (blockWidth n) guess.second = true
    · simp only [hfirst, hsecond, Bool.and_self, ↓reduceIte, pure_bind, run_xorHashQueries,
        ProbOracleComp.run_pure, xorHashWordFromTable]
      congr 1
      rw [decide_eq_decide]
      simp only [true_and]
      exact and_congr_left' ⟨fun hne heq => hne (congrArg (decodeXorHashWord _ _) heq),
        fun hne heq => hne (eq_of_decodeXorHashWord_eq hfirst hsecond heq)⟩
    · simp [hfirst, hsecond, run_xorHashQueries]
  · simp [hfirst, run_xorHashQueries]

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
  simp only [xorHashWordMultiQueryReduction, xorHashMultiQueryReduction,
    ProbOracleComp.run_simulate, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    xorHashTaggedOracle_eq_table table oracle h, ProbOracleComp.run_mapM, run_xorHashQueries,
    List.mapM_pure, ProbOracleComp.run_pure, bind_map_left, pure_bind]
  refine bind_congr fun gs => ?_
  set ms := (gs.take (Q n)).filter (xorHashWordValid (ℓ n) (blockWidth n))
  have htake : (ms.map (decodeXorHashWord (ℓ n) (blockWidth n))).take (Q n) =
      ms.map (decodeXorHashWord (ℓ n) (blockWidth n)) :=
    List.take_of_length_le (by
      simpa only [List.length_map] using
        (List.length_filter_le _ _).trans (List.length_take_le (Q n) gs))
  rw [htake]
  congr 1
  rw [decide_eq_decide]
  simp only [List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨_, ⟨m, hm, rfl⟩, rfl, rfl⟩, _, _, ⟨_, ⟨m', hm', rfl⟩, rfl, rfl⟩, hne, heq⟩
    exact ⟨m, hm, m', hm', fun h' => hne (congrArg (decodeXorHashWord _ _) h'), heq⟩
  · rintro ⟨m, hm, m', hm', hne, heq⟩
    exact ⟨_, _, ⟨_, ⟨m, hm, rfl⟩, rfl, rfl⟩, _, _, ⟨_, ⟨m', hm', rfl⟩, rfl, rfl⟩,
      fun hdec => hne (eq_of_decodeXorHashWord_eq
        (List.mem_filter.mp hm).2 (List.mem_filter.mp hm').2 hdec), heq⟩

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
  rw [xorHashWordCollisionReduction, ProbOracleComp.interpret_simulate]
  congr 2 with ⟨b, i⟩ : 1
  simp [randomFunctionOracle_xorHashTaggedWord, PMF.monad_map_eq_map]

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
  rw [xorHashWordMultiQueryReduction, ProbOracleComp.interpret_simulate]
  congr 2 with ⟨b, i⟩ : 1
  simp [randomFunctionOracle_xorHashTaggedWord, PMF.monad_map_eq_map]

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
