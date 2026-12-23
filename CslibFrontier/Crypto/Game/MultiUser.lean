/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.MultiUser.Sample
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT

/-!
# Generic Multi-User Oracle Lift and Hybrid Reduction Engine

This module provides a generic `n`-user interactive oracle lift and hybrid reduction engine over any
finite operation channel type `Op` (such as `Unit` for IND-CPA or PRF oracles and `Bool` for
two-channel oracles).

Given a single-user key-generation and oracle pair `(genReal, realOracle)` and
`(genIdeal, idealOracle)`, the multi-user lift (`muOracleGame`) samples `users n` independent user
keys via `OracleComp.replicate (users n)` and routes each framed query
`encMultiKeyRequest (u, payload)` (decoded by `decodeMultiKeyRequest`) to user `u`'s key when
`u < users n`, returning `[]` on out-of-range user indices. Because the user index is framed in
the request word, the operation type `Op` remains finite for arbitrary polynomially growing user
schedules `users : ℕ → ℕ`, matching `IsOraclePPT`.

The generic hybrid reductions place real user keys on slots `< slot`, forward slot `slot` to the
external single-user challenge oracle (capping external replies at `replyBound`), and place ideal
user keys on slots `> slot`:

* `muToSingleUserAtSlot`: fixed-slot hybrid reduction (`slot : ℕ`), certified `IsOraclePPT` per
  fixed `slot` (`isOraclePPT_muToSingleUserAtSlot`, with oracle machine and polynomial depending on
  `slot`, not uniform in `slot`), preserving query budgets (`isQueryBounded_muToSingleUserAtSlot`),
  and yielding the triangle-inequality sum bound (`advantage_muOracleGame_le_sum`); the untruncated
  fixed-slot hybrid yields the exact `users n * ε n` statistical (unbounded-adversary) transfer of
  `Game.IndistinguishableWithError` (`indistinguishableWithError_muOracleGame_unbounded`) and the
  exact `q -> q` query-bounded statistical transfer
  (`indistinguishableWithin_muOracleGame_queries`).
* `muToSingleUserHybrid`: sampled hybrid reduction parameterized by `sampleSlot : ℕ → ProbComp ℕ`,
  certified `IsOraclePPT` (`isOraclePPT_muToSingleUserHybrid`) whenever `sampleSlot` is strict PPT,
  preserving query budgets (`isQueryBounded_muToSingleUserHybrid`). With `muUniformSlot`, it gives
  the exact factor-`users n` concrete bound (`advantage_muOracleGame_le_mul_unif`); with
  `muDyadicSlot`, it is strictly fair-coin oracle PPT with factor at most `2 * users n`
  (`advantage_muOracleGame_le_two_mul_dyadic`) and proves asymptotic multi-user
  indistinguishability (`indistinguishable_muOracleGame`) for any unary polynomial-time user count
  `users : ℕ → ℕ`.

## Main definitions

* `Cslib.Crypto.encMultiKeyRequest`, `Cslib.Crypto.decodeMultiKeyRequest`: canonical framed
  `(user, payload)` encoding and total decoder for single-port multi-user oracle queries.
* `Cslib.Crypto.singleUserOracleGame`, `Cslib.Crypto.muOracleGame`: single-user and `users n`-user
  oracle experiments.
* `Cslib.Crypto.muToSingleUserAtSlot`, `Cslib.Crypto.muToSingleUserHybrid`: fixed-slot and sampled
  single-user hybrid reductions.

## Main results

* `Cslib.Crypto.isQueryBounded_muToSingleUserAtSlot`,
  `Cslib.Crypto.isQueryBounded_muToSingleUserHybrid`: `1:1` external query preservation.
* `Cslib.Crypto.isOraclePPT_muToSingleUserAtSlot`,
  `Cslib.Crypto.isOraclePPT_muToSingleUserHybrid`: explicit strict oracle-PPT efficiency
  certificates for the hybrid reductions (per fixed `slot` for `muToSingleUserAtSlot`).
* `Cslib.Crypto.advantage_muOracleGame_le_sum`,
  `Cslib.Crypto.advantage_muOracleGame_eq_mul_hybrid`,
  `Cslib.Crypto.advantage_muOracleGame_le_mul_unif`,
  `Cslib.Crypto.advantage_muOracleGame_le_two_mul_dyadic`: concrete `ℝ≥0` hybrid bounds.
* `Cslib.Crypto.indistinguishableWithError_muOracleGame_unbounded`,
  `Cslib.Crypto.indistinguishableWithin_muOracleGame_queries`,
  `Cslib.Crypto.indistinguishable_muOracleGame`: statistical (unbounded-adversary and
  query-bounded) concrete transfers and asymptotic computational multi-user security transfer from
  single-user indistinguishability.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped BigOperators NNReal

/-! ### Canonical Multi-User Request Framing -/

/-- Single-port encoding of a multi-key / multi-user query: a framed unary user/channel index
(`encUnary`) followed by the raw query bits (`encBits`). -/
abbrev encMultiKeyRequest : (ℕ × List Bool) ↪ List Bool := encProd encUnary encBits

/-- Encoding of a single-user oracle input `(n, (key, (op, payload)))`: unary security parameter,
secret key bit word, operation tag encoded by `encOp`, and request payload bit word. -/
abbrev encMUOracleInput {Op : Type} (encOp : Op ↪ List Bool) :
    ℕ × List Bool × Op × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encOp encBits))

/-- Decode a single-port multi-key / multi-user query word into `(user, query)` by taking the
length of the first delimited field as the unary index and the remaining suffix as query bits. -/
@[expose] def decodeMultiKeyRequest (word : List Bool) : ℕ × List Bool :=
  ((undelimit word).length, dropDelimited word)

/-- Decoding an `encMultiKeyRequest`-framed request recovers both the user index and the query. -/
theorem decodeMultiKeyRequest_encode (req : ℕ × List Bool) :
    decodeMultiKeyRequest (encMultiKeyRequest req) = req := by
  rcases req with ⟨user, payload⟩
  simp only [decodeMultiKeyRequest, encMultiKeyRequest, undelimit_encProd,
    dropDelimited_encProd_encBits, encUnary_apply, List.length_replicate]

/-! ### Generic Single-User and Multi-User Oracle Games -/

/-- Single-user interactive oracle experiment over channel type `Op`: sample one key `k ← genKey n`
and run `A n []` against `oracle n k`. -/
@[expose] def singleUserOracleGame {Op : Type} (genKey : ℕ → ProbComp (List Bool))
    (oracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n : ℕ) : Experiment := do
  let key ← genKey n
  (A n []).run (oracle n key)

/-- Multi-user interactive oracle experiment with `users n` independent users over channel type
`Op`: sample `users n` independent keys via `OracleComp.replicate (users n) (genKey n)`, decode
each query word via `decodeMultiKeyRequest`, answer in-range user indices `u < users n` with user
`u`'s key, and return `[]` for out-of-range user indices. -/
@[expose] def muOracleGame {Op : Type} (users : ℕ → ℕ) (genKey : ℕ → ProbComp (List Bool))
    (oracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n : ℕ) : Experiment := do
  let keys ← OracleComp.replicate (users n) (genKey n)
  (A n []).run fun req =>
    let decoded := decodeMultiKeyRequest req.2
    if decoded.1 < users n then
      oracle n (keys.getD decoded.1 []) (req.1, decoded.2)
    else
      pure []

/-! ### Generic Single-User Hybrid Reductions -/

/-- One-step open oracle handler for the `slot`-th hybrid reduction: answers in-range user indices
`< slot` with `realOracle` under `realKeys`, forwards index `slot` to the external single-user
oracle (post-processing the reply with `cap n payload`), answers indices `> slot` with
`idealOracle` under `idealKeys`, and answers out-of-range indices with `[]`. -/
private def muOracleHandlerAtSlot {Op : Type} (users : ℕ → ℕ)
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (cap : ℕ → List Bool → List Bool → List Bool) (n slot : ℕ)
    (realKeys idealKeys : List (List Bool)) (req : Op × List Bool) :
    FunctionOracleComp Op (List Bool) :=
  let decoded := decodeMultiKeyRequest req.2
  if decoded.1 < users n then
    if decoded.1 < slot then
      ProbOracleComp.sample (realOracle n (realKeys.getD decoded.1 []) (req.1, decoded.2))
    else if decoded.1 = slot then
      cap n decoded.2 <$> ProbOracleComp.query (req.1, decoded.2)
    else
      ProbOracleComp.sample
        (idealOracle n (idealKeys.getD (decoded.1 - slot - 1) []) (req.1, decoded.2))
  else
    pure []

/-- Fixed-slot multi-user-to-single-user hybrid distinguisher parameterized by reply post-processing
`cap`. -/
private def muToSingleUserAtSlotWith {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (cap : ℕ → List Bool → List Bool → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (slot : ℕ) :
    ℕ → List Bool → FunctionOracleComp Op Bool :=
  fun n _ => do
    let realKeys ← ProbOracleComp.sample (OracleComp.replicate slot (genReal n))
    let idealKeys ← ProbOracleComp.sample (OracleComp.replicate (users n - 1 - slot) (genIdeal n))
    ProbOracleComp.simulate
      (muOracleHandlerAtSlot users realOracle idealOracle cap n slot realKeys idealKeys)
      (A n [])

/-- Fixed-slot multi-user-to-single-user hybrid distinguisher: samples `slot` independent real
keys (slots `< slot`) and `users n - 1 - slot` independent ideal keys (slots `> slot`), then
simulates `A n []` with the external challenge oracle at `slot`. -/
def muToSingleUserAtSlot {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (replyBound : ℕ → List Bool → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (slot : ℕ) :
    ℕ → List Bool → FunctionOracleComp Op Bool :=
  muToSingleUserAtSlotWith users genReal genIdeal realOracle idealOracle
    (fun n w => List.take (replyBound n w)) A slot

/-- Sampled multi-user-to-single-user hybrid distinguisher: draws a challenge slot from
`sampleSlot n`; when `slot < users n`, runs `muToSingleUserAtSlot` with real keys `< slot`, the
external challenge oracle at `slot`, and ideal keys `> slot`; otherwise outputs `false` without
querying the external oracle. -/
def muToSingleUserHybrid {Op : Type} (users : ℕ → ℕ) (sampleSlot : ℕ → ProbComp ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (replyBound : ℕ → List Bool → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) :
    ℕ → List Bool → FunctionOracleComp Op Bool :=
  fun n aux => do
    if 0 < users n then
      let slot ← ProbOracleComp.sample (sampleSlot n)
      if slot < users n then
        muToSingleUserAtSlot users genReal genIdeal realOracle idealOracle replyBound A slot n aux
      else
        pure false
    else
      pure false

/-! ### Query-Count Preservation -/

private theorem isQueryBounded_muToSingleUserAtSlotWith {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (cap : ℕ → List Bool → List Bool → List Bool)
    {A : ℕ → List Bool → FunctionOracleComp Op Bool} {n slot budget : ℕ}
    (hA : (A n []).IsQueryBounded budget) :
    (muToSingleUserAtSlotWith users genReal genIdeal realOracle idealOracle cap A slot n
      []).IsQueryBounded budget := by
  refine ProbOracleComp.isCostBounded_sample_bind fun realKeys =>
    ProbOracleComp.isCostBounded_sample_bind fun idealKeys => ?_
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) hA
  cases q with
  | inl m =>
    exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)
  | inr req =>
    simp only [OracleComp.sumHandler, Sum.elim_inr, muOracleHandlerAtSlot]
    split_ifs
    · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
    · exact OracleComp.IsCostBounded.pure _ 1

/-- The fixed-slot hybrid reduction makes at most as many external queries as `A n []`. -/
theorem isQueryBounded_muToSingleUserAtSlot {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (replyBound : ℕ → List Bool → ℕ)
    {A : ℕ → List Bool → FunctionOracleComp Op Bool} {n slot budget : ℕ}
    (hA : (A n []).IsQueryBounded budget) :
    (muToSingleUserAtSlot users genReal genIdeal realOracle idealOracle replyBound A slot n
      []).IsQueryBounded budget :=
  isQueryBounded_muToSingleUserAtSlotWith users genReal genIdeal realOracle idealOracle
    (fun n w => List.take (replyBound n w)) hA

/-- The sampled hybrid reduction makes at most as many external queries as `A n []`. -/
theorem isQueryBounded_muToSingleUserHybrid {Op : Type} (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (replyBound : ℕ → List Bool → ℕ)
    {A : ℕ → List Bool → FunctionOracleComp Op Bool} {n budget : ℕ}
    (hA : (A n []).IsQueryBounded budget) :
    (muToSingleUserHybrid users sampleSlot genReal genIdeal realOracle idealOracle replyBound A
      n []).IsQueryBounded budget := by
  simp only [muToSingleUserHybrid]
  split_ifs
  · refine ProbOracleComp.isCostBounded_sample_bind fun slot => ?_
    split_ifs
    · exact isQueryBounded_muToSingleUserAtSlot users genReal genIdeal realOracle idealOracle
        replyBound hA
    · exact OracleComp.IsCostBounded.pure _ budget
  · exact OracleComp.IsCostBounded.pure _ budget

/-! ### Explicit Strict Oracle-PPT Efficiency Certificates -/

section Efficiency

/-- Per-fixed-slot strict oracle-PPT certificate for the fixed-slot hybrid reduction
`muToSingleUserAtSlot`. The realizing oracle machine and polynomial depend on `slot` (not uniform
in `slot`); for a single uniform reduction across all slots, use `muToSingleUserHybrid` and
`isOraclePPT_muToSingleUserHybrid`. -/
theorem isOraclePPT_muToSingleUserAtSlot {Op : Type} [DecidableEq Op] [Finite Op]
    {encOp : Op ↪ List Bool} {users : ℕ → ℕ}
    {genReal genIdeal : ℕ → ProbComp (List Bool)}
    {realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool)}
    {replyBound : ℕ → List Bool → ℕ}
    {A : ℕ → List Bool → FunctionOracleComp Op Bool}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hgenReal : IsPPTOn encUnary encBits genReal)
    (hgenIdeal : IsPPTOn encUnary encBits genIdeal)
    (hrealOracle : IsPPTOn (encMUOracleInput encOp) encBits
      (fun p => realOracle p.1 p.2.1 p.2.2))
    (hidealOracle : IsPPTOn (encMUOracleInput encOp) encBits
      (fun p => idealOracle p.1 p.2.1 p.2.2))
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hA : IsOraclePPT encBool A) (slot : ℕ) :
    IsOraclePPT encBool
      (muToSingleUserAtSlot users genReal genIdeal realOracle idealOracle replyBound A slot) := by
  realize_oracle_ppt [muToSingleUserAtSlot, muToSingleUserAtSlotWith, muOracleHandlerAtSlot,
    decodeMultiKeyRequest]

/-- Explicit strict oracle-PPT certificate for the sampled hybrid reduction `muToSingleUserHybrid`
whenever the user count `users` is unary polynomial-time and `sampleSlot`, the key samplers,
the oracles, `replyBound`, and `A` are strict PPT. -/
theorem isOraclePPT_muToSingleUserHybrid {Op : Type} [DecidableEq Op] [Finite Op]
    {encOp : Op ↪ List Bool} {users : ℕ → ℕ} {sampleSlot : ℕ → ProbComp ℕ}
    {genReal genIdeal : ℕ → ProbComp (List Bool)}
    {realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool)}
    {replyBound : ℕ → List Bool → ℕ}
    {A : ℕ → List Bool → FunctionOracleComp Op Bool}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hgenReal : IsPPTOn encUnary encBits genReal)
    (hgenIdeal : IsPPTOn encUnary encBits genIdeal)
    (hrealOracle : IsPPTOn (encMUOracleInput encOp) encBits
      (fun p => realOracle p.1 p.2.1 p.2.2))
    (hidealOracle : IsPPTOn (encMUOracleInput encOp) encBits
      (fun p => idealOracle p.1 p.2.1 p.2.2))
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (muToSingleUserHybrid users sampleSlot genReal genIdeal realOracle
      idealOracle replyBound A) := by
  realize_oracle_ppt [muToSingleUserHybrid, muToSingleUserAtSlot, muToSingleUserAtSlotWith,
    muOracleHandlerAtSlot, decodeMultiKeyRequest]

/-- Any strict-PPT single-user oracle pair admits a polynomial-time uniform reply-length bound
covering all supported replies of both `realOracle` and `idealOracle` under supported keys. -/
private theorem exists_muOracle_reply_length_bound {Op : Type} [Finite Op] {encOp : Op ↪ List Bool}
    {genReal genIdeal : ℕ → ProbComp (List Bool)}
    {realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool)}
    (hgenReal : IsPPTOn encUnary encBits genReal)
    (hgenIdeal : IsPPTOn encUnary encBits genIdeal)
    (hrealOracle : IsPPTOn (encMUOracleInput encOp) encBits
      (fun p => realOracle p.1 p.2.1 p.2.2))
    (hidealOracle : IsPPTOn (encMUOracleInput encOp) encBits
      (fun p => idealOracle p.1 p.2.1 p.2.2)) :
    ∃ replyBound : ℕ → List Bool → ℕ,
      ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
        (encProd encUnary encBits) encUnary ∧
      (∀ n, ∀ k ∈ (ProbComp.eval (genReal n)).support, ∀ req,
        ∀ r ∈ (ProbComp.eval (realOracle n k req)).support, r.length ≤ replyBound n req.2) ∧
      (∀ n, ∀ k ∈ (ProbComp.eval (genIdeal n)).support, ∀ req,
        ∀ r ∈ (ProbComp.eval (idealOracle n k req)).support, r.length ≤ replyBound n req.2) := by
  let _ : Fintype Op := Fintype.ofFinite Op
  let opMax : ℕ := Finset.univ.sup fun op : Op => (encOp op).length
  obtain ⟨ckR, dkR, hlenKR⟩ := hgenReal.length_le
  obtain ⟨ckI, dkI, hlenKI⟩ := hgenIdeal.length_le
  obtain ⟨coR, doR, hlenOR⟩ := hrealOracle.length_le
  obtain ⟨coI, doI, hlenOI⟩ := hidealOracle.length_le
  let bound (n : ℕ) (w : List Bool) : ℕ :=
    coR * (2 * n + 2 * (ckR * (n + 1) ^ dkR) + 2 * opMax + w.length + 7) ^ doR +
      coI * (2 * n + 2 * (ckI * (n + 1) ^ dkI) + 2 * opMax + w.length + 7) ^ doI
  have hbranch : ∀ {gen : ℕ → ProbComp (List Bool)}
      {oracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool)} {ck dk co do_ : ℕ},
      (∀ n k, k ∈ (ProbComp.eval (gen n)).support →
        (encBits k).length ≤ ck * ((encUnary n).length + 1) ^ dk) →
      (∀ p r, r ∈ (ProbComp.eval (oracle p.1 p.2.1 p.2.2)).support →
        (encBits r).length ≤ co * ((encMUOracleInput encOp p).length + 1) ^ do_) →
      ∀ n, ∀ k ∈ (ProbComp.eval (gen n)).support, ∀ req,
        ∀ r ∈ (ProbComp.eval (oracle n k req)).support,
          r.length ≤
            co * (2 * n + 2 * (ck * (n + 1) ^ dk) + 2 * opMax + req.2.length + 7) ^ do_ := by
    intro gen oracle ck dk co do_ hlenK hlenO n k hk req r hr
    have hkr := hlenK n k hk
    have hor := hlenO (n, k, req) r hr
    have hop : (encOp req.1).length ≤ opMax :=
      Finset.le_sup (f := fun op : Op => (encOp op).length) (Finset.mem_univ req.1)
    exact hor.trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by enc_len at hkr ⊢) do_))
  refine ⟨bound, by dsimp only [bound]; fun_prop,
    fun n k hk req r hr => (hbranch hlenKR hlenOR n k hk req r hr).trans (Nat.le_add_right _ _),
    fun n k hk req r hr => (hbranch hlenKI hlenOI n k hk req r hr).trans (Nat.le_add_left _ _)⟩

end Efficiency

/-! ### Hybrid Equivalence and Concrete Advantage Bounds -/

/-- The `k`-th interactive multi-user hybrid: users `< k` use `realOracle` with independent real
keys and users `≥ k` use `idealOracle` with independent ideal keys. -/
private def muOracleHybridGame {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n k : ℕ) : Experiment := do
  let realKeys ← OracleComp.replicate k (genReal n)
  let idealKeys ← OracleComp.replicate (users n - k) (genIdeal n)
  (A n []).run fun req =>
    let decoded := decodeMultiKeyRequest req.2
    if decoded.1 < users n then
      if decoded.1 < k then
        realOracle n (realKeys.getD decoded.1 []) (req.1, decoded.2)
      else
        idealOracle n (idealKeys.getD (decoded.1 - k) []) (req.1, decoded.2)
    else
      pure []

private theorem eval_muOracleHybridGame_zero {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n : ℕ) :
    ProbComp.eval (muOracleHybridGame users genReal genIdeal realOracle idealOracle A n 0) =
      ProbComp.eval (muOracleGame users genIdeal idealOracle A n) := by
  simp [muOracleHybridGame, muOracleGame]

private theorem eval_muOracleHybridGame_users {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n : ℕ) :
    ProbComp.eval
        (muOracleHybridGame users genReal genIdeal realOracle idealOracle A n (users n)) =
      ProbComp.eval (muOracleGame users genReal realOracle A n) := by
  simp only [muOracleHybridGame, muOracleGame, Nat.sub_self, OracleComp.replicate_zero, pmf_norm]
  congr 1 with keys : 1
  congr 1
  congr 1
  funext req
  split_ifs with h1
  · rfl
  · rfl

private theorem eval_singleUserOracleGame_real_atSlot {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (cap : ℕ → List Bool → List Bool → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) {n slot : ℕ} (hslot : slot < users n)
    (hcapR : ∀ k ∈ (ProbComp.eval (genReal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (realOracle n k req)).support, cap n req.2 r = r) :
    ProbComp.eval (singleUserOracleGame genReal realOracle
        (muToSingleUserAtSlotWith users genReal genIdeal realOracle idealOracle cap A slot)
        n) =
      ProbComp.eval
        (muOracleHybridGame users genReal genIdeal realOracle idealOracle A n (slot + 1)) := by
  have hsub : users n - 1 - slot = users n - (slot + 1) := by omega
  simp only [singleUserOracleGame, muToSingleUserAtSlotWith, muOracleHybridGame, hsub,
    OracleComp.replicate_snoc, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_simulate, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun pre hpre => ?_
  have hpreLen : pre.length = slot := ((ProbComp.mem_support_replicate_iff _ _ _).mp hpre).1
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  refine PMF.bind_congr_on_support _ _ _ fun post _ => ?_
  rw [ProbOracleComp.eval_run, ProbOracleComp.eval_run]
  congr 2 with req : 1
  simp only [muOracleHandlerAtSlot]
  by_cases hu : (decodeMultiKeyRequest req.2).1 < users n
  · by_cases hlt : (decodeMultiKeyRequest req.2).1 < slot
    · have hlt1 : (decodeMultiKeyRequest req.2).1 < slot + 1 := by omega
      simp only [hu, hlt, hlt1, ↓reduceIte, ProbOracleComp.run_sample,
        List.getD_append_singleton, hpreLen]
    · by_cases heq : (decodeMultiKeyRequest req.2).1 = slot
      · have hlt1 : (decodeMultiKeyRequest req.2).1 < slot + 1 := by omega
        simp only [hu, hlt, hlt1, ↓reduceIte, List.getD_append_singleton, hpreLen]
        simp only [heq, ↓reduceIte, ProbOracleComp.run_map, ProbOracleComp.run_query,
          ProbComp.eval_map]
        exact (PMF.map_congr_on_support _ _ id fun r hr =>
          hcapR k hk (req.1, (decodeMultiKeyRequest req.2).2) r hr).trans
          (PMF.map_id _)
      · have hnot : ¬ (decodeMultiKeyRequest req.2).1 < slot + 1 := by omega
        have hidx : (decodeMultiKeyRequest req.2).1 - slot - 1 =
            (decodeMultiKeyRequest req.2).1 - (slot + 1) := by omega
        simp only [hu, hlt, heq, hnot, ↓reduceIte, ProbOracleComp.run_sample, hidx]
  · simp only [hu, ↓reduceIte, ProbOracleComp.run_pure]

private theorem eval_singleUserOracleGame_ideal_atSlot {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (cap : ℕ → List Bool → List Bool → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) {n slot : ℕ} (hslot : slot < users n)
    (hcapI : ∀ k ∈ (ProbComp.eval (genIdeal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (idealOracle n k req)).support, cap n req.2 r = r) :
    ProbComp.eval (singleUserOracleGame genIdeal idealOracle
        (muToSingleUserAtSlotWith users genReal genIdeal realOracle idealOracle cap A slot)
        n) =
      ProbComp.eval
        (muOracleHybridGame users genReal genIdeal realOracle idealOracle A n slot) := by
  have hsucc : users n - slot = (users n - 1 - slot) + 1 := by omega
  simp only [singleUserOracleGame, muToSingleUserAtSlotWith, muOracleHybridGame, hsucc,
    OracleComp.replicate_succ, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_simulate, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun pre _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  refine PMF.bind_congr_on_support _ _ _ fun post _ => ?_
  rw [ProbOracleComp.eval_run, ProbOracleComp.eval_run]
  congr 2 with req : 1
  simp only [muOracleHandlerAtSlot]
  split_ifs with hu hlt heq
  · simp only [ProbOracleComp.run_sample]
  · simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_map,
      heq, Nat.sub_self, List.getD_cons_zero]
    exact (PMF.map_congr_on_support _ _ id fun r hr =>
      hcapI k hk (req.1, (decodeMultiKeyRequest req.2).2) r hr).trans
      (PMF.map_id _)
  · simp only [ProbOracleComp.run_sample]
    have hpos : (decodeMultiKeyRequest req.2).1 - slot =
        ((decodeMultiKeyRequest req.2).1 - slot - 1) + 1 := by
      omega
    conv_rhs => rw [hpos, List.getD_cons_succ]
  · simp only [ProbOracleComp.run_pure]

private theorem advantage_muOracleGame_le_sum_with {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (cap : ℕ → List Bool → List Bool → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n : ℕ)
    (hcapR : ∀ k ∈ (ProbComp.eval (genReal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (realOracle n k req)).support, cap n req.2 r = r)
    (hcapI : ∀ k ∈ (ProbComp.eval (genIdeal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (idealOracle n k req)).support, cap n req.2 r = r) :
    Game.advantage
        (ProbComp.eval (muOracleGame users genReal realOracle A n))
        (ProbComp.eval (muOracleGame users genIdeal idealOracle A n)) ≤
      ∑ slot ∈ Finset.range (users n),
        Game.advantage
          (ProbComp.eval (singleUserOracleGame genReal realOracle
            (muToSingleUserAtSlotWith users genReal genIdeal realOracle idealOracle cap A slot) n))
          (ProbComp.eval (singleUserOracleGame genIdeal idealOracle
            (muToSingleUserAtSlotWith users genReal genIdeal realOracle idealOracle cap A slot)
            n)) := by
  rw [← eval_muOracleHybridGame_users users genReal genIdeal realOracle idealOracle,
    ← eval_muOracleHybridGame_zero users genReal genIdeal realOracle idealOracle]
  hybrid_step
  intro slot hlt
  rw [eval_singleUserOracleGame_real_atSlot users genReal genIdeal realOracle idealOracle
        cap A hlt hcapR,
      eval_singleUserOracleGame_ideal_atSlot users genReal genIdeal realOracle idealOracle
        cap A hlt hcapI,
      Game.advantage_comm]

/-- Triangle-inequality hybrid sum bound for interactive multi-user oracle games: whenever
`replyBound` upper-bounds supported replies of both single-user oracles, the `users n`-user
advantage is at most the sum of single-user advantages over the `users n` fixed-slot reductions. -/
theorem advantage_muOracleGame_le_sum {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (replyBound : ℕ → List Bool → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n : ℕ)
    (hboundR : ∀ k ∈ (ProbComp.eval (genReal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (realOracle n k req)).support, r.length ≤ replyBound n req.2)
    (hboundI : ∀ k ∈ (ProbComp.eval (genIdeal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (idealOracle n k req)).support, r.length ≤ replyBound n req.2) :
    Game.advantage
        (ProbComp.eval (muOracleGame users genReal realOracle A n))
        (ProbComp.eval (muOracleGame users genIdeal idealOracle A n)) ≤
      ∑ slot ∈ Finset.range (users n),
        Game.advantage
          (ProbComp.eval (singleUserOracleGame genReal realOracle
            (muToSingleUserAtSlot users genReal genIdeal realOracle idealOracle replyBound A slot)
            n))
          (ProbComp.eval (singleUserOracleGame genIdeal idealOracle
            (muToSingleUserAtSlot users genReal genIdeal realOracle idealOracle replyBound A slot)
            n)) :=
  advantage_muOracleGame_le_sum_with users genReal genIdeal realOracle idealOracle
    (fun n w => List.take (replyBound n w)) A n
    (fun k hk req r hr => List.take_of_length_le (hboundR k hk req r hr))
    (fun k hk req r hr => List.take_of_length_le (hboundI k hk req r hr))

/-- Exact uniform-slot hybrid identity for interactive multi-user oracle games: whenever
`sampleSlot n` is uniform on `Fin capacity` with `users n ≤ capacity` and `replyBound` bounds
supported replies of both oracles, the `users n`-user advantage equals `capacity` times the
single-user advantage of `muToSingleUserHybrid` (including at `users n = 0`, where both sides
vanish). -/
theorem advantage_muOracleGame_eq_mul_hybrid {Op : Type} (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (replyBound : ℕ → List Bool → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n capacity : ℕ) [NeZero capacity]
    (hcap : users n ≤ capacity)
    (hlaw : 0 < users n →
      ProbComp.eval (sampleSlot n) = (PMF.uniformOfFintype (Fin capacity)).map Fin.val)
    (hboundR : ∀ k ∈ (ProbComp.eval (genReal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (realOracle n k req)).support, r.length ≤ replyBound n req.2)
    (hboundI : ∀ k ∈ (ProbComp.eval (genIdeal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (idealOracle n k req)).support, r.length ≤ replyBound n req.2) :
    Game.advantage
        (ProbComp.eval (muOracleGame users genReal realOracle A n))
        (ProbComp.eval (muOracleGame users genIdeal idealOracle A n)) =
      (capacity : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (singleUserOracleGame genReal realOracle
            (muToSingleUserHybrid users sampleSlot genReal genIdeal realOracle idealOracle
              replyBound A) n))
          (ProbComp.eval (singleUserOracleGame genIdeal idealOracle
            (muToSingleUserHybrid users sampleSlot genReal genIdeal realOracle idealOracle
              replyBound A) n)) := by
  by_cases hpos : 0 < users n
  · have havg := Game.advantage_hybrid_average
      (fun k => ProbComp.eval
        (muOracleHybridGame users genReal genIdeal realOracle idealOracle A n k))
      (users n) capacity hcap
    rw [eval_muOracleHybridGame_zero, eval_muOracleHybridGame_users, Game.advantage_comm] at havg
    rw [havg]
    congr 1
    rw [Game.advantage_comm]
    congr 1
    · simp only [singleUserOracleGame, muToSingleUserHybrid, hpos, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, hlaw hpos,
        PMF.bind_map, Function.comp_def]
      pmf_swap with i
      by_cases hi : i.val < users n
      · simp only [hi, ↓reduceIte, ← ProbComp.eval_bind]
        exact (eval_singleUserOracleGame_real_atSlot users genReal genIdeal realOracle idealOracle
          (fun n w => List.take (replyBound n w)) A hi
          (fun k hk req r hr => List.take_of_length_le (hboundR k hk req r hr))).symm
      · simp [hi]
    · simp only [singleUserOracleGame, muToSingleUserHybrid, hpos, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, hlaw hpos,
        PMF.bind_map, Function.comp_def]
      pmf_swap with i
      by_cases hi : i.val < users n
      · simp only [hi, ↓reduceIte, ← ProbComp.eval_bind]
        exact (eval_singleUserOracleGame_ideal_atSlot users genReal genIdeal realOracle idealOracle
          (fun n w => List.take (replyBound n w)) A hi
          (fun k hk req r hr => List.take_of_length_le (hboundI k hk req r hr))).symm
      · simp [hi]
  · have hzero : users n = 0 := Nat.eq_zero_of_not_pos hpos
    simp only [hzero, muOracleGame, singleUserOracleGame, muToSingleUserHybrid,
      OracleComp.replicate_zero, lt_self_iff_false, Nat.not_lt_zero, ↓reduceIte,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const,
      Game.advantage_self, mul_zero]

/-- Concrete `ℝ≥0` multi-user hybrid bound with exact factor `users n` using the uniform slot
sampler `muUniformSlot`. -/
theorem advantage_muOracleGame_le_mul_unif {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (replyBound : ℕ → List Bool → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n : ℕ)
    (hboundR : ∀ k ∈ (ProbComp.eval (genReal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (realOracle n k req)).support, r.length ≤ replyBound n req.2)
    (hboundI : ∀ k ∈ (ProbComp.eval (genIdeal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (idealOracle n k req)).support, r.length ≤ replyBound n req.2) :
    Game.advantage
        (ProbComp.eval (muOracleGame users genReal realOracle A n))
        (ProbComp.eval (muOracleGame users genIdeal idealOracle A n)) ≤
      (users n : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (singleUserOracleGame genReal realOracle
            (muToSingleUserHybrid users (muUniformSlot users) genReal genIdeal realOracle
              idealOracle replyBound A) n))
          (ProbComp.eval (singleUserOracleGame genIdeal idealOracle
            (muToSingleUserHybrid users (muUniformSlot users) genReal genIdeal realOracle
              idealOracle replyBound A) n)) := by
  by_cases hpos : 0 < users n
  · have : NeZero (users n) := ⟨Nat.ne_of_gt hpos⟩
    exact (advantage_muOracleGame_eq_mul_hybrid users (muUniformSlot users)
      genReal genIdeal realOracle idealOracle replyBound A n (users n) le_rfl
      (fun _ => eval_muUniformSlot) hboundR hboundI).le
  · have hzero : users n = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero, muOracleGame]

/-- Concrete `ℝ≥0` multi-user hybrid bound for the strict fair-coin oracle-PPT reduction using
`muDyadicSlot`, with factor at most `2 * users n`. -/
theorem advantage_muOracleGame_le_two_mul_dyadic {Op : Type} (users : ℕ → ℕ)
    (genReal genIdeal : ℕ → ProbComp (List Bool))
    (realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool))
    (replyBound : ℕ → List Bool → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Op Bool) (n : ℕ)
    (hboundR : ∀ k ∈ (ProbComp.eval (genReal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (realOracle n k req)).support, r.length ≤ replyBound n req.2)
    (hboundI : ∀ k ∈ (ProbComp.eval (genIdeal n)).support, ∀ req,
      ∀ r ∈ (ProbComp.eval (idealOracle n k req)).support, r.length ≤ replyBound n req.2) :
    Game.advantage
        (ProbComp.eval (muOracleGame users genReal realOracle A n))
        (ProbComp.eval (muOracleGame users genIdeal idealOracle A n)) ≤
      ((2 * users n : ℕ) : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (singleUserOracleGame genReal realOracle
            (muToSingleUserHybrid users (muDyadicSlot users) genReal genIdeal realOracle
              idealOracle replyBound A) n))
          (ProbComp.eval (singleUserOracleGame genIdeal idealOracle
            (muToSingleUserHybrid users (muDyadicSlot users) genReal genIdeal realOracle
              idealOracle replyBound A) n)) := by
  by_cases hpos : 0 < users n
  · refine le_two_mul_of_dyadic_bound hpos fun hcap => ?_
    exact (advantage_muOracleGame_eq_mul_hybrid users (muDyadicSlot users)
      genReal genIdeal realOracle idealOracle replyBound A n (dyadicSize (users n - 1)) hcap
      (fun _ => eval_muDyadicSlot hpos) hboundR hboundI).le
  · have hzero : users n = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero, muOracleGame]

/-! ### Statistical, Resource-Indexed Concrete, and Asymptotic Multi-User Indistinguishability -/

/-- Exact factor-`users n` statistical (unbounded-adversary) transfer of
`Game.IndistinguishableWithError` under the multi-user oracle lift.

This theorem quantifies over arbitrary oracle distinguishers (`Admissible := fun _ => True`) and
requires no polynomial-time hypotheses or reply-length bounds on `users`, the key samplers, or the
oracles. Do not instantiate `Game.IndistinguishableWithError` with `IsOraclePPT encBool` for
computational security: because `Game.IndistinguishableWithError` lets the adversary vary with `n`
against a single error schedule `ε n` and `IsOraclePPT` places no uniform cap on machine states or
polynomials, `IsOraclePPT`-admissible `Game.IndistinguishableWithError` collapses to statistical
closeness for finite `Op`. For computational multi-user security, use
`indistinguishable_muOracleGame` (asymptotic) or combine `advantage_muOracleGame_le_two_mul_dyadic`,
`isOraclePPT_muToSingleUserHybrid`, and `isPPTOn_muDyadicSlot`. -/
theorem indistinguishableWithError_muOracleGame_unbounded {Op : Type} {users : ℕ → ℕ}
    {genReal genIdeal : ℕ → ProbComp (List Bool)}
    {realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool)}
    {ε : ℕ → ℝ≥0}
    (hsingle : Game.IndistinguishableWithError
      (fun A n => ProbComp.eval (singleUserOracleGame genReal realOracle A n))
      (fun A n => ProbComp.eval (singleUserOracleGame genIdeal idealOracle A n))
      (fun _ => True) ε) :
    Game.IndistinguishableWithError
      (fun A n => ProbComp.eval (muOracleGame users genReal realOracle A n))
      (fun A n => ProbComp.eval (muOracleGame users genIdeal idealOracle A n))
      (fun _ => True) (fun n => (users n : ℝ≥0) * ε n) := by
  intro A _ n
  refine (advantage_muOracleGame_le_sum_with users genReal genIdeal realOracle idealOracle
    (fun _ _ => id) A n (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)).trans ?_
  refine (Finset.sum_le_sum fun slot _ => hsingle _ trivial n).trans ?_
  simp

/-- Exact factor-`users n` statistical `Game.WithinQueries` multi-user transfer (`q -> q`),
requiring no PPT premises or reply-length bounds on `users`, key generation, or the oracles. -/
theorem indistinguishableWithin_muOracleGame_queries {Op : Type} {users : ℕ → ℕ}
    {genReal genIdeal : ℕ → ProbComp (List Bool)}
    {realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool)}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsingle : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (singleUserOracleGame genReal realOracle A n))
      (fun A n => ProbComp.eval (singleUserOracleGame genIdeal idealOracle A n))
      Game.WithinQueries ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (muOracleGame users genReal realOracle A n))
      (fun A n => ProbComp.eval (muOracleGame users genIdeal idealOracle A n))
      Game.WithinQueries (fun n q => (users n : ℝ≥0) * ε n q) := by
  intro n q A hA
  refine (advantage_muOracleGame_le_sum_with users genReal genIdeal realOracle idealOracle
    (fun _ _ => id) A n (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)).trans ?_
  refine (Finset.sum_le_sum fun slot _ =>
    hsingle n q _ (isQueryBounded_muToSingleUserAtSlotWith users genReal genIdeal realOracle
      idealOracle (fun _ _ => id) hA)).trans ?_
  simp

/-- **Asymptotic multi-user oracle hybrid theorem**: single-user indistinguishability implies
`users n`-user indistinguishability for any unary polynomial-time user count `users : ℕ → ℕ`, via
the certified strict oracle-PPT dyadic hybrid reduction `muToSingleUserHybrid`. -/
theorem indistinguishable_muOracleGame {Op : Type} [DecidableEq Op] [Finite Op]
    {encOp : Op ↪ List Bool} {users : ℕ → ℕ}
    {genReal genIdeal : ℕ → ProbComp (List Bool)}
    {realOracle idealOracle : ℕ → List Bool → Op × List Bool → ProbComp (List Bool)}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hgenReal : IsPPTOn encUnary encBits genReal)
    (hgenIdeal : IsPPTOn encUnary encBits genIdeal)
    (hrealOracle : IsPPTOn (encMUOracleInput encOp) encBits
      (fun p => realOracle p.1 p.2.1 p.2.2))
    (hidealOracle : IsPPTOn (encMUOracleInput encOp) encBits
      (fun p => idealOracle p.1 p.2.1 p.2.2))
    (hsingle : Game.Indistinguishable
      (fun A n => ProbComp.eval (singleUserOracleGame genReal realOracle A n))
      (fun A n => ProbComp.eval (singleUserOracleGame genIdeal idealOracle A n))
      (IsOraclePPT encBool)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (muOracleGame users genReal realOracle A n))
      (fun A n => ProbComp.eval (muOracleGame users genIdeal idealOracle A n))
      (IsOraclePPT encBool) := by
  obtain ⟨replyBound, hreplyPoly, hboundR, hboundI⟩ :=
    exists_muOracle_reply_length_bound hgenReal hgenIdeal hrealOracle hidealOracle
  refine Game.Indistinguishable.of_reduction hsingle
    (muToSingleUserHybrid users (muDyadicSlot users) genReal genIdeal realOracle idealOracle
      replyBound)
    (fun A hA => isOraclePPT_muToSingleUserHybrid husers (isPPTOn_muDyadicSlot husers)
      hgenReal hgenIdeal hrealOracle hidealOracle hreplyPoly hA)
    (fun A _ => ⟨fun n => 2 * users n, fun _ => 0,
      polynomiallyBounded_two_mul_of_unary husers, negligible_zero, fun n => ?_⟩)
  simpa only [add_zero] using
    advantage_muOracleGame_le_two_mul_dyadic users genReal genIdeal realOracle idealOracle
      replyBound A n (hboundR n) (hboundI n)

end Cslib.Crypto
