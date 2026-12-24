/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Concrete commitment uniformity and forgery attacks for Hess IBS

This module packages the finite-`PMF` commitment uniformity, unbounded `0`-query discrete-log
forgery, and `2`-query nonce-reuse key extraction of `CslibFrontier.Crypto.Protocols.HessIBS` in
the concrete `Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin`
interface.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.HessCommitSpec`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleReal`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleRealGame`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleSimGame`: adaptive commitment-oracle uniformity
  experiments.
* `Cslib.Crypto.Protocols.HessIBS.hessFixedNonceForgeGame`: public-key adaptive fixed-nonce
  signing forgery experiment sampling a uniform master secret `s ← ZMod q` and session nonce
  `k ← ZMod q`, exposing `P.mpk s` to the adversary, and logging signing queries to enforce target
  freshness.
* `Cslib.Crypto.Protocols.HessIBS.hessDlogForger`: explicit `0`-query unbounded discrete-log
  forger recovering a matching master secret scalar from `mpk`.
* `Cslib.Crypto.Protocols.HessIBS.hessNonceReuseForger`: explicit `2`-query `mpk`-independent
  nonce-reuse key recovery and universal forger.

## Main results

* `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleRealGame_eq_sim`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracle_indistinguishableWithin`: exact (`ε = 0`)
  indistinguishability across arbitrary adaptive queries to `P.commit` vs uniform `GT` over any
  `(Resource, Within)`.
* `Cslib.Crypto.Protocols.HessIBS.hessFixedNonceForgeGame_dlogForger_eq_pure_true`,
  `Cslib.Crypto.Protocols.HessIBS.not_hessFixedNonceForge_succWithin_queryOnly`: `0`-query
  unbounded discrete-log forgery with probability `1` once `P.mpk s` is public, refuting
  query-only `Game.SuccWithin` unforgeability at every query budget `qBound` (including `0`).
* `Cslib.Crypto.Protocols.HessIBS.isQueryBounded_hessNonceReuseForger`,
  `Cslib.Crypto.Protocols.HessIBS.queriesSatisfy_hessNonceReuseForger`,
  `Cslib.Crypto.Protocols.HessIBS.hessFixedNonceForgeGame_forger_eq_pure_true`,
  `Cslib.Crypto.Protocols.HessIBS.not_hessFixedNonceForge_succWithin`: `2`-query
  `mpk`-independent fresh-message forgery with probability `1` over uniform `(s, k)`, refuting
  `Game.SuccWithin` over any adversary class admitting `fun _ => hessNonceReuseForger ...`.
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Game
open scoped NNReal

/-! ### Adaptive commitment-oracle uniformity -/

/-- Oracle specification for querying Hess IBS nonce commitments in `GT`. -/
abbrev HessCommitSpec (GT : Type) : OracleSpec Unit := fun _ => GT

/-- Real commitment oracle sampling `k ← ZMod q` uniformly and returning `P.commit k`. -/
@[expose] noncomputable def hessCommitOracleReal (q : ℕ) [NeZero q] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) : Unit → ProbComp GT :=
  fun _ => do
    let k ← ProbComp.uniform (ZMod q)
    return P.commit k

/-- Adaptive real commitment-oracle experiment for adversary `adv`. -/
@[expose] noncomputable def hessCommitOracleRealGame (q : ℕ) [NeZero q] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT)
    (adv : ProbOracleComp (HessCommitSpec GT) Bool) (_n : ℕ) : Game :=
  ProbComp.eval (ProbOracleComp.run adv (hessCommitOracleReal q P))

/-- Adaptive ideal commitment-oracle experiment for adversary `adv`. -/
@[expose] noncomputable def hessCommitOracleSimGame (GT : Type) [Fintype GT] [Nonempty GT]
    (adv : ProbOracleComp (HessCommitSpec GT) Bool) (_n : ℕ) : Game :=
  ProbComp.eval (ProbOracleComp.run adv fun _ => ProbComp.uniform GT)

/-- Over prime `q` with `|GT| = q` and `P.pair P.p₁ P.g₂ ≠ 0`, every adaptive commitment-oracle
program induces the exact same `Game` distribution under real commitments and uniform `GT`. -/
theorem hessCommitOracleRealGame_eq_sim {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    [Fintype GT] (P : Params q G₁ G₂ GT)
    (hcard : Fintype.card GT = q) (hgen : P.pair P.p₁ P.g₂ ≠ 0)
    (adv : ProbOracleComp (HessCommitSpec GT) Bool) (n : ℕ) :
    hessCommitOracleRealGame q P adv n = hessCommitOracleSimGame GT adv n := by
  have heval : ∀ u : Unit,
      ProbComp.eval (hessCommitOracleReal q P u) = ProbComp.eval (ProbComp.uniform GT) := by
    intro _
    simpa [hessCommitOracleReal, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.monad_map_eq_map] using
      P.map_commit_uniform hcard hgen
  simp only [hessCommitOracleRealGame, hessCommitOracleSimGame, ProbOracleComp.eval_run, heval]

/-- Concrete adaptive commitment-oracle indistinguishability (`ε = 0`) over any `(Resource,
Within)` under prime `q`, `|GT| = q`, and `P.pair P.p₁ P.g₂ ≠ 0`. -/
theorem hessCommitOracle_indistinguishableWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    [Fintype GT] (P : Params q G₁ G₂ GT)
    (hcard : Fintype.card GT = q) (hgen : P.pair P.p₁ P.g₂ ≠ 0)
    {Resource : Type*}
    (Within : ℕ → Resource → ProbOracleComp (HessCommitSpec GT) Bool → Prop) :
    Game.IndistinguishableWithin
      (hessCommitOracleRealGame q P) (hessCommitOracleSimGame GT) Within (fun _ _ => 0) := by
  intro n _ adv _
  rw [hessCommitOracleRealGame_eq_sim P hcard hgen adv n]
  simp

/-! ### Public-key fixed-nonce forgery game and attacks -/

/-- Public-key adaptive fixed-nonce signing forgery game: samples a uniform master secret
`s ← ZMod q` and uniform session nonce `k ← ZMod q`, passes the master public key `P.mpk s` to
`adv`, answers every signing query `m` under identity key `s • qid` reusing that fixed nonce `k`,
and accepts iff `target` was never queried and the output signature verifies on `target` under
`P.mpk s`. -/
@[expose] noncomputable def hessFixedNonceForgeGame {q : ℕ} [NeZero q] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (qid : G₁) (target : M)
    (adv : G₂ → ProbOracleComp (fun _ : M => Signature G₁ q) (Signature G₁ q)) (_n : ℕ) : Game :=
  ProbComp.eval do
    let s ← ProbComp.uniform (ZMod q)
    let k ← ProbComp.uniform (ZMod q)
    let (sig, log) ← (adv (P.mpk s)).runLog fun m => pure (P.sign H (s • qid) m k)
    return decide ((∀ p ∈ log, p.1 ≠ target) ∧ P.Verify H (P.mpk s) qid target sig)

/-- Unbounded `0`-query discrete-log forger: given `mpk : G₂`, scans `ZMod q` for a scalar `s'`
satisfying `P.mpk s' = mpk` and signs `target` under `s' • qid` using scalar `k₃`. -/
@[expose] def hessDlogForger {q : ℕ} {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq G₂]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (qid : G₁) (target : M) (k₃ : ZMod q) (mpk : G₂) :
    ProbOracleComp (fun _ : M => Signature G₁ q) (Signature G₁ q) :=
  let s' : ZMod q :=
    match (List.finRange q).find? fun i => decide (P.mpk (i.val : ZMod q) = mpk) with
    | some i => (i.val : ZMod q)
    | none => 0
  pure (P.sign H (s' • qid) target k₃)

/-- On any modulus `q ≠ 0`, `hessDlogForger` recovers a scalar matching `P.mpk s` in `0` queries
and wins `hessFixedNonceForgeGame` with exact probability `1`. -/
theorem hessFixedNonceForgeGame_dlogForger_eq_pure_true {q : ℕ} [NeZero q] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq G₂] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (qid : G₁) (target : M) (k₃ : ZMod q) (n : ℕ) :
    hessFixedNonceForgeGame P H qid target (hessDlogForger P H qid target k₃) n =
      PMF.pure true := by
  have hver (s : ZMod q) : P.Verify H (P.mpk s) qid target
      (P.sign H ((match (List.finRange q).find?
        fun i => decide (P.mpk (i.val : ZMod q) = P.mpk s) with
      | some i => (i.val : ZMod q)
      | none => 0) • qid) target k₃) := by
    cases hfind : (List.finRange q).find?
        (fun i => decide (P.mpk (i.val : ZMod q) = P.mpk s)) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind ⟨s.val, ZMod.val_lt s⟩ (List.mem_finRange _)
      simp at hnone
    | some i =>
      have hi := List.find?_some hfind
      rw [← of_decide_eq_true hi]
      exact P.verify_sign H (i.val : ZMod q) qid target k₃
  simp only [hessFixedNonceForgeGame, hessDlogForger, ProbOracleComp.runLog,
    ProbOracleComp.runState_pure, StateT.run_pure]
  simp [ProbComp.eval_bind, ProbComp.eval_uniform, hver, PMF.map, Function.comp_def,
    PMF.bind_const]

/-- **Unbounded `0`-query discrete-log attack.** Once `P.mpk s` is exposed to the adversary, no
purely query-bounded class of `ProbOracleComp` adversaries can satisfy `Game.SuccWithin` for
`hessFixedNonceForgeGame` at any error bound `ε n r < 1`, even at `qBound n r = 0`. -/
theorem not_hessFixedNonceForge_succWithin_queryOnly {q : ℕ} [NeZero q] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (qid : G₁) (target : M)
    {Resource : Type*} (qBound : ℕ → Resource → ℕ)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (hessFixedNonceForgeGame P H qid target)
      (fun n r adv => ∀ mpk, (adv mpk).IsQueryBounded (qBound n r) ∧
        (adv mpk).QueriesSatisfy (· ≠ target))
      ε := by
  classical
  refine Game.SuccWithin.not_of_lt n r (hessDlogForger P H qid target 0)
    (fun _ => ⟨OracleComp.IsCostBounded.pure _ (qBound n r), OracleComp.QueriesSatisfy.pure _⟩) ?_
  rwa [Game.succProbability_eq_one_iff.mpr
    (hessFixedNonceForgeGame_dlogForger_eq_pure_true P H qid target 0 n)]

/-- Explicit 2-query adaptive nonce-reuse forger: queries `m₁` and `m₂`, extracts `sk` via
`HessIBS.extractKey`, and signs `target` using fresh scalar `k₃`. -/
@[expose] def hessNonceReuseForger {q : ℕ} {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (m₁ m₂ target : M) (k₃ : ZMod q) :
    ProbOracleComp (fun _ : M => Signature G₁ q) (Signature G₁ q) := do
  let sig₁ ← ProbOracleComp.query (spec := fun _ : M => Signature G₁ q) m₁
  let sig₂ ← ProbOracleComp.query (spec := fun _ : M => Signature G₁ q) m₂
  let sk := extractKey sig₁ sig₂
  return P.sign H sk target k₃

/-- `hessNonceReuseForger` makes at most `2` signing-oracle queries on every path. -/
theorem isQueryBounded_hessNonceReuseForger {q : ℕ} {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (m₁ m₂ target : M) (k₃ : ZMod q) :
    (hessNonceReuseForger P H m₁ m₂ target k₃).IsQueryBounded 2 := by
  unfold hessNonceReuseForger
  refine ProbOracleComp.isCostBounded_query_bind fun _ => ?_
  exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0

/-- `hessNonceReuseForger` never queries the challenge message `target` when `m₁ ≠ target` and
`m₂ ≠ target`. -/
theorem queriesSatisfy_hessNonceReuseForger {q : ℕ} {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    {m₁ m₂ target : M} (hm₁ : m₁ ≠ target) (hm₂ : m₂ ≠ target) (k₃ : ZMod q) :
    (hessNonceReuseForger P H m₁ m₂ target k₃).QueriesSatisfy (· ≠ target) := by
  simpa [hessNonceReuseForger, ProbOracleComp.QueriesSatisfy] using
    (ProbOracleComp.QueriesSatisfy.query
      (spec := fun _ : M => Signature G₁ q) (p := (· ≠ target)) hm₁).bind fun _ =>
      (ProbOracleComp.QueriesSatisfy.query
        (spec := fun _ : M => Signature G₁ q) (p := (· ≠ target)) hm₂).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _

/-- Under prime `q`, fresh queried messages `m₁ ≠ target`, `m₂ ≠ target`, and distinct challenge
hashes `H m₁ (P.commit k) ≠ H m₂ (P.commit k)` for every session nonce `k`, ignoring `mpk` and
running `hessNonceReuseForger` wins `hessFixedNonceForgeGame` with exact probability `1`. -/
theorem hessFixedNonceForgeGame_forger_eq_pure_true {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (qid : G₁) {m₁ m₂ target : M} (hm₁ : m₁ ≠ target) (hm₂ : m₂ ≠ target)
    (k₃ : ZMod q) (n : ℕ)
    (hv : ∀ k : ZMod q, H m₁ (P.commit k) ≠ H m₂ (P.commit k)) :
    hessFixedNonceForgeGame P H qid target
      (fun _ => hessNonceReuseForger P H m₁ m₂ target k₃) n = PMF.pure true := by
  have hsk (s k : ZMod q) :
      extractKey (P.sign H (s • qid) m₁ k) (P.sign H (s • qid) m₂ k) = s • qid :=
    P.extractKey_of_nonce_reuse H (s • qid) m₁ m₂ k (hv k)
  have hver (s k : ZMod q) : P.Verify H (P.mpk s) qid target
      (P.sign H (extractKey (P.sign H (s • qid) m₁ k) (P.sign H (s • qid) m₂ k)) target k₃) := by
    rw [hsk s k]
    exact P.verify_sign H s qid target k₃
  simp only [hessFixedNonceForgeGame, hessNonceReuseForger, ProbOracleComp.runLog,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure]
  dsimp only [StateT.run]
  simp [map_pure, ProbComp.eval_bind, ProbComp.eval_uniform, hm₁, hm₂, hver, PMF.map,
    Function.comp_def, PMF.bind_const]

/-- **Nonce-reuse universal forgery attack.** For any adversary class `Within` admitting the
`2`-query `mpk`-independent `hessNonceReuseForger` at `(n, r)` (such as computationally bounded
or `mpk`-oblivious classes where discrete-log search is excluded) and any error bound `ε n r < 1`,
Hess IBS with a reused session nonce fails concrete `Game.SuccWithin` unforgeability whenever two
non-target messages yield distinct challenges `H m₁ (P.commit k) ≠ H m₂ (P.commit k)` across
nonces `k`. -/
theorem not_hessFixedNonceForge_succWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (qid : G₁) {m₁ m₂ target : M} (hm₁ : m₁ ≠ target) (hm₂ : m₂ ≠ target)
    (k₃ : ZMod q)
    (hv : ∀ k : ZMod q, H m₁ (P.commit k) ≠ H m₂ (P.commit k))
    {Resource : Type*}
    {Within : ℕ → Resource →
      (G₂ → ProbOracleComp (fun _ : M => Signature G₁ q) (Signature G₁ q)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hadm : Within n r (fun _ => hessNonceReuseForger P H m₁ m₂ target k₃))
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (hessFixedNonceForgeGame P H qid target) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (fun _ => hessNonceReuseForger P H m₁ m₂ target k₃)
    hadm ?_
  rwa [Game.succProbability_eq_one_iff.mpr
    (hessFixedNonceForgeGame_forger_eq_pure_true P H qid hm₁ hm₂ k₃ n hv)]

end Cslib.Crypto.Protocols.HessIBS
