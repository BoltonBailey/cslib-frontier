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
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete security bounds and nonce-reuse attack for Hess IBS

This module packages the finite-`PMF` commitment uniformity and nonce-reuse key extraction of
`CslibFrontier.Crypto.Protocols.HessIBS` in the concrete `Cslib.Crypto.Game.IndistinguishableWithin`
and `Cslib.Crypto.Game.SuccWithin` interface.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.HessCommitSpec`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleReal`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleRealGame`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleSimGame`: adaptive commitment-oracle uniformity
  experiments.
* `Cslib.Crypto.Protocols.HessIBS.hessFixedNonceForgeGame`: adaptive fixed-nonce signing forgery
  experiment sampling a uniform master secret `s ← ZMod q` and session nonce `k ← ZMod q` while
  logging signing queries to enforce target freshness.
* `Cslib.Crypto.Protocols.HessIBS.hessNonceReuseForger`: explicit `2`-query nonce-reuse key
  recovery and universal forger.

## Main results

* `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleRealGame_eq_sim`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracle_indistinguishableWithin`: exact (`ε = 0`)
  indistinguishability across arbitrary adaptive queries to `P.commit` vs uniform `GT` over any
  `(Resource, Within)`.
* `Cslib.Crypto.Protocols.HessIBS.succProbability_hessFixedNonceForgeGame_le_of_isQueryBounded_zero`
  and `Cslib.Crypto.Protocols.HessIBS.hessFixedNonceForge_succWithin_zero`: `0`-query concrete
  unforgeability (`c / q` bound) when `P.mpk s` is hidden, `P.pair qid P.g₂ ≠ 0`, and `H target` is
  non-zero with bounded fiber size `c`.
* `Cslib.Crypto.Protocols.HessIBS.isQueryBounded_hessNonceReuseForger`,
  `Cslib.Crypto.Protocols.HessIBS.queriesSatisfy_hessNonceReuseForger`,
  `Cslib.Crypto.Protocols.HessIBS.hessFixedNonceForgeGame_forger_eq_pure_true`,
  `Cslib.Crypto.Protocols.HessIBS.not_hessFixedNonceForge_succWithin`: `2`-query fresh-message
  forgery with probability `1` over uniform `(s, k)`.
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

/-! ### Two-query adaptive nonce-reuse universal forgery attack -/

/-- Adaptive fixed-nonce signing forgery game with hidden master public key: samples a uniform
master secret `s ← ZMod q` and a uniform session nonce `k ← ZMod q`, answers every signing query
`m` under identity key `s • qid` reusing that fixed nonce `k`, and accepts iff `target` was never
queried and the output signature verifies on `target` under `P.mpk s`. -/
@[expose] noncomputable def hessFixedNonceForgeGame {q : ℕ} [NeZero q] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (qid : G₁) (target : M)
    (adv : ProbOracleComp (fun _ : M => Signature G₁ q) (Signature G₁ q)) (_n : ℕ) : Game :=
  ProbComp.eval do
    let s ← ProbComp.uniform (ZMod q)
    let k ← ProbComp.uniform (ZMod q)
    let (sig, log) ← adv.runLog fun m => pure (P.sign H (s • qid) m k)
    return decide ((∀ p ∈ log, p.1 ≠ target) ∧ P.Verify H (P.mpk s) qid target sig)

private theorem succProbability_verify_uniform_le {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [Fintype GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q) (qid : G₁) (target : M)
    (hqid : P.pair qid P.g₂ ≠ 0) (hH0 : ∀ r : GT, H target r ≠ 0) {c : ℕ} (sig : Signature G₁ q)
    (hfib : sig.v ≠ 0 → (Finset.univ.filter fun r : GT => H target r = sig.v).card ≤ c) :
    Game.succProbability
      ((PMF.uniformOfFintype (ZMod q)).map fun s =>
        decide (P.Verify H (P.mpk s) qid target sig)) ≤ (c : ℝ≥0) / q := by
  by_cases hv : sig.v = 0
  · have hfalse : (fun s : ZMod q => decide (P.Verify H (P.mpk s) qid target sig)) =
        Function.const _ false := by
      ext s
      simp only [Function.const_apply, Params.Verify, hv, decide_eq_false_iff_not]
      exact (hH0 _).symm
    rw [hfalse, PMF.map_const, Game.succProbability_pure_false]
    exact zero_le
  · let g' : GT := -(sig.v • P.pair qid P.g₂)
    have hg' : g' ≠ 0 := neg_ne_zero.mpr (smul_ne_zero hv hqid)
    let f : ZMod q → GT := fun s => P.pair sig.u P.g₂ + s • g'
    have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    rw [Game.succProbability_map_le_iff_toOuterMeasure_le, PMF.toOuterMeasure_uniformOfFintype,
      ZMod.card, ENNReal.coe_div hq0, ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card_of_injOn f
      (fun s hs => ?_)
      (fun _ _ _ _ h => smul_left_injective (ZMod q) hg' (add_left_cancel h))).trans (hfib hv)))
      zero_le
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      decide_eq_true_eq] at hs ⊢
    dsimp only [Params.Verify, Params.mpk, f, g'] at hs ⊢
    rw [map_smul, smul_smul, mul_comm, ← smul_smul] at hs
    rw [smul_neg, ← sub_eq_add_neg]
    exact hs.symm

/-- Any `0`-query adversary in `hessFixedNonceForgeGame` succeeds with probability at most `c / q`
when `P.pair qid P.g₂ ≠ 0`, `H target` is never zero, and every non-zero challenge output by `adv`
has at most `c` preimages under `H target` (in particular `c = 1` gives `≤ 1 / q` on
single-preimage challenges). -/
theorem succProbability_hessFixedNonceForgeGame_le_of_isQueryBounded_zero
    {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [Fintype GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q) (qid : G₁) (target : M)
    (hqid : P.pair qid P.g₂ ≠ 0) (hH0 : ∀ r : GT, H target r ≠ 0) {c : ℕ}
    {adv : ProbOracleComp (fun _ : M => Signature G₁ q) (Signature G₁ q)}
    (h0 : adv.IsQueryBounded 0)
    (hfib : ∀ sig ∈ (ProbComp.eval (adv.run fun _ => pure ⟨0, 0⟩)).support,
      sig.v ≠ 0 → (Finset.univ.filter fun r : GT => H target r = sig.v).card ≤ c)
    (n : ℕ) :
    Game.succProbability (hessFixedNonceForgeGame P H qid target adv n) ≤ (c : ℝ≥0) / q := by
  let O₀ : M → ProbComp (Signature G₁ q) := fun _ => pure ⟨0, 0⟩
  have hlog (s k : ZMod q) :
      ProbComp.eval (adv.runLog fun m => pure (P.sign H (s • qid) m k)) =
        (ProbComp.eval (adv.run O₀)).map (·, []) := by
    rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState]
    refine (h0.queriesSatisfy_false.runWith_congr
      (oracle' := fun q st => ProbComp.eval (StateT.lift (O₀ q) st))
      (fun _ _ h => h.elim) []).trans ?_
    rw [← ProbOracleComp.eval_runState, ProbOracleComp.runState_lift, ProbComp.eval_map]
  have hgame : hessFixedNonceForgeGame P H qid target adv n =
      (ProbComp.eval (adv.run O₀)).bind fun sig =>
        (PMF.uniformOfFintype (ZMod q)).map fun s =>
          decide (P.Verify H (P.mpk s) qid target sig) := by
    simp only [hessFixedNonceForgeGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, hlog, PMF.bind_const, PMF.bind_map, Function.comp_def,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
    rw [PMF.bind_comm]
    rfl
  rw [hgame]
  exact Game.succProbability_bind_le_of_support _ _ fun sig hsig =>
    succProbability_verify_uniform_le P H qid target hqid hH0 sig (hfib sig hsig)

/-- **Zero-query concrete unforgeability.** At `qBound n r = 0`, `hessFixedNonceForgeGame`
satisfies `Game.SuccWithin` with error `c / q` whenever `P.pair qid P.g₂ ≠ 0`, `H target` avoids
`0`, and every non-zero challenge has fiber size at most `c`. -/
theorem hessFixedNonceForge_succWithin_zero {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [Fintype GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q) (qid : G₁) (target : M)
    (hqid : P.pair qid P.g₂ ≠ 0) (hH0 : ∀ r : GT, H target r ≠ 0) {c : ℕ}
    (hfib : ∀ v : ZMod q, v ≠ 0 → (Finset.univ.filter fun r : GT => H target r = v).card ≤ c)
    {Resource : Type*} (qBound : ℕ → Resource → ℕ) (hq0 : ∀ n r, qBound n r = 0) :
    Game.SuccWithin
      (hessFixedNonceForgeGame P H qid target)
      (fun n r adv => adv.IsQueryBounded (qBound n r) ∧ adv.QueriesSatisfy (· ≠ target))
      (fun _ _ => (c : ℝ≥0) / q) := by
  intro n r adv ⟨hbound, _⟩
  rw [hq0 n r] at hbound
  exact succProbability_hessFixedNonceForgeGame_le_of_isQueryBounded_zero P H qid target
    hqid hH0 hbound (fun sig _ => hfib sig.v) n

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
hashes `H m₁ (P.commit k) ≠ H m₂ (P.commit k)` for every session nonce `k`, `hessNonceReuseForger`
wins `hessFixedNonceForgeGame` with exact probability `1`. -/
theorem hessFixedNonceForgeGame_forger_eq_pure_true {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (qid : G₁) {m₁ m₂ target : M} (hm₁ : m₁ ≠ target) (hm₂ : m₂ ≠ target)
    (k₃ : ZMod q) (n : ℕ)
    (hv : ∀ k : ZMod q, H m₁ (P.commit k) ≠ H m₂ (P.commit k)) :
    hessFixedNonceForgeGame P H qid target
      (hessNonceReuseForger P H m₁ m₂ target k₃) n = PMF.pure true := by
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

/-- **Nonce-reuse universal forgery attack.** For any query-bounded fresh-message EUF class
allowing at least `2` signing queries (`2 ≤ qBound n r`) and any error bound `ε n r < 1`,
Hess IBS with a reused session nonce fails concrete `Game.SuccWithin` unforgeability whenever two
non-target messages yield distinct challenges `H m₁ (P.commit k) ≠ H m₂ (P.commit k)` across
nonces `k`. -/
theorem not_hessFixedNonceForge_succWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (qid : G₁) {m₁ m₂ target : M} (hm₁ : m₁ ≠ target) (hm₂ : m₂ ≠ target)
    (hv : ∀ k : ZMod q, H m₁ (P.commit k) ≠ H m₂ (P.commit k))
    {Resource : Type*} (qBound : ℕ → Resource → ℕ)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hq2 : 2 ≤ qBound n r) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (hessFixedNonceForgeGame P H qid target)
      (fun n r adv => adv.IsQueryBounded (qBound n r) ∧ adv.QueriesSatisfy (· ≠ target))
      ε := by
  refine Game.SuccWithin.not_of_lt n r (hessNonceReuseForger P H m₁ m₂ target 0)
    ⟨(isQueryBounded_hessNonceReuseForger P H m₁ m₂ target 0).mono hq2,
      queriesSatisfy_hessNonceReuseForger P H hm₁ hm₂ 0⟩ ?_
  rwa [Game.succProbability_eq_one_iff.mpr
    (hessFixedNonceForgeGame_forger_eq_pure_true P H qid hm₁ hm₂ 0 n hv)]

end Cslib.Crypto.Protocols.HessIBS
