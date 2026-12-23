/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Inversion

/-!
# Lamport Hash-Chain Authentication (S/KEY) and TESLA Broadcast Authentication

This module formalizes hash-chain one-time password authentication (`S/KEY`, Lamport, CACM 1981)
and delayed key-disclosure broadcast authentication (`TESLA`, Perrig, Canetti, Tygar, and Song,
IEEE S&P 2000 / IEEE/ACM Transactions on Networking 2002) over an arbitrary transition map
`f : H → H`.

Both protocols authenticate future tokens or disclosed keys backward along a one-way chain
`otp f seed n i := f^[n - i] seed` anchored at `otp f seed n 0 = f^[n] seed`:
* **Stateful S/KEY verifier (`VerifierState H`):** maintains the latest accepted token `current`,
  consumed step count `step`, and chain length bound `limit`, advancing one step (`verifyNext` /
  `advanceNext` / `authenticateSeq`) or checking skipped tokens (`verifySkip`).
* **Anti-replay and orbit acyclicity (`ChainAcyclic`):** any prefix without collisions rejects
  replays of previously consumed tokens or the current anchor once `n - i' + skip` stays within the
  acyclic bound; conversely, short cycles permit replay both for injective maps whose orbit returns
  to the seed and for non-injective maps entering a cycle after step `0`.
* **Preimage reductions (`preimage_of_verifySkip`, `probComp_verifySkip_le_inversionExperiment`):**
  any accepted skip token (`skip ≥ 1`) immediately yields a one-step `f`-preimage `f^[skip - 1] tok`
  of `st.current`, lifting for `s < n` over any `ProbComp` seed sampler to a reduction into
  `Cslib.Crypto.inversionExperiment`.
* **TESLA delayed key disclosure (`Packet M T`, `teslaAuthenticate`):** buffers packets arriving
  strictly before `discloseTime pkt.interval` (`teslaBufferOk`) and verifies disclosed keys
  backward against `(anchorInterval, anchorVal)` within the chain-length bound `limit`
  (`anchorInterval < interval ≤ limit`, `teslaVerifyKey`), yielding a sharp dichotomy
  (`tesla_forgery_dichotomy`): any accepted pre-disclosure packet (for chain length `limit = n`)
  yields either a valid MAC tag under the undisclosed honest interval key
  `otp f seed n pkt.interval` or a strict second-preimage collision against an honest link of the
  chain (so injective chains force key binding, `tesla_of_injective`).

## Main definitions

* `Cslib.Crypto.Protocols.HashChainAuth.otp`: `i`-th one-time token `f^[n - i] seed` (`i = 0`
  gives the root commitment `f^[n] seed`).
* `Cslib.Crypto.Protocols.HashChainAuth.VerifierState`,
  `Cslib.Crypto.Protocols.HashChainAuth.initState`,
  `Cslib.Crypto.Protocols.HashChainAuth.verifyNext`,
  `Cslib.Crypto.Protocols.HashChainAuth.advanceNext`,
  `Cslib.Crypto.Protocols.HashChainAuth.verifySkip`,
  `Cslib.Crypto.Protocols.HashChainAuth.authenticateSeq`: stateful step-bounded single-step,
  multi-skip, and sequential S/KEY verification.
* `Cslib.Crypto.Protocols.HashChainAuth.ChainAcyclic`: absence of collisions on `{0, ..., m}`.
* `Cslib.Crypto.Protocols.HashChainAuth.Packet`,
  `Cslib.Crypto.Protocols.HashChainAuth.teslaMakePacket`,
  `Cslib.Crypto.Protocols.HashChainAuth.teslaBufferOk`,
  `Cslib.Crypto.Protocols.HashChainAuth.teslaVerifyKey`,
  `Cslib.Crypto.Protocols.HashChainAuth.teslaAuthenticate`: TESLA delayed-disclosure packet
  structure, sender construction, arrival buffering check, key-chain verification, and receiver
  authentication.

## Main results

* `Cslib.Crypto.Protocols.HashChainAuth.verifyNext_otp`,
  `Cslib.Crypto.Protocols.HashChainAuth.verifySkip_otp`,
  `Cslib.Crypto.Protocols.HashChainAuth.authenticateSeq_otp`,
  `Cslib.Crypto.Protocols.HashChainAuth.authenticateSeq_step_le_limit`: completeness for
  single-step, multi-skip, and `N`-step sequences walking `initState f seed n` down to
  `⟨seed, n, n⟩`, and preservation of the `step ≤ limit` invariant.
* `Cslib.Crypto.Protocols.HashChainAuth.not_verifySkip_replay`: acyclicity up to `n - i' + skip`
  strictly rejects replays of consumed tokens and the anchor (`i' ≤ s`).
* `Cslib.Crypto.Protocols.HashChainAuth.preimage_of_verifySkip`,
  `Cslib.Crypto.Protocols.HashChainAuth.probComp_verifySkip_le_inversionExperiment`: deterministic
  one-step preimage extraction and seed-sampled `ProbComp` reduction to `inversionExperiment`.
* `Cslib.Crypto.Protocols.HashChainAuth.teslaAuthenticate_makePacket`,
  `Cslib.Crypto.Protocols.HashChainAuth.tesla_forgery_dichotomy`,
  `Cslib.Crypto.Protocols.HashChainAuth.tesla_of_injective`: TESLA completeness, exact
  MAC-vs-collision forgery dichotomy, and key binding for injective chains (`k = otp f seed n
  pkt.interval`, hence `mac (otp ...) msg = tag`).

## Scope

* This module is complementary to `Cslib.Crypto.lamportScheme` (Lamport one-time bit-signatures)
  and `Cslib.Crypto.repeatedIterateExperiment` (asymptotic multi-chain inversion games).
* Computational one-wayness / collision resistance of `f`, existential EUF-CMA MAC games, clock
  synchronization drift tolerances, and PPT machine encodings are out of scope.
* Anti-replay of consumed tokens or the root anchor applies `f` past iterate `n`, so
  `not_verifySkip_replay` requires acyclicity up to `n - i' + skip` rather than `n` alone:
  bijective/injective maps with a short cycle permit replay once `n - i' + skip` wraps around the
  cycle, while non-injective maps can enter a cycle strictly past the seed after `n` steps and
  immediately permit replay. Late TESLA packets with `discloseTime pkt.interval ≤ arrivalTime`
  fail `teslaBufferOk`, whereas dropping that timing check allows post-disclosure forgery;
  similarly, `teslaVerifyKey` enforces `interval ≤ limit` so past-seed preimages and cyclic anchor
  replays beyond the chain length `limit` are rejected.
-/

public section

namespace Cslib.Crypto.Protocols.HashChainAuth

open Cslib

section ChainsAndSKey

variable {H : Type*}

/-- `i`-th S/KEY one-time password `f^[n - i] seed` (`1 ≤ i ≤ n`, with `i = 0` giving the root
anchor `f^[n] seed`). -/
@[expose] def otp (f : H → H) (seed : H) (n i : ℕ) : H :=
  f^[n - i] seed

/-- Stateful S/KEY verifier state holding the last accepted token `current`, consumed step count
`step`, and maximum chain bound `limit`. -/
@[ext] structure VerifierState (H : Type*) where
  /-- Current trusted hash-chain value (initially the commitment `otp f seed n 0`). -/
  current : H
  /-- Number of authentication steps consumed so far. -/
  step : ℕ
  /-- Maximum number of authentication steps permitted on this chain (`step ≤ limit`). -/
  limit : ℕ
  deriving DecidableEq

/-- Initial verifier state anchored at `otp f seed n 0` with `step = 0` and `limit = n`. -/
@[expose] def initState (f : H → H) (seed : H) (n : ℕ) : VerifierState H :=
  ⟨otp f seed n 0, 0, n⟩

/-- Single-step S/KEY verification checking `st.step + 1 ≤ st.limit` and `f tok = st.current`. -/
@[expose] def verifyNext [DecidableEq H] (f : H → H) (st : VerifierState H) (tok : H) : Bool :=
  decide (st.step + 1 ≤ st.limit ∧ f tok = st.current)

/-- Advance the verifier state by one accepted token. -/
@[expose] def advanceNext (tok : H) (st : VerifierState H) : VerifierState H :=
  ⟨tok, st.step + 1, st.limit⟩

/-- Multi-skip S/KEY verification checking `0 < skip`, `st.step + skip ≤ st.limit`, and
`f^[skip] tok = st.current`. -/
@[expose] def verifySkip [DecidableEq H] (f : H → H) (st : VerifierState H) (skip : ℕ)
    (tok : H) : Bool :=
  decide (0 < skip ∧ st.step + skip ≤ st.limit ∧ f^[skip] tok = st.current)

/-- Run a sequence of single-step S/KEY tokens starting from `st`, returning `none` if any check
fails. -/
@[expose] def authenticateSeq [DecidableEq H] (f : H → H) (st : VerifierState H) :
    List H → Option (VerifierState H)
  | [] => some st
  | tok :: rest =>
      if verifyNext f st tok then authenticateSeq f (advanceNext tok st) rest else none

/-- Prefix acyclicity up to `m`: distinct indices `a < b ≤ m` never collide along `f^[·] seed`. -/
@[expose] def ChainAcyclic (f : H → H) (seed : H) (m : ℕ) : Prop :=
  ∀ ⦃a b : ℕ⦄, a < b → b ≤ m → f^[a] seed ≠ f^[b] seed

/-- Single-step S/KEY completeness: token `otp f seed n (s + 1)` passes `verifyNext` from state
`⟨otp f seed n s, s, n⟩` whenever `s < n`. -/
theorem verifyNext_otp [DecidableEq H] (f : H → H) (seed : H) {n s : ℕ} (hs : s < n) :
    verifyNext f ⟨otp f seed n s, s, n⟩ (otp f seed n (s + 1)) = true := by
  have heq : (n - (s + 1)).succ = n - s := by omega
  simp only [verifyNext, decide_eq_true_eq, otp, ← Function.iterate_succ_apply' f, heq]
  exact ⟨hs, trivial⟩

/-- Multi-skip S/KEY completeness: token `otp f seed n (s + skip)` passes `verifySkip` with
`0 < skip` from `⟨otp f seed n s, s, n⟩` whenever `s + skip ≤ n`. -/
theorem verifySkip_otp [DecidableEq H] (f : H → H) (seed : H) {n s skip : ℕ} (hpos : 0 < skip)
    (hle : s + skip ≤ n) :
    verifySkip f ⟨otp f seed n s, s, n⟩ skip (otp f seed n (s + skip)) = true := by
  have heq : skip + (n - (s + skip)) = n - s := by omega
  simp only [verifySkip, decide_eq_true_eq, otp, ← Function.iterate_add_apply f, heq]
  exact ⟨hpos, hle, trivial⟩

/-- Inductive multi-step S/KEY completeness: authenticating `N` consecutive tokens starting after
step `s` (`s + N ≤ n`) advances `⟨otp f seed n s, s, n⟩` to `⟨otp f seed n (s + N), s + N, n⟩`
(walking `initState f seed n` down to `⟨seed, n, n⟩` when `s = 0, N = n`). -/
theorem authenticateSeq_otp [DecidableEq H] (f : H → H) (seed : H) (n : ℕ) :
    ∀ N s : ℕ, s + N ≤ n →
      authenticateSeq f ⟨otp f seed n s, s, n⟩
          ((List.range N).map fun k => otp f seed n (s + k + 1)) =
        some ⟨otp f seed n (s + N), s + N, n⟩
  | 0, s, _ => by simp [authenticateSeq]
  | N + 1, s, hle => by
    have hstep := verifyNext_otp f seed (n := n) (s := s) (by omega)
    have hih := authenticateSeq_otp f seed n N (s + 1) (by omega)
    have hmap :
        ((List.range (N + 1)).map fun k => otp f seed n (s + k + 1)) =
          otp f seed n (s + 1) ::
            (List.range N).map fun k => otp f seed n (s + 1 + k + 1) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ (· :: ·) rfl (List.map_congr_left fun k _ => ?_)
      exact congrArg (otp f seed n) (by omega)
    simp only [hmap, authenticateSeq, hstep, ↓reduceIte, advanceNext]
    rw [show s + (N + 1) = s + 1 + N by omega]
    exact hih

/-- Sequential S/KEY authentication advances `step` by `toks.length` while preserving `limit` and
the `step ≤ limit` invariant. -/
theorem authenticateSeq_step_le_limit [DecidableEq H] (f : H → H) :
    ∀ (toks : List H) (st st' : VerifierState H),
      st.step ≤ st.limit → authenticateSeq f st toks = some st' →
        st'.step = st.step + toks.length ∧ st'.step ≤ st'.limit ∧ st'.limit = st.limit
  | [], st, st', hle, heq => by
    simp only [authenticateSeq, Option.some.injEq] at heq
    subst heq
    simp [hle]
  | tok :: rest, st, st', hle, heq => by
    simp only [authenticateSeq] at heq
    split_ifs at heq with hstep
    · have hok : st.step + 1 ≤ st.limit :=
        (by simpa [verifyNext] using hstep : st.step + 1 ≤ st.limit ∧ f tok = st.current).left
      obtain ⟨hsum, hlim, hkeep⟩ :=
        authenticateSeq_step_le_limit f rest (advanceNext tok st) st' hok heq
      refine ⟨?_, hlim, hkeep⟩
      dsimp only [advanceNext] at hsum
      simp only [List.length_cons]
      omega

/-- Anti-replay under chain acyclicity: if the chain from `seed` has no cycle up to index `m` with
`n - i' + skip ≤ m`, replaying any already-consumed token or root anchor `otp f seed n i'`
(`i' ≤ s`) is strictly rejected by `verifySkip`. -/
theorem not_verifySkip_replay [DecidableEq H] (f : H → H) (seed : H) {n m s i' skip : ℕ}
    (hi' : i' ≤ s) (hm : n - i' + skip ≤ m) (hacyc : ChainAcyclic f seed m) :
    verifySkip f ⟨otp f seed n s, s, n⟩ skip (otp f seed n i') = false := by
  refine Bool.eq_false_iff.mpr fun hacc => ?_
  rw [verifySkip, decide_eq_true_eq] at hacc
  obtain ⟨hpos, _, heq⟩ := hacc
  have hlt : n - s < skip + (n - i') := by omega
  have hbm : skip + (n - i') ≤ m := by omega
  have hcol : f^[n - s] seed = f^[skip + (n - i')] seed := by
    rw [Function.iterate_add_apply]
    exact heq.symm
  exact hacyc hlt hbm hcol

end ChainsAndSKey

section PreimageReduction

/-- Every accepting `verifySkip` token directly yields a one-step preimage `f^[skip - 1] tok` of
`st.current` under `f` (together with `0 < skip`). -/
theorem preimage_of_verifySkip {H : Type*} [DecidableEq H] (f : H → H) (st : VerifierState H)
    (skip : ℕ) (tok : H) (hacc : verifySkip f st skip tok = true) :
    0 < skip ∧ f (f^[skip - 1] tok) = st.current := by
  rw [verifySkip, decide_eq_true_eq] at hacc
  obtain ⟨hpos, _, heq⟩ := hacc
  have hsub : (skip - 1).succ = skip := by omega
  refine ⟨hpos, ?_⟩
  rw [← Function.iterate_succ_apply' f (skip - 1), hsub]
  exact heq

/-- Seed-sampled `ProbComp` preimage reduction: any randomized skip adversary given
`⟨otp f seed n s, s, n⟩` (`s < n`) reduces its `verifySkip` acceptance probability to
`Cslib.Crypto.inversionExperiment` on the `(n - s - 1)`-th iterate of `seedSample`. -/
theorem probComp_verifySkip_le_inversionExperiment {H : Type} [DecidableEq H]
    (seedSample : ProbComp H) (f : H → H) {n s : ℕ} (hs : s < n)
    (A : VerifierState H → ProbComp (ℕ × H)) :
    (ProbComp.eval do
      let seed ← seedSample
      let p ← A ⟨otp f seed n s, s, n⟩
      return verifySkip f ⟨otp f seed n s, s, n⟩ p.fst p.snd) true ≤
    (ProbComp.eval (inversionExperiment (f^[n - s - 1] <$> seedSample) f fun y => do
      let p ← A ⟨y, s, n⟩
      return f^[p.fst - 1] p.snd)) true := by
  have hsucc (seed : H) : f (f^[n - s - 1] seed) = otp f seed n s := by
    have heq : (n - s - 1).succ = n - s := by omega
    rw [← Function.iterate_succ_apply' f (n - s - 1), heq, otp]
  rw [ProbComp.eval_inversionExperiment, inversionExperiment_eq_bind_map,
    ProbComp.eval_map, PMF.bind_map, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun seed => mul_le_mul_of_nonneg_left ?_ zero_le
  simp only [Function.comp_apply, ProbComp.eval_bind, ProbComp.eval_pure, hsucc seed]
  rw [PMF.map_bind]
  simp only [PMF.pure_map, PMF.bind_apply, PMF.pure_apply]
  refine tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (beq_iff_eq.mpr
      (preimage_of_verifySkip f ⟨otp f seed n s, s, n⟩ p.fst p.snd h1.symm).right).symm h2
  · exact zero_le_one
  · exact le_rfl

end PreimageReduction

section TESLA

variable {H M T : Type*}

/-- TESLA broadcast authentication packet pairing an interval index, message, and MAC tag. -/
@[ext] structure Packet (M T : Type*) where
  /-- Key-disclosure interval `i` under which `tag` was computed. -/
  interval : ℕ
  /-- Broadcast payload. -/
  msg : M
  /-- MAC tag `mac k_i msg`. -/
  tag : T
  deriving DecidableEq

/-- Construct a TESLA packet for interval `interval`, key `key`, and payload `msg`. -/
@[expose] def teslaMakePacket (mac : H → M → T) (interval : ℕ) (key : H) (msg : M) :
    Packet M T :=
  ⟨interval, msg, mac key msg⟩

/-- TESLA timing / buffering safety check: accept packets only before key disclosure for their
interval. -/
@[expose] def teslaBufferOk (discloseTime : ℕ → ℕ) (arrivalTime : ℕ) (pkt : Packet M T) : Bool :=
  decide (arrivalTime < discloseTime pkt.interval)

/-- Disclosed-key verification against a trusted earlier hash-chain anchor `(anchorInterval,
anchorVal)` with chain-length bound `limit`: checks `anchorInterval < interval ≤ limit` and
`f^[interval - anchorInterval] disclosedKey = anchorVal`. -/
@[expose] def teslaVerifyKey [DecidableEq H] (f : H → H) (anchorInterval : ℕ) (anchorVal : H)
    (limit interval : ℕ) (disclosedKey : H) : Bool :=
  decide (anchorInterval < interval ∧ interval ≤ limit ∧
    f^[interval - anchorInterval] disclosedKey = anchorVal)

/-- Full TESLA authentication against chain-length bound `limit`: packet arrived before key
disclosure, disclosed key hashes back to the trusted anchor within `anchorInterval < pkt.interval ≤
limit`, and MAC verifies under the disclosed key. -/
@[expose] def teslaAuthenticate [DecidableEq H] [DecidableEq T] (f : H → H) (mac : H → M → T)
    (discloseTime : ℕ → ℕ) (anchorInterval : ℕ) (anchorVal : H) (limit arrivalTime : ℕ)
    (pkt : Packet M T) (disclosedKey : H) : Bool :=
  teslaBufferOk discloseTime arrivalTime pkt &&
    teslaVerifyKey f anchorInterval anchorVal limit pkt.interval disclosedKey &&
    decide (mac disclosedKey pkt.msg = pkt.tag)

private theorem iterate_collision_of_ne (f : H → H) :
    ∀ d : ℕ, ∀ x y : H, x ≠ y → f^[d] x = f^[d] y →
      ∃ m < d, f^[m] x ≠ f^[m] y ∧ f (f^[m] x) = f (f^[m] y)
  | 0, x, y, hxy, heq => absurd heq hxy
  | d + 1, x, y, hxy, heq => by
    by_cases hstep : f x = f y
    · exact ⟨0, Nat.zero_lt_succ d, hxy, hstep⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at heq
      obtain ⟨m, hm, hne, hcol⟩ := iterate_collision_of_ne f d (f x) (f y) hstep heq
      refine ⟨m + 1, Nat.succ_lt_succ hm, ?_, ?_⟩
      · simpa only [Function.iterate_succ_apply] using hne
      · simpa only [Function.iterate_succ_apply] using hcol

/-- Honest TESLA completeness: any packet created under `otp f seed n interval` (`j < interval ≤ n`)
that arrives before `discloseTime interval` authenticates against anchor `otp f seed n j` with
chain-length bound `n`. -/
theorem teslaAuthenticate_makePacket [DecidableEq H] [DecidableEq T] (f : H → H)
    (mac : H → M → T) (discloseTime : ℕ → ℕ) (seed : H) {n j interval arrivalTime : ℕ}
    (hj : j < interval) (hle : interval ≤ n) (htime : arrivalTime < discloseTime interval)
    (msg : M) :
    teslaAuthenticate f mac discloseTime j (otp f seed n j) n arrivalTime
        (teslaMakePacket mac interval (otp f seed n interval) msg) (otp f seed n interval) =
      true := by
  have heq : interval - j + (n - interval) = n - j := by omega
  simp only [teslaAuthenticate, teslaBufferOk, teslaVerifyKey, teslaMakePacket, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true htime, decide_eq_true ⟨hj, hle, ?_⟩⟩, decide_eq_true trivial⟩
  simp only [otp]
  rw [← Function.iterate_add_apply f, heq]

/-- Exact TESLA security dichotomy: any packet authenticated before its key-disclosure time against
trusted anchor `(j, otp f seed n j)` and chain-length bound `n` satisfies `pkt.interval ≤ n` and
yields either a valid MAC tag under the honest undisclosed key `otp f seed n pkt.interval`, or a
distinct key `k ≠ otp f seed n pkt.interval` giving a preimage of the trusted anchor
`otp f seed n j` and a strict second-preimage collision against an honest hash-chain node
`otp f seed n (pkt.interval - m - 1)`. -/
theorem tesla_forgery_dichotomy [DecidableEq H] [DecidableEq T] (f : H → H) (mac : H → M → T)
    (discloseTime : ℕ → ℕ) (seed : H) {n j arrivalTime : ℕ} (pkt : Packet M T) (k : H)
    (hauth : teslaAuthenticate f mac discloseTime j (otp f seed n j) n arrivalTime pkt k = true) :
    (arrivalTime < discloseTime pkt.interval ∧ j < pkt.interval ∧ pkt.interval ≤ n) ∧
      (mac (otp f seed n pkt.interval) pkt.msg = pkt.tag ∨
        (k ≠ otp f seed n pkt.interval ∧
          f (f^[pkt.interval - j - 1] k) = otp f seed n j ∧
          ∃ m < pkt.interval - j,
            f^[m] k ≠ otp f seed n (pkt.interval - m) ∧
              f (f^[m] k) = otp f seed n (pkt.interval - m - 1))) := by
  simp only [teslaAuthenticate, teslaBufferOk, teslaVerifyKey, Bool.and_eq_true,
    decide_eq_true_eq] at hauth
  obtain ⟨⟨htime, hj, hle, hchain⟩, hmac⟩ := hauth
  refine ⟨⟨htime, hj, hle⟩, ?_⟩
  by_cases hk : k = otp f seed n pkt.interval
  · subst hk
    exact Or.inl hmac
  · refine Or.inr ⟨hk, ?_, ?_⟩
    · have hsub : (pkt.interval - j - 1).succ = pkt.interval - j := by omega
      rw [← Function.iterate_succ_apply' f (pkt.interval - j - 1), hsub]
      exact hchain
    · have hexp : pkt.interval - j + (n - pkt.interval) = n - j := by omega
      have hdiff : f^[pkt.interval - j] k = f^[pkt.interval - j] (otp f seed n pkt.interval) := by
        rw [otp, ← Function.iterate_add_apply f, hexp]
        exact hchain
      obtain ⟨m, hm, hne, hcol⟩ := iterate_collision_of_ne f (pkt.interval - j) k
        (otp f seed n pkt.interval) hk hdiff
      have hstep1 : m + (n - pkt.interval) = n - (pkt.interval - m) := by omega
      have hstep2 : (n - (pkt.interval - m)).succ = n - (pkt.interval - m - 1) := by omega
      refine ⟨m, hm, ?_, ?_⟩
      · simpa only [otp, ← Function.iterate_add_apply f, hstep1] using hne
      · rw [hcol, otp, otp, ← Function.iterate_add_apply f, hstep1,
          ← Function.iterate_succ_apply' f, hstep2]

/-- Key binding for injective chains: when `f` is injective, any accepted pre-disclosure TESLA
packet authenticated against chain-length bound `n` forces `pkt.interval ≤ n` and forces the
disclosed key `k` to equal `otp f seed n pkt.interval`, so `pkt.tag` verifies under that honest
undisclosed key. -/
theorem tesla_of_injective [DecidableEq H] [DecidableEq T] (f : H → H) (hinj : Function.Injective f)
    (mac : H → M → T) (discloseTime : ℕ → ℕ) (seed : H) {n j arrivalTime : ℕ}
    (pkt : Packet M T) (k : H)
    (hauth : teslaAuthenticate f mac discloseTime j (otp f seed n j) n arrivalTime pkt k = true) :
    arrivalTime < discloseTime pkt.interval ∧ j < pkt.interval ∧ pkt.interval ≤ n ∧
      k = otp f seed n pkt.interval ∧ mac (otp f seed n pkt.interval) pkt.msg = pkt.tag := by
  simp only [teslaAuthenticate, teslaBufferOk, teslaVerifyKey, Bool.and_eq_true,
    decide_eq_true_eq] at hauth
  obtain ⟨⟨htime, hj, hle, hchain⟩, hmac⟩ := hauth
  have hexp : pkt.interval - j + (n - pkt.interval) = n - j := by omega
  have hk : k = otp f seed n pkt.interval := (hinj.iterate (pkt.interval - j)) (by
    rw [otp, ← Function.iterate_add_apply f, hexp]
    exact hchain)
  exact ⟨htime, hj, hle, hk, hk ▸ hmac⟩

/-- Late-packet rejection: any TESLA packet arriving at or after key disclosure fails
authentication regardless of key, chain-length bound, or tag validity. -/
theorem tesla_late_packet_rejected [DecidableEq H] [DecidableEq T] (f : H → H) (mac : H → M → T)
    (discloseTime : ℕ → ℕ) (anchorInterval : ℕ) (anchorVal : H) (limit : ℕ) {arrivalTime : ℕ}
    (pkt : Packet M T) (k : H) (hlate : discloseTime pkt.interval ≤ arrivalTime) :
    teslaAuthenticate f mac discloseTime anchorInterval anchorVal limit arrivalTime pkt k =
      false := by
  refine Bool.eq_false_iff.mpr fun hauth => ?_
  simp only [teslaAuthenticate, teslaBufferOk, Bool.and_eq_true, decide_eq_true_eq] at hauth
  obtain ⟨⟨htime, -⟩, -⟩ := hauth
  exact absurd htime (Nat.not_lt.mpr hlate)

end TESLA

end Cslib.Crypto.Protocols.HashChainAuth
