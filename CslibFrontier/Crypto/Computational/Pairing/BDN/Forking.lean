/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Pairing.BDN
public import CslibFrontier.Languages.Probabilistic.Forking
public import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith

/-!
# BDN multi-signatures: plain public-key typed ROM forking step

This module formalizes a **fixed-group typed random-oracle model (ROM) intermediate step** for
Boneh–Drijvers–Neven (BDN) multi-signature existential unforgeability in the plain public-key
model (without proofs of possession), via Coron's biased-coin programming and the general forking
lemma (`Cslib.OracleComp.le_add_sqrt_fork`), after [BonehDrijversNeven2018].

This module does **not** directly register a `CslibFrontierResults/` endpoint entry:
`forkCoCDHReduction` is the fixed-group typed ROM Coron + forking co-CDH reduction (with optional
exponent law `expLaw`, defaulting to exact uniform on `ZMod q`). Its word-level strict-PPT
certification and asymptotic plain-public-key unforgeability step live in
`CslibFrontier.Crypto.Computational.Pairing.BDN.ForkingSecurity` (`bdnForkCoCDHAdversary`,
`isPPT_bdnForkCoCDHAdversary`, `CoCDH.plainWordEufCma_bdn`).

In `eufCmaGame`, the adversary receives `pk* = α • g₁` and queries three shared oracles:
`Sign(m) = α • H₀(m)`, the message hash `H₀ : {0,1}* → G₀`, and the ordered-list key-aggregation
hash `H₁ : List G₁ → (G₁ → ZMod q)` (giving full `ZMod q` weights `a(pk, L) = H₁(L)(pk)`,
including `0`). The adversary wins when it outputs a key list `L ∋ pk*`, a fresh message
`m* ∉ signed`, and a multi-signature `σ` accepted by `plainMultiVerify` (which enforces `L ≠ []`,
`L.Nodup`, and `multiVerify`; `Wins`).

## Main definitions

* `Cslib.Crypto.BDN.Query`, `Cslib.Crypto.BDN.Spec`, `Cslib.Crypto.BDN.Forgery`,
  `Cslib.Crypto.BDN.Forger`, `Cslib.Crypto.BDN.signCost`, `Cslib.Crypto.BDN.hash₀Cost`,
  `Cslib.Crypto.BDN.hash₁Cost`, `Cslib.Crypto.BDN.Forger.CallBounded`: typed plain-public-key
  BDN forger interface and per-oracle query bounds.
* `Cslib.Crypto.BDN.RunOutput`, `Cslib.Crypto.BDN.GameState`, `Cslib.Crypto.BDN.bdnRun`,
  `Cslib.Crypto.BDN.Wins`, `Cslib.Crypto.BDN.gameHandler`, `Cslib.Crypto.BDN.eufCmaGame`:
  plain-public-key typed ROM EUF-CMA game (`eufCmaGame_eq`).
* `Cslib.Crypto.BDN.ForkEntry`, `Cslib.Crypto.BDN.ForkRaw`, `Cslib.Crypto.BDN.ForkOut`,
  `Cslib.Crypto.BDN.ForkQuery`, `Cslib.Crypto.BDN.ForkSpec`, `Cslib.Crypto.BDN.ForkCoreState`,
  `Cslib.Crypto.BDN.forkCoreStep`, `Cslib.Crypto.BDN.forkFinish`, `Cslib.Crypto.BDN.forkProgram`,
  `Cslib.Crypto.BDN.forkExtract`, `Cslib.Crypto.BDN.forkRawSrc`,
  `Cslib.Crypto.BDN.forkCoCDHReduction`: fixed-group typed ROM Coron + forking co-CDH reduction
  (parameterized by an optional exponent law `expLaw`, certified at the word level in
  `CslibFrontier.Crypto.Computational.Pairing.BDN.ForkingSecurity`).

## Main results

* `Cslib.Crypto.BDN.succProbability_eufCmaGame_le_coCdh_of_coin`: fixed-group typed ROM Coron +
  forking co-CDH bound for any coin distribution with `(coin true).toReal = a⁻¹` and
  `(Qs : ℝ) + 1 ≤ a`.
* `Cslib.Crypto.BDN.succProbability_eufCmaGame_le_coCdh`: specialization to the exact
  `(Qs + 1)⁻¹` coin, bounding `Game.succProbability (eufCmaGame P d A)` by
  `2.72 * (Qs + 1) * ((Q₁ + 1) / q + √((Q₁ + 1) * ε)) + K / q` with `K = Qs + Q₀ + Q₁ + 2`,
  where `ε` is the co-CDH success probability of `forkCoCDHReduction`.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BonehDrijversNeven2018].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 13.4.1 (Lemma 13.6, p. 543).
-/

public section

namespace Cslib.Crypto.BDN

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-! ### Plain public-key random-oracle game -/

/-- The oracle queries of a plain-public-key BDN forger: `Sign(m)`, `H₀(m)`, and `H₁(L)`. -/
abbrev Query : Type := List Bool ⊕ (List Bool ⊕ List (P.G₁.Carrier d))

/-- Oracle specification for a plain-public-key BDN forger: `Sign(m), H₀(m) ∈ G₀`, and
`H₁(L) : G₁ → ZMod q` (so `a(pk, L) = H₁(L)(pk)`). -/
abbrev Spec : OracleSpec (Query P d) :=
  (fun _ : List Bool => P.G₀.Carrier d) ⊕ₒ
    ((fun _ : List Bool => P.G₀.Carrier d) ⊕ₒ
      (fun _ : List (P.G₁.Carrier d) => P.G₁.Carrier d → ZMod (P.G₀.order d)))

/-- Candidate BDN multi-signature forgery `(pks, msg, sig)`. -/
structure Forgery where
  /-- Co-signer public-key list. -/
  pks : List (P.G₁.Carrier d)
  /-- Forged message. -/
  msg : List Bool
  /-- Candidate multi-signature. -/
  sig : P.G₀.Carrier d

/-- A fixed-group typed ROM plain-public-key BDN forger with explicit coins, calling `Sign`, `H₀`,
and `H₁`, and outputting a `Forgery`. -/
structure Forger where
  /-- The forger's coins. -/
  Coins : Type
  /-- Distribution over the forger's coins. -/
  coins : PMF Coins
  /-- Forging oracle computation. -/
  forge : P.G₁.Carrier d → Coins → OracleComp (Spec P d) (Forgery P d)

variable {P d}

/-- Cost of a signing query. -/
@[expose] def signCost : Query P d → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost of an `H₀` query. -/
@[expose] def hash₀Cost : Query P d → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- Cost of an `H₁` query. -/
@[expose] def hash₁Cost : Query P d → ℕ
  | .inr (.inr _) => 1
  | _ => 0

/-- `A` makes at most `Qs` signing, `Q₀` `H₀`, and `Q₁` `H₁` calls on every path. -/
@[expose] def Forger.CallBounded (A : Forger P d) (Qs Q₀ Q₁ : ℕ) : Prop :=
  ∀ pk coins, IsCostBounded signCost (A.forge pk coins) Qs ∧
    IsCostBounded hash₀Cost (A.forge pk coins) Q₀ ∧
    IsCostBounded hash₁Cost (A.forge pk coins) Q₁

variable (P d) in
/-- Output of a forger run followed by the verifier's `H₀(msg)` and `H₁(pks)` calls. -/
structure RunOutput where
  /-- The forger's candidate forgery. -/
  forged : Forgery P d
  /-- Verifier's hash `H₀(forged.msg)`. -/
  msgHash : P.G₀.Carrier d
  /-- Verifier's weight map `H₁(forged.pks)`. -/
  weights : P.G₁.Carrier d → ZMod (P.G₀.order d)

/-- Run the forger, then issue the verifier's `H₀(msg)` and `H₁(pks)` queries. -/
@[expose] def bdnRun (A : Forger P d) (pk : P.G₁.Carrier d) (s : A.Coins) :
    OracleComp (Spec P d) (RunOutput P d) := do
  let forged ← A.forge pk s
  let h ← OracleComp.query (spec := Spec P d) (.inr (.inl forged.msg))
  let w ← OracleComp.query (spec := Spec P d) (.inr (.inr forged.pks))
  return ⟨forged, h, w⟩

/-- Winning condition for challenge key `pk` and signed messages `signed`: `forged.pks` contains
`pk`, `forged.msg` was never signed, and `plainMultiVerify` accepts `(forged.pks, msgHash,
forged.sig)` under weights `weights` (enforcing `forged.pks ≠ []`, `forged.pks.Nodup`, and
`multiVerify`). -/
@[expose] def Wins (pk : P.G₁.Carrier d) (out : RunOutput P d) (signed : List (List Bool)) :
    Prop :=
  pk ∈ out.forged.pks ∧ out.forged.msg ∉ signed ∧
    plainMultiVerify (P.pair d) (P.G₁.generator d) (fun pk' _ => out.weights pk')
      out.forged.pks out.msgHash out.forged.sig

instance (pk : P.G₁.Carrier d) (out : RunOutput P d) (signed : List (List Bool)) :
    Decidable (Wins pk out signed) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable (P d) in
/-- State of the plain-public-key BDN ROM game: `H₀` table, `H₁` table, and signed-message log. -/
structure GameState where
  /-- Cached `H₀` answers. -/
  tab₀ : List (List Bool × P.G₀.Carrier d)
  /-- Cached `H₁` answers. -/
  tab₁ : List (List (P.G₁.Carrier d) × (P.G₁.Carrier d → ZMod (P.G₀.order d)))
  /-- Messages queried to `Sign`. -/
  signed : List (List Bool)

section Game

variable [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)]

/-- Answer `Sign`, `H₀`, and `H₁` under secret key `α` via shared lazy uniform random oracles. -/
@[expose] noncomputable def gameHandler (α : ZMod (P.G₀.order d)) :
    (q : Query P d) → StateT (GameState P d) PMF (Spec P d q)
  | .inl m => fun s => do
    let h ← (ROMSignature.oracle (P.G₀.Carrier d) m).run s.tab₀
    return (α • h.1, ⟨h.2, s.tab₁, m :: s.signed⟩)
  | .inr (.inl m) => fun s => do
    let h ← (ROMSignature.oracle (P.G₀.Carrier d) m).run s.tab₀
    return (h.1, ⟨h.2, s.tab₁, s.signed⟩)
  | .inr (.inr L) => fun s => do
    let w ← (ROMSignature.oracle (P.G₁.Carrier d → ZMod (P.G₀.order d)) L).run s.tab₁
    return (w.1, ⟨s.tab₀, w.2, s.signed⟩)

variable (P d) in
/-- Plain-public-key fixed-group typed ROM BDN EUF-CMA game (intermediate model step after
[BonehDrijversNeven2018]): draws `α`, gives `pk* = α • g₁` to `A`, answers calls via
`gameHandler α`, evaluates `H₀(msg)` and `H₁(pks)`, and checks `Wins`. No proofs of possession
are required. -/
noncomputable def eufCmaGame (A : Forger P d) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let s ← A.coins
  let ⟨out, st⟩ ← (interpret (gameHandler α) (bdnRun A (α • P.G₁.generator d) s)).run ⟨[], [], []⟩
  return decide (Wins (α • P.G₁.generator d) out st.signed)

variable (P d) in
/-- Specification equation for `eufCmaGame`. -/
theorem eufCmaGame_eq (A : Forger P d) :
    eufCmaGame P d A = do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let s ← A.coins
      let ⟨out, st⟩ ←
        (interpret (gameHandler α) (bdnRun A (α • P.G₁.generator d) s)).run ⟨[], [], []⟩
      return decide (Wins (α • P.G₁.generator d) out st.signed) := by
  rfl

end Game

/-! ### Coron + forking simulator and reduction -/

private abbrev Scalar (P : PairingGroupFamily) (d : P.G₀.Desc) : Type := ZMod (P.G₀.order d)
private abbrev Wt (P : PairingGroupFamily) (d : P.G₀.Desc) : Type := P.G₁.Carrier d → Scalar P d

/-- One programmed Coron random-oracle tape entry used by `forkCoreStep`. -/
structure ForkEntry (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Programmed `H₀` digest in `G₀`. -/
  hash : P.G₀.Carrier d
  /-- Programmed signature in `G₀` (`0` when `marked = true`). -/
  sig : P.G₀.Carrier d
  /-- Coron coin bit (`true` embeds the challenge `v₀`). -/
  marked : Bool
  /-- Presampled key-aggregation weight map `G₁ → ZMod q`. -/
  weights : P.G₁.Carrier d → ZMod (P.G₀.order d)
  /-- Exponent used to program `hash` and `sig`. -/
  exp : ZMod (P.G₀.order d)

/-- Raw presampled randomness for one query step of `forkCoCDHReduction`. -/
structure ForkRaw (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Coron biased coin bit. -/
  coin : Bool
  /-- Coron masking exponent in `ZMod q`. -/
  exp : ZMod (P.G₀.order d)
  /-- Key-aggregation weight map `G₁ → ZMod q`. -/
  weights : P.G₁.Carrier d → ZMod (P.G₀.order d)

/-- Output tuple recorded by one pass of `forkProgram` upon a valid forgery. -/
structure ForkOut (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Challenge public-key aggregation weight `H₁(L)(pk*)`. -/
  pkWeight : ZMod (P.G₀.order d)
  /-- Coron exponent `r` such that `H₀(m*) = r • v₀`. -/
  exp : ZMod (P.G₀.order d)
  /-- Forged multi-signature `σ`. -/
  sig : P.G₀.Carrier d

/-- Query type of the forking oracle in `forkProgram`: a public-key list and its base weights. -/
abbrev ForkQuery (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  List (P.G₁.Carrier d) × (P.G₁.Carrier d → ZMod (P.G₀.order d))

/-- Oracle specification of the forking oracle in `forkProgram`, returning the challenge key's
weight in `ZMod q`. -/
abbrev ForkSpec (P : PairingGroupFamily) (d : P.G₀.Desc) :
    OracleSpec (ForkQuery P d) :=
  fun _ => ZMod (P.G₀.order d)

/-- Mutable state threaded through `forkCoreStep`. -/
structure ForkCoreState (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Memoized `H₀` / `Sign` entries with their tape-step index. -/
  tab₀ : List (List Bool × (ForkEntry P d × ℕ))
  /-- Memoized `H₁` weight maps keyed by public-key list. -/
  tab₁ : List (List (P.G₁.Carrier d) × (P.G₁.Carrier d → ZMod (P.G₀.order d)))
  /-- Forking-query index assigned to each `H₁` query list containing `pk*`. -/
  log : List (List (P.G₁.Carrier d) × ℕ)
  /-- Messages queried to `Sign`. -/
  signed : List (List Bool)
  /-- Whether a signing query hit a `marked = true` entry. -/
  aborted : Bool
  /-- Number of `Spec` queries processed so far (tape cursor). -/
  count : ℕ
  /-- Number of `ForkSpec` queries issued so far. -/
  nq : ℕ

/-- Initial empty `ForkCoreState`. -/
@[expose] def ForkCoreState.init : ForkCoreState P d := ⟨[], [], [], [], false, 0, 0⟩

/-- Default fallback `ForkEntry` used if the presampled tape is exhausted. -/
@[expose] def forkDefaultEntry : ForkEntry P d := ⟨0, 0, false, 0, 0⟩

/-- Look up message `m` in `st.tab₀`, falling back to `(v, st.count)`. -/
@[expose] def forkEntryOf (st : ForkCoreState P d) (m : List Bool) (v : ForkEntry P d) :
    ForkEntry P d × ℕ :=
  (st.tab₀.lookup m).getD (v, st.count)

/-- Insert `(m, (v, st.count))` into `st.tab₀` if `m` is not already cached. -/
@[expose] def forkInsert₀ (st : ForkCoreState P d) (m : List Bool) (v : ForkEntry P d) :
    List (List Bool × (ForkEntry P d × ℕ)) :=
  match st.tab₀.lookup m with
  | some _ => st.tab₀
  | none => (m, (v, st.count)) :: st.tab₀

/-- One step of the Coron + forking oracle simulation in `forkProgram`. -/
@[expose] def forkCoreStep (pk : P.G₁.Carrier d) (v : ForkEntry P d) :
    (q : Query P d) → StateT (ForkCoreState P d) (OracleComp (ForkSpec P d)) (Spec P d q)
  | .inl m => fun st =>
    pure ((forkEntryOf st m v).1.sig, ⟨forkInsert₀ st m v, st.tab₁, st.log, m :: st.signed,
      st.aborted || (forkEntryOf st m v).1.marked, st.count + 1, st.nq⟩)
  | .inr (.inl m) => fun st =>
    pure ((forkEntryOf st m v).1.hash,
      ⟨forkInsert₀ st m v, st.tab₁, st.log, st.signed, st.aborted, st.count + 1, st.nq⟩)
  | .inr (.inr L) => fun st =>
    match st.tab₁.lookup L with
    | some w => pure (w, ⟨st.tab₀, st.tab₁, st.log, st.signed, st.aborted, st.count + 1, st.nq⟩)
    | none =>
      if pk ∈ L then
        (fun a => (Function.update v.weights pk a,
          ⟨st.tab₀, (L, Function.update v.weights pk a) :: st.tab₁, (L, st.nq) :: st.log,
            st.signed, st.aborted, st.count + 1, st.nq + 1⟩)) <$>
          OracleComp.query (spec := ForkSpec P d) (L, v.weights)
      else
        pure (v.weights, ⟨st.tab₀, (L, v.weights) :: st.tab₁, st.log, st.signed, st.aborted,
          st.count + 1, st.nq⟩)

/-- Execute `prog` against `forkCoreStep` consuming entries from `tape`. -/
@[expose] def forkCoreRun {α : Type} (pk : P.G₁.Carrier d) (tape : List (ForkEntry P d))
    (prog : OracleComp (Spec P d) α) :
    OracleComp (ForkSpec P d) (α × ForkCoreState P d × List (ForkEntry P d)) :=
  (interpret (withSampleList forkDefaultEntry (forkCoreStep pk)) prog).run
    (ForkCoreState.init, tape)

/-- Coron hash programming map: `r • v₀` when `c = true`, and `r • g₀` when `c = false`. -/
@[expose] def forkCoronH (v₀ : P.G₀.Carrier d) (c : Bool) (r : ZMod (P.G₀.order d)) :
    P.G₀.Carrier d :=
  if c then r • v₀ else r • P.G₀.generator d

/-- Build a programmed `ForkEntry` from a raw sample `x` and co-CDH challenge `(u₀, v₀)`. -/
@[expose] def forkProgEntry (u₀ v₀ : P.G₀.Carrier d) (x : ForkRaw P d) : ForkEntry P d :=
  ⟨forkCoronH v₀ x.coin x.exp, if x.coin then 0 else x.exp • u₀, x.coin, x.weights, x.exp⟩

private def idealEntry (α : Scalar P d) (h : P.G₀.Carrier d) (w : Wt P d) : ForkEntry P d :=
  ⟨h, α • h, false, w, 0⟩

/-- Post-processing of one `forkCoreRun` pass: returns `(some j, ⟨w(pk*), r, σ⟩)` when the
forger won without aborting and `H₀(m*) = r • v₀` with `r ≠ 0`, otherwise `(none, ⟨0, 0, 0⟩)`. -/
@[expose] def forkFinish (pk : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (res : RunOutput P d × ForkCoreState P d) : Option ℕ × ForkOut P d :=
  match res.2.tab₀.lookup res.1.forged.msg, res.2.log.lookup res.1.forged.pks with
  | some (e, _), some j =>
    if Wins pk res.1 res.2.signed ∧ res.2.aborted = false ∧ e.hash = e.exp • v₀ ∧ e.exp ≠ 0 then
      (some j, ⟨res.1.weights pk, e.exp, res.1.forged.sig⟩)
    else (none, ⟨0, 0, 0⟩)
  | _, _ => (none, ⟨0, 0, 0⟩)

/-- Single-pass forking oracle program fed to `forkingAlgorithm` inside `forkCoCDHReduction`. -/
@[expose] def forkProgram (A : Forger P d) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) {K : ℕ} (s : A.Coins × (Fin K → ForkRaw P d)) :
    OracleComp (ForkSpec P d) (Option ℕ × ForkOut P d) :=
  (fun ⟨out, st, _⟩ => forkFinish u₁ v₀ (out, st)) <$>
    forkCoreRun u₁ (List.ofFn fun t => forkProgEntry u₀ v₀ (s.2 t)) (bdnRun A u₁ s.1)

/-- Extract `(α * β) • g₀` from two forked `ForkOut` outputs. -/
@[expose] def forkExtract (o o' : ForkOut P d) : P.G₀.Carrier d :=
  (o.pkWeight - o'.pkWeight)⁻¹ • (o.exp⁻¹ • o.sig - o'.exp⁻¹ • o'.sig)

/-- Single-step randomness distribution for `forkCoCDHReduction`: draws a Coron coin from `coin`,
an exponent from `expLaw`, and independent per-key weights from `expLaw` (defaulting to exact
uniform on `ZMod q`). -/
@[expose] noncomputable def forkRawSrc (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₁.Carrier d)] (coin : PMF Bool)
    (expLaw : PMF (ZMod (P.G₀.order d)) := PMF.uniformOfFintype (ZMod (P.G₀.order d))) :
    PMF (ForkRaw P d) :=
  coin.bind fun c => expLaw.bind fun r =>
    (PMF.pi (fun _ : P.G₁.Carrier d => expLaw)).map fun w => ⟨c, r, w⟩

/-- Fixed-group typed ROM Coron + forking co-CDH reduction (after [BonehDrijversNeven2018]): on
`(u₀, u₁, v₀) = (α • g₀, α • g₁, β • g₀)`, outputs `0` if `v₀ = 0`; otherwise draws `K` raw
entries from `forkRawSrc` and two `Q`-length answer vectors from `expLaw` (defaulting to exact
uniform on `ZMod q`), runs `Forking.onTapes` on `forkProgram`, and extracts `(α * β) • g₀` via
`forkExtract`. Certified at the word level in
`CslibFrontier.Crypto.Computational.Pairing.BDN.ForkingSecurity`. -/
@[expose] noncomputable def forkCoCDHReduction [Fintype (P.G₁.Carrier d)] (A : Forger P d) (K Q : ℕ)
    (coin : PMF Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (expLaw : PMF (ZMod (P.G₀.order d)) := PMF.uniformOfFintype (ZMod (P.G₀.order d))) :
    PMF (P.G₀.Carrier d) :=
  if v₀ = 0 then PMF.pure 0 else
    ((A.coins.bind fun s => (PMF.iid (forkRawSrc P d coin expLaw) K).map fun x => (s, x)).bind
      fun s => (PMF.iid expLaw Q).bind fun h => (PMF.iid expLaw Q).map fun h' =>
        Forking.onTapes (forkingAlgorithm (H := ZMod (P.G₀.order d)) 0 Q (forkProgram A u₀ u₁ v₀))
          s h h').map fun r =>
      match r with
      | some (_, ⟨⟨_, o₁⟩, _⟩, ⟨⟨_, o₂⟩, _⟩) => forkExtract o₁ o₂
      | none => 0

private theorem forkCoCDHReduction_uniform_eq [Fintype (P.G₁.Carrier d)] (A : Forger P d)
    (K Q : ℕ) (coin : PMF Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) :
    forkCoCDHReduction A K Q coin u₀ u₁ v₀ =
      if v₀ = 0 then PMF.pure 0 else
        (Forking.fork (H := Scalar P d)
          (A.coins.bind fun s => (PMF.iid (forkRawSrc P d coin) K).map fun x => (s, x))
          (forkingAlgorithm (H := Scalar P d) 0 Q (forkProgram A u₀ u₁ v₀))).map fun r =>
            match r with
            | some (_, ⟨⟨_, o₁⟩, _⟩, ⟨⟨_, o₂⟩, _⟩) => forkExtract o₁ o₂
            | none => 0 := by
  have hiid : PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q =
      PMF.uniformOfFintype (Fin Q → ZMod (P.G₀.order d)) :=
    Cslib.Probability.PMF.iid_uniformOfFintype Q
  simp only [forkCoCDHReduction, Forking.fork, hiid, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  rfl

/-! ### Query bounds and deterministic run invariants -/

private abbrev hdl (pk : P.G₁.Carrier d) :
    (q : Query P d) → StateT (ForkCoreState P d × List (ForkEntry P d)) (OracleComp (ForkSpec P d))
      (Spec P d q) :=
  withSampleList forkDefaultEntry (forkCoreStep pk)

private abbrev runAns {β : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (Spec P d) β)
    (s : ForkCoreState P d × List (ForkEntry P d)) (ans : List (Scalar P d)) :
    (β × ForkCoreState P d × List (ForkEntry P d)) × List (ForkQuery P d) :=
  runWithAnswers (0 : Scalar P d) ((interpret (hdl pk) prog).run s) ans

private theorem isCostBounded_coreStep (pk : P.G₁.Carrier d) (q : Query P d)
    (s : ForkCoreState P d × List (ForkEntry P d)) :
    IsCostBounded (fun _ => 1) ((hdl pk q).run s) (hash₁Cost q) := by
  rcases q with m | m | L
  · exact .pure _ _
  · exact .pure _ _
  · simp only [hdl, withSampleList, StateT.run, forkCoreStep, hash₁Cost]
    rcases s.1.tab₁.lookup L with _ | w
    · dsimp only
      split_ifs
      · simp only [Functor.map_map, isCostBounded_map_iff]
        exact (IsCostBounded.query _).mono le_rfl
      · exact .pure _ _
    · exact .pure _ _

private theorem bdnRun_bounds {A : Forger P d} {Qs Q₀ Q₁ : ℕ} (hA : A.CallBounded Qs Q₀ Q₁)
    (pk : P.G₁.Carrier d) (c : A.Coins) :
    (bdnRun A pk c).IsQueryBounded (Qs + Q₀ + Q₁ + 2) ∧
      IsCostBounded signCost (bdnRun A pk c) Qs ∧
      IsCostBounded hash₁Cost (bdnRun A pk c) (Q₁ + 1) := by
  have htot : (A.forge pk c).IsQueryBounded (Qs + Q₀ + Q₁) :=
    (((hA pk c).1.add (hA pk c).2.1).add (hA pk c).2.2).of_le fun q => by
      rcases q with _ | _ | _ <;> simp [signCost, hash₀Cost, hash₁Cost]
  have hfin : ∀ (cost : Query P d → ℕ) (k : ℕ),
      (∀ forged : Forgery P d, cost (.inr (.inl forged.msg)) + cost (.inr (.inr forged.pks)) ≤ k) →
      ∀ forged : Forgery P d, IsCostBounded cost (do
        let h ← OracleComp.query (spec := Spec P d) (.inr (.inl forged.msg))
        let w ← OracleComp.query (spec := Spec P d) (.inr (.inr forged.pks))
        return (⟨forged, h, w⟩ : RunOutput P d)) k := fun cost k hk forged =>
    ((IsCostBounded.query (cost := cost) (spec := Spec P d) (.inr (.inl forged.msg))).bind
      fun _ => (IsCostBounded.query (cost := cost) (spec := Spec P d)
        (.inr (.inr forged.pks))).bind fun _ => IsCostBounded.pure _ 0).mono
      (by have := hk forged; omega)
  exact ⟨(htot.bind (hfin _ 2 fun _ => le_rfl)).mono (by omega),
    ((hA pk c).1.bind (hfin signCost 0 fun _ => by simp [signCost])).mono (by omega),
    (hA pk c).2.2.bind (hfin hash₁Cost 1 fun _ => by simp [hash₁Cost])⟩

private theorem isQueryBounded_forkProgram {A : Forger P d} {Qs Q₀ Q₁ : ℕ}
    (hA : A.CallBounded Qs Q₀ Q₁) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) {K : ℕ} (s : A.Coins × (Fin K → ForkRaw P d)) :
    (forkProgram A u₀ u₁ v₀ s).IsQueryBounded (Q₁ + 1) := by
  simp only [forkProgram, forkCoreRun, IsQueryBounded, isCostBounded_map_iff]
  exact IsCostBounded.run_interpret (fun q s => isCostBounded_coreStep u₁ q s)
    (bdnRun_bounds hA u₁ s.1).2.2 _

private theorem hdl_run (pk : P.G₁.Carrier d) (q : Query P d)
    (s : ForkCoreState P d × List (ForkEntry P d)) :
    (hdl pk q).run s = (fun r => (r.1, r.2, s.2.tail)) <$>
      (forkCoreStep pk (s.2.headD forkDefaultEntry) q).run s.1 := rfl

private theorem runWithAnswers_hdl (pk : P.G₁.Carrier d) (q : Query P d)
    (s : ForkCoreState P d × List (ForkEntry P d)) (ans : List (Scalar P d)) :
    runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans =
      (((runWithAnswers (0 : Scalar P d)
          ((forkCoreStep pk (s.2.headD forkDefaultEntry) q).run s.1) ans).1.1,
        (runWithAnswers (0 : Scalar P d)
          ((forkCoreStep pk (s.2.headD forkDefaultEntry) q).run s.1) ans).1.2, s.2.tail),
        (runWithAnswers (0 : Scalar P d)
          ((forkCoreStep pk (s.2.headD forkDefaultEntry) q).run s.1) ans).2) := by
  rw [hdl_run, runWithAnswers_map]

private def Grows (st st' : ForkCoreState P d) : Prop :=
  (∀ x ∈ st.tab₀, x ∈ st'.tab₀) ∧ (∀ m ∈ st.signed, m ∈ st'.signed)

private theorem mem_insert₀ {st : ForkCoreState P d} {m : List Bool} {v : ForkEntry P d}
    {x : List Bool × (ForkEntry P d × ℕ)} (hx : x ∈ st.tab₀) : x ∈ forkInsert₀ st m v := by
  unfold forkInsert₀
  split <;> simp [hx]

private theorem mem_insert₀_iff {st : ForkCoreState P d} {m : List Bool} {v : ForkEntry P d}
    {x : List Bool × (ForkEntry P d × ℕ)} (hx : x ∈ forkInsert₀ st m v) :
    x ∈ st.tab₀ ∨ x = (m, (v, st.count)) := by
  unfold forkInsert₀ at hx
  split at hx
  · exact Or.inl hx
  · rcases List.mem_cons.mp hx with h | h
    · exact Or.inr h
    · exact Or.inl h

private theorem grows_coreStep (pk : P.G₁.Carrier d) (v : ForkEntry P d) (q : Query P d)
    (st : ForkCoreState P d) (ans : List (Scalar P d)) :
    Grows st (runWithAnswers (0 : Scalar P d) ((forkCoreStep pk v q).run st) ans).1.2 := by
  rcases q with m | m | L
  · exact ⟨fun x hx => mem_insert₀ hx, fun m' hm => List.mem_cons_of_mem _ hm⟩
  · exact ⟨fun x hx => mem_insert₀ hx, fun m' hm => hm⟩
  · simp only [forkCoreStep, StateT.run]
    rcases st.tab₁.lookup L with _ | w
    · dsimp only
      split_ifs
      · rw [runWithAnswers_map_query]; exact ⟨fun x hx => hx, fun m' hm => hm⟩
      · exact ⟨fun x hx => hx, fun m' hm => hm⟩
    · exact ⟨fun x hx => hx, fun m' hm => hm⟩

private theorem grows_runAns {β : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (Spec P d) β)
    (s : ForkCoreState P d × List (ForkEntry P d)) (ans : List (Scalar P d)) :
    Grows s.1 (runAns pk prog s ans).1.2.1 := by
  have h := runWithAnswers_run_interpret_invariant (0 : Scalar P d) (hdl pk) ans
    (fun s' _ => Grows s.1 s'.1) (fun q s' _ hs' => by
      rw [runWithAnswers_hdl]
      exact ⟨fun x hx => (grows_coreStep pk _ q s'.1 _).1 x (hs'.1 x hx),
        fun m hm => (grows_coreStep pk _ q s'.1 _).2 m (hs'.2 m hm)⟩)
    prog s [] ⟨fun x hx => hx, fun m hm => hm⟩
  simpa using h

/-! ### Agreement until abort between programmed and ideal tapes -/

private def ERel (e e' : ForkEntry P d) : Prop :=
  e.hash = e'.hash ∧ e.weights = e'.weights ∧ (e.marked = false → e.sig = e'.sig) ∧
    e'.marked = false

private def RowRel (tP : List (ForkEntry P d)) (a b : List Bool × (ForkEntry P d × ℕ)) : Prop :=
  a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ ERel a.2.1 b.2.1 ∧ a.2.1 = tP.getD a.2.2 forkDefaultEntry

private def Agree (tP : List (ForkEntry P d))
    (sP sI : ForkCoreState P d × List (ForkEntry P d)) : Prop :=
  sP.2 = tP.drop sP.1.count ∧ List.Forall₂ ERel sP.2 sI.2 ∧
  sP.1.tab₁ = sI.1.tab₁ ∧ sP.1.log = sI.1.log ∧ sP.1.signed = sI.1.signed ∧
  sP.1.count = sI.1.count ∧ sP.1.nq = sI.1.nq ∧ sP.1.aborted = false ∧
  List.Forall₂ (RowRel tP) sP.1.tab₀ sI.1.tab₀

private def AbortWitness (tP : List (ForkEntry P d)) (st : ForkCoreState P d) : Prop :=
  ∃ m e i, (m, (e, i)) ∈ st.tab₀ ∧ m ∈ st.signed ∧ (tP.getD i forkDefaultEntry).marked = true

private theorem headD_drop {α : Type} (l : List α) (n : ℕ) (x : α) :
    (l.drop n).headD x = l.getD n x := by
  rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

private theorem lookup_rowRel {tP : List (ForkEntry P d)}
    {l₁ l₂ : List (List Bool × (ForkEntry P d × ℕ))}
    (h : List.Forall₂ (RowRel tP) l₁ l₂) (m : List Bool) :
    Option.Rel (fun a b => a.2 = b.2 ∧ ERel a.1 b.1 ∧ a.1 = tP.getD a.2 forkDefaultEntry)
      (l₁.lookup m) (l₂.lookup m) := by
  induction h with
  | nil => exact Option.Rel.none
  | @cons a b l₁ l₂ hab _ ih =>
    rcases a with ⟨ka, va⟩
    rcases b with ⟨kb, vb⟩
    obtain ⟨h1, h2, h3, h4⟩ := hab
    dsimp only at h1 h2 h3 h4
    subst h1
    simp only [List.lookup_cons]
    split
    · exact Option.Rel.some ⟨h2, h3, h4⟩
    · exact ih

private theorem headD_rel {l₁ l₂ : List (ForkEntry P d)} (h : List.Forall₂ ERel l₁ l₂) :
    ERel (l₁.headD forkDefaultEntry) (l₂.headD forkDefaultEntry) := by
  cases h with
  | nil => exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | cons hab _ => exact hab

private theorem entryOf_agree {tP : List (ForkEntry P d)}
    {sP sI : ForkCoreState P d × List (ForkEntry P d)} (h : Agree tP sP sI) (m : List Bool) :
    (forkEntryOf sP.1 m (sP.2.headD forkDefaultEntry)).2 =
      (forkEntryOf sI.1 m (sI.2.headD forkDefaultEntry)).2 ∧
    ERel (forkEntryOf sP.1 m (sP.2.headD forkDefaultEntry)).1
      (forkEntryOf sI.1 m (sI.2.headD forkDefaultEntry)).1 ∧
    (forkEntryOf sP.1 m (sP.2.headD forkDefaultEntry)).1 =
      tP.getD (forkEntryOf sP.1 m (sP.2.headD forkDefaultEntry)).2 forkDefaultEntry ∧
    List.Forall₂ (RowRel tP) (forkInsert₀ sP.1 m (sP.2.headD forkDefaultEntry))
      (forkInsert₀ sI.1 m (sI.2.headD forkDefaultEntry)) ∧
    (m, forkEntryOf sI.1 m (sI.2.headD forkDefaultEntry)) ∈
      forkInsert₀ sI.1 m (sI.2.headD forkDefaultEntry) := by
  obtain ⟨hrem, hF, -, -, -, hc, -, -, hT⟩ := h
  have hhd := headD_rel hF
  have htape : sP.2.headD forkDefaultEntry = tP.getD sP.1.count forkDefaultEntry := by
    rw [hrem, headD_drop]
  have hr := lookup_rowRel hT m
  unfold forkEntryOf forkInsert₀
  revert hr
  cases h₁ : sP.1.tab₀.lookup m <;> cases h₂ : sI.1.tab₀.lookup m <;> intro hr
  · simp only [Option.getD_none]
    exact ⟨hc, hhd, htape, List.Forall₂.cons ⟨rfl, hc, hhd, htape⟩ hT, List.mem_cons_self⟩
  · cases hr
  · cases hr
  · rename_i a b
    have hab : a.2 = b.2 ∧ ERel a.1 b.1 ∧ a.1 = tP.getD a.2 forkDefaultEntry := by
      cases hr
      assumption
    simp only [Option.getD_some]
    exact ⟨hab.1, hab.2.1, hab.2.2, hT, List.mem_of_lookup_eq_some h₂⟩

private theorem abortWitness_grows {tP : List (ForkEntry P d)} {st st' : ForkCoreState P d}
    (hg : Grows st st') (h : AbortWitness tP st) : AbortWitness tP st' := by
  obtain ⟨m, e, i, h1, h2, h3⟩ := h
  exact ⟨m, e, i, hg.1 _ h1, hg.2 _ h2, h3⟩

private theorem step_agree (pk : P.G₁.Carrier d) {tP : List (ForkEntry P d)} (q : Query P d)
    {sP sI : ForkCoreState P d × List (ForkEntry P d)} (h : Agree tP sP sI)
    (ans : List (Scalar P d)) :
    ((runWithAnswers (0 : Scalar P d) ((hdl pk q).run sP) ans).1.1 =
        (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).1.1 ∧
      (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sP) ans).2 =
        (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).2 ∧
      Agree tP (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sP) ans).1.2
        (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).1.2) ∨
    AbortWitness tP (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).1.2.1 := by
  have hA := h
  obtain ⟨hrem, hF, h1, h2, h3, h4, h5, h6, hT⟩ := h
  have hhd := headD_rel hF
  have htail : sP.2.tail = tP.drop (sP.1.count + 1) := by rw [hrem, List.tail_drop]
  have hFt : List.Forall₂ ERel sP.2.tail sI.2.tail := by simpa using List.forall₂_drop 1 hF
  simp only [runWithAnswers_hdl]
  rcases q with m | m | L
  · obtain ⟨hi, hE, hEt, hins, hmem⟩ := entryOf_agree hA m
    cases hflag : (forkEntryOf sP.1 m (sP.2.headD forkDefaultEntry)).1.marked
    · left
      simp only [forkCoreStep, StateT.run, runWithAnswers_pure]
      refine ⟨hE.2.2.1 hflag, by simp, htail, hFt, h1, h2, by rw [h3], by simp [h4], h5, ?_, hins⟩
      simp only [h6, Bool.false_or]
      exact hflag
    · right
      have key :
          (tP.getD (forkEntryOf sI.1 m (sI.2.headD forkDefaultEntry)).2 forkDefaultEntry).marked =
          true := by rw [← hi, ← hEt, hflag]
      simp only [forkCoreStep, StateT.run, runWithAnswers_pure]
      exact ⟨m, _, _, hmem, List.mem_cons_self, key⟩
  · obtain ⟨_, hE, _, hins, _⟩ := entryOf_agree hA m
    simp only [forkCoreStep, StateT.run, runWithAnswers_pure]
    exact Or.inl ⟨hE.1, by simp, htail, hFt, h1, h2, h3, by simp [h4], h5, h6, hins⟩
  · simp only [forkCoreStep, StateT.run, h1]
    rcases sI.1.tab₁.lookup L with _ | w
    · dsimp only
      split_ifs with hpk
      · simp only [runWithAnswers_map_query, hhd.2.1]
        exact Or.inl ⟨by simp, by simp, htail, hFt, rfl, by simp [h2, h5], h3,
          by simp [h4], by simp [h5], h6, hT⟩
      · simp only [runWithAnswers_pure, hhd.2.1]
        exact Or.inl ⟨by simp, by simp, htail, hFt, rfl, h2, h3, by simp [h4], h5, h6, hT⟩
    · simp only [runWithAnswers_pure]
      exact Or.inl ⟨by simp, by simp, htail, hFt, rfl, h2, h3, by simp [h4], h5, h6, hT⟩

private theorem runAns_query_bind {β : Type} (pk : P.G₁.Carrier d) (q : Query P d)
    (cont : Spec P d q → OracleComp (Spec P d) β) (s : ForkCoreState P d × List (ForkEntry P d))
    (ans : List (Scalar P d)) :
    runAns pk (OracleComp.query q >>= cont) s ans =
      ((runAns pk (cont (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.1)
          (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2
          (ans.drop (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).2.length)).1,
        (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).2 ++
          (runAns pk (cont (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.1)
            (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2
            (ans.drop (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).2.length)).2) := by
  simp only [runAns, interpret_bind, interpret_query, StateT.run_bind, runWithAnswers_bind]

private theorem run_agree (pk : P.G₁.Carrier d) {tP : List (ForkEntry P d)} {β : Type}
    (prog : OracleComp (Spec P d) β) :
    ∀ (sP sI : ForkCoreState P d × List (ForkEntry P d)) (ans : List (Scalar P d)), Agree tP sP sI →
      ((runAns pk prog sP ans).1.1 = (runAns pk prog sI ans).1.1 ∧
        (runAns pk prog sP ans).2 = (runAns pk prog sI ans).2 ∧
        Agree tP (runAns pk prog sP ans).1.2 (runAns pk prog sI ans).1.2) ∨
      AbortWitness tP (runAns pk prog sI ans).1.2.1 := by
  induction prog using OracleComp.induction with
  | pure a => intro sP sI ans h; exact Or.inl ⟨rfl, rfl, h⟩
  | query_bind q cont ih =>
    intro sP sI ans h
    rw [PFunctor.FreeM.bind_eq_bind, runAns_query_bind, runAns_query_bind]
    rcases step_agree pk q h ans with ⟨ha, hq, hA⟩ | hw
    · rw [ha, hq]
      rcases ih _ _ _ (ans.drop (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).2.length)
          hA with ⟨h1, h2, h3⟩ | hw
      · exact Or.inl ⟨h1, by rw [h2], h3⟩
      · exact Or.inr hw
    · exact Or.inr (abortWitness_grows (grows_runAns pk _ _ _) hw)

/-! ### Final hash calls, fork log invariant, and extraction -/

private theorem runAns_bind {β γ : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (Spec P d) β)
    (cont : β → OracleComp (Spec P d) γ) (s : ForkCoreState P d × List (ForkEntry P d))
    (ans : List (Scalar P d)) :
    runAns pk (prog >>= cont) s ans =
      ((runAns pk (cont (runAns pk prog s ans).1.1) (runAns pk prog s ans).1.2
          (ans.drop (runAns pk prog s ans).2.length)).1,
        (runAns pk prog s ans).2 ++ (runAns pk (cont (runAns pk prog s ans).1.1)
          (runAns pk prog s ans).1.2 (ans.drop (runAns pk prog s ans).2.length)).2) := by
  simp only [runAns, interpret_bind, StateT.run_bind, runWithAnswers_bind]

private theorem lookup_insert₀ (st : ForkCoreState P d) (m : List Bool) (v : ForkEntry P d) :
    (forkInsert₀ st m v).lookup m = some (forkEntryOf st m v) := by
  unfold forkInsert₀ forkEntryOf
  cases h : st.tab₀.lookup m <;> simp [h]

private theorem step_H₀ (pk : P.G₁.Carrier d) (m : List Bool)
    (s : ForkCoreState P d × List (ForkEntry P d)) (a : List (Scalar P d)) :
    (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inl m))).run s) a).1.2.1.tab₀.lookup m =
      some (forkEntryOf s.1 m (s.2.headD forkDefaultEntry)) ∧
    (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inl m))).run s) a).1.1 =
      (forkEntryOf s.1 m (s.2.headD forkDefaultEntry)).1.hash := by
  rw [runWithAnswers_hdl]
  simp only [forkCoreStep, StateT.run, runWithAnswers_pure]
  exact ⟨lookup_insert₀ _ _ _, by simp⟩

private theorem step_H₁ (pk : P.G₁.Carrier d) (L : List (P.G₁.Carrier d))
    (s : ForkCoreState P d × List (ForkEntry P d)) (a : List (Scalar P d)) :
    (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inr L))).run s) a).1.2.1.tab₀ = s.1.tab₀ ∧
    (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inr L))).run s) a).1.2.1.tab₁.lookup L =
      some (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inr L))).run s) a).1.1 := by
  rw [runWithAnswers_hdl]
  simp only [forkCoreStep, StateT.run]
  split
  · rename_i w hw
    simpa using hw
  · split_ifs <;> simp [runWithAnswers_map_query]

private theorem runAns_bdnRun_final (A : Forger P d) (pk : P.G₁.Carrier d) (c : A.Coins)
    (s : ForkCoreState P d × List (ForkEntry P d)) (ans : List (Scalar P d)) :
    (∃ e i, (runAns pk (bdnRun A pk c) s ans).1.2.1.tab₀.lookup
        (runAns pk (bdnRun A pk c) s ans).1.1.forged.msg = some (e, i) ∧
      e.hash = (runAns pk (bdnRun A pk c) s ans).1.1.msgHash) ∧
    (runAns pk (bdnRun A pk c) s ans).1.2.1.tab₁.lookup
        (runAns pk (bdnRun A pk c) s ans).1.1.forged.pks =
      some (runAns pk (bdnRun A pk c) s ans).1.1.weights := by
  simp only [bdnRun]
  rw [runAns_bind, runAns_query_bind, runAns_query_bind]
  set r₀ := runAns pk (A.forge pk c) s ans
  set a₁ := List.drop r₀.2.length ans
  set x₁ := runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inl r₀.1.1.msg))).run r₀.1.2) a₁
  have h₀ := step_H₀ pk r₀.1.1.msg r₀.1.2 a₁
  have h₁ := step_H₁ pk r₀.1.1.pks x₁.1.2 (List.drop x₁.2.length a₁)
  simp only [runAns, interpret_pure, StateT.run_pure, runWithAnswers_pure]
  exact ⟨⟨_, _, by rw [h₁.1, h₀.1], h₀.2.symm⟩, h₁.2⟩

private def LogInv (pk : P.G₁.Carrier d) (ans : List (Scalar P d))
    (s : ForkCoreState P d × List (ForkEntry P d)) (queries : List (ForkQuery P d)) : Prop :=
  s.1.nq = queries.length ∧
  (∀ L j, s.1.log.lookup L = some j → ∃ w, queries[j]? = some (L, w) ∧
    s.1.tab₁.lookup L = some (Function.update w pk (ans.getD j 0))) ∧
  (∀ L, pk ∈ L → (s.1.tab₁.lookup L).isSome → (s.1.log.lookup L).isSome)

private theorem logInv_step_H₁_new (pk : P.G₁.Carrier d) (ans : List (Scalar P d))
    (L : List (P.G₁.Carrier d)) (s : ForkCoreState P d × List (ForkEntry P d))
    (queries : List (ForkQuery P d)) (h : LogInv pk ans s queries) (hL : s.1.tab₁.lookup L = none) :
    LogInv pk ans (runWithAnswersState (runWithAnswers (0 : Scalar P d)
        ((hdl pk (.inr (.inr L))).run s) (ans.drop queries.length)))
      (queries ++ (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inr L))).run s)
        (ans.drop queries.length)).2) := by
  obtain ⟨hnq, hlog, htab⟩ := h
  have hnot : s.1.log.lookup L = none := by
    cases hj : s.1.log.lookup L with
    | none => rfl
    | some j =>
      obtain ⟨_, -, hw⟩ := hlog L j hj
      rw [hL] at hw
      cases hw
  rw [runWithAnswers_hdl]
  simp only [runWithAnswersState, forkCoreStep, StateT.run, hL]
  split_ifs with hpk
  · simp only [runWithAnswers_map_query]
    refine ⟨by simp [hnq], fun L' j hj => ?_, fun L' hpk' hs' => ?_⟩
    · simp only [List.lookup_cons_eq_ite] at hj ⊢
      by_cases hLL : L' = L
      · subst hLL
        simp only [↓reduceIte, Option.some.injEq] at hj ⊢
        subst hj
        exact ⟨(s.2.headD forkDefaultEntry).weights, by simp [hnq], by rw [headD_drop, hnq]⟩
      · simp only [hLL, ↓reduceIte] at hj ⊢
        obtain ⟨w, hq, hw⟩ := hlog L' j hj
        have hjl : j < queries.length := (List.getElem?_eq_some_iff.mp hq).1
        exact ⟨w, by rw [List.getElem?_append_left hjl, hq], hw⟩
    · simp only [List.lookup_cons_eq_ite] at hs' ⊢
      by_cases hLL : L' = L
      · simp [hLL]
      · simp only [hLL, ↓reduceIte] at hs' ⊢
        exact htab L' hpk' hs'
  · simp only [runWithAnswers_pure, List.append_nil]
    refine ⟨hnq, fun L' j hj => ?_, fun L' hpk' hs' => ?_⟩
    · obtain ⟨w, hq, hw⟩ := hlog L' j hj
      have hLL : L' ≠ L := by
        rintro rfl
        rw [hnot] at hj
        cases hj
      exact ⟨w, hq, by simp only [List.lookup_cons_eq_ite, hLL, ↓reduceIte]; exact hw⟩
    · by_cases hLL : L' = L
      · subst hLL
        exact absurd hpk' hpk
      · simp only [List.lookup_cons_eq_ite, hLL, ↓reduceIte] at hs'
        exact htab L' hpk' hs'

private theorem logInv_step (pk : P.G₁.Carrier d) (ans : List (Scalar P d)) (q : Query P d)
    (s : ForkCoreState P d × List (ForkEntry P d)) (queries : List (ForkQuery P d))
    (h : LogInv pk ans s queries) :
    LogInv pk ans (runWithAnswersState (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s)
        (ans.drop queries.length)))
      (queries ++ (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s)
        (ans.drop queries.length)).2) := by
  rcases q with m | m | L
  · rw [runWithAnswers_hdl]
    simp only [runWithAnswersState, forkCoreStep, StateT.run, runWithAnswers_pure, List.append_nil]
    exact h
  · rw [runWithAnswers_hdl]
    simp only [runWithAnswersState, forkCoreStep, StateT.run, runWithAnswers_pure, List.append_nil]
    exact h
  · cases hL : s.1.tab₁.lookup L with
    | some w =>
      rw [runWithAnswers_hdl]
      simp only [runWithAnswersState, forkCoreStep, StateT.run, hL, runWithAnswers_pure,
        List.append_nil]
      exact h
    | none => exact logInv_step_H₁_new pk ans L s queries h hL

private theorem logInv_runAns {β : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (Spec P d) β)
    (tape : List (ForkEntry P d)) (ans : List (Scalar P d)) :
    LogInv pk ans (runAns pk prog (ForkCoreState.init, tape) ans).1.2
      (runAns pk prog (ForkCoreState.init, tape) ans).2 := by
  have h := runWithAnswers_run_interpret_invariant (0 : Scalar P d) (hdl pk) ans (LogInv pk ans)
    (logInv_step pk ans) prog (ForkCoreState.init, tape) []
    ⟨rfl, fun _ _ hj => by simp [ForkCoreState.init] at hj,
      fun _ _ hs => by simp [ForkCoreState.init] at hs⟩
  simpa using h

private theorem finish_eq_some {pk : P.G₁.Carrier d} {v₀ : P.G₀.Carrier d}
    {res : RunOutput P d × ForkCoreState P d} {j : ℕ} {o : ForkOut P d}
    (h : forkFinish pk v₀ res = (some j, o)) :
    ∃ e i, res.2.tab₀.lookup res.1.forged.msg = some (e, i) ∧
      res.2.log.lookup res.1.forged.pks = some j ∧ Wins pk res.1 res.2.signed ∧
      res.2.aborted = false ∧ e.hash = e.exp • v₀ ∧ e.exp ≠ 0 ∧
      o = ⟨res.1.weights pk, e.exp, res.1.forged.sig⟩ := by
  unfold forkFinish at h
  split at h
  · rename_i e i j' h₀ h₁
    split_ifs at h with hc
    · obtain ⟨hj, rfl⟩ := Prod.mk.inj h
      exact ⟨e, i, h₀, by rw [h₁, Option.some.inj hj], hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, rfl⟩
    · cases (Prod.mk.inj h).1
  · cases h

private theorem runWithAnswers_forkProgram (A : Forger P d) (u₀ : P.G₀.Carrier d)
    (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) {K : ℕ} (s : A.Coins × (Fin K → ForkRaw P d))
    (ans : List (Scalar P d)) :
    runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s) ans =
      (forkFinish u₁ v₀ ((runAns u₁ (bdnRun A u₁ s.1)
          (ForkCoreState.init, List.ofFn fun t => forkProgEntry u₀ v₀ (s.2 t)) ans).1.1,
        (runAns u₁ (bdnRun A u₁ s.1)
          (ForkCoreState.init, List.ofFn fun t => forkProgEntry u₀ v₀ (s.2 t)) ans).1.2.1),
        (runAns u₁ (bdnRun A u₁ s.1)
          (ForkCoreState.init, List.ofFn fun t => forkProgEntry u₀ v₀ (s.2 t)) ans).2) := by
  simp only [forkProgram, forkCoreRun, runWithAnswers_map]

private theorem named_data (A : Forger P d) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) {K : ℕ} (s : A.Coins × (Fin K → ForkRaw P d)) (ans : List (Scalar P d))
    {j : ℕ} (hj : (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s) ans).1.1 = some j) :
    ∃ L w r, ∃ out : RunOutput P d,
      (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s) ans).2[j]? = some (L, w) ∧
      out.forged.pks = L ∧ out.weights = Function.update w u₁ (ans.getD j 0) ∧
      L.Nodup ∧ u₁ ∈ L ∧ r ≠ 0 ∧
      multiVerify (P.pair d) (P.G₁.generator d) (fun pk' _ => out.weights pk') L (r • v₀)
        out.forged.sig ∧
      (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s) ans).1.2 =
        ⟨ans.getD j 0, r, out.forged.sig⟩ := by
  rw [runWithAnswers_forkProgram] at hj ⊢
  set R := runAns u₁ (bdnRun A u₁ s.1)
    (ForkCoreState.init, List.ofFn fun t => forkProgEntry u₀ v₀ (s.2 t)) ans
  have hfin : forkFinish u₁ v₀ (R.1.1, R.1.2.1) = (some j, (forkFinish u₁ v₀ (R.1.1, R.1.2.1)).2) :=
    Prod.ext hj rfl
  obtain ⟨e, i, he, hlog, hwin, -, hev, hr, ho⟩ := finish_eq_some hfin
  obtain ⟨⟨e', i', he', hh⟩, htab⟩ := runAns_bdnRun_final A u₁ s.1
    (ForkCoreState.init, List.ofFn fun t => forkProgEntry u₀ v₀ (s.2 t)) ans
  obtain ⟨-, hlogI, -⟩ := logInv_runAns u₁ (bdnRun A u₁ s.1)
    (List.ofFn fun t => forkProgEntry u₀ v₀ (s.2 t)) ans
  obtain ⟨w, hq, hw⟩ := hlogI _ _ hlog
  rw [he] at he'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he')
  rw [htab] at hw
  obtain ⟨hm, -, -, hn, hv⟩ := hwin
  refine ⟨_, w, e.exp, R.1.1, hq, rfl, Option.some.inj hw, hn, hm, hr, ?_, ?_⟩
  · rw [← hev, hh]; exact hv
  · rw [ho, Option.some.inj hw]; simp

private theorem forkExtract_eq_of_mem_support_fork (A : Forger P d) (α β : Scalar P d) {K Q : ℕ}
    {first : PMF (A.Coins × (Fin K → ForkRaw P d))} {j : Fin Q}
    {out out' : (Option ℕ × ForkOut P d) × List (ForkQuery P d)}
    (hfork : some (j, out, out') ∈ (Forking.fork first (forkingAlgorithm (H := Scalar P d) 0 Q
      (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d)
        (β • P.G₀.generator d)))).support) :
    forkExtract out.1.2 out'.1.2 = (α * β) • P.G₀.generator d := by
  obtain ⟨s, -, h, h', -, hne, rfl, rfl, hpos, hpos', -, query, hq, hq'⟩ := mem_support_fork hfork
  obtain ⟨L, w, r, o, hqL, ho1, ho2, hn, hm, hr, hv, hout⟩ := named_data A _ _ _ s _ hpos
  obtain ⟨L', w', r', o', hqL', ho1', ho2', -, -, hr', hv', hout'⟩ := named_data A _ _ _ s _ hpos'
  rw [hq] at hqL
  rw [hq'] at hqL'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Option.some.inj hqL).symm.trans (Option.some.inj hqL'))
  rw [hout, hout']
  simp only [List.getD_ofFn] at ho2 ho2'
  have key := forkExtract_coCdh P d
    (a₁ := fun x _ => o.weights x) (a₂ := fun x _ => o'.weights x) (L := L) (α := α) (β := β)
    (r₁ := r) (r₂ := r') (σ₁ := o.forged.sig) (σ₂ := o'.forged.sig) hn hm
    (fun x _ hx => by simp only [ho2, ho2', Function.update_of_ne hx])
    (by simpa [ho2, ho2'] using hne) hr hr' (by simpa [smul_smul] using hv)
    (by simpa [smul_smul] using hv')
  simpa [forkExtract, ho2, ho2'] using key

/-! ### Forking bound against the co-CDH experiment -/

private def progS (A : Forger P d) {K : ℕ}
    (s : Scalar P d × Scalar P d × A.Coins × (Fin K → ForkRaw P d)) :
    OracleComp (ForkSpec P d) (Option ℕ × ForkOut P d) :=
  if s.2.1 = 0 then
    (fun _ => (some 0, ⟨0, 0, 0⟩)) <$> OracleComp.query (spec := ForkSpec P d) ([], 0)
  else
    forkProgram A (s.1 • P.G₀.generator d) (s.1 • P.G₁.generator d)
      (s.2.1 • P.G₀.generator d) (s.2.2.1, s.2.2.2)

private noncomputable def firstIn (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₁.Carrier d)] (A : Forger P d) (K : ℕ) (coin : PMF Bool) :
    PMF (A.Coins × (Fin K → ForkRaw P d)) :=
  A.coins.bind fun c => (PMF.iid (forkRawSrc P d coin) K).map fun x => (c, x)

private noncomputable def firstS (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₁.Carrier d)] (A : Forger P d) (K : ℕ) (coin : PMF Bool) :
    PMF (Scalar P d × Scalar P d × A.Coins × (Fin K → ForkRaw P d)) :=
  (PMF.uniformOfFintype (Scalar P d)).bind fun α => (PMF.uniformOfFintype (Scalar P d)).bind
    fun β => (firstIn P d A K coin).map fun cx => (α, β, cx.1, cx.2)

private noncomputable def bdnCoCdhGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₁.Carrier d)] (A : Forger P d) (K Q : ℕ) (coin : PMF Bool) : Game := do
  let α ← PMF.uniformOfFintype (Scalar P d)
  let β ← PMF.uniformOfFintype (Scalar P d)
  let z ← forkCoCDHReduction A K Q coin (α • P.G₀.generator d) (α • P.G₁.generator d)
    (β • P.G₀.generator d)
  return decide (z = (α * β) • P.G₀.generator d)

private theorem fork_le_bdnCoCdhGame [Fintype (P.G₁.Carrier d)] (A : Forger P d) (K Q : ℕ)
    (coin : PMF Bool) :
    (Forking.fork (firstS P d A K coin) (forkingAlgorithm (H := Scalar P d) 0 Q
      (progS A))).map Option.isSome true ≤ bdnCoCdhGame P d A K Q coin true := by
  have hfs : Forking.fork (firstS P d A K coin) (forkingAlgorithm (H := Scalar P d) 0 Q
      (progS A)) = (PMF.uniformOfFintype (Scalar P d)).bind fun α =>
        (PMF.uniformOfFintype (Scalar P d)).bind fun β =>
          Forking.fork (firstIn P d A K coin) (forkingAlgorithm (H := Scalar P d) 0 Q
            fun cx => progS A (α, β, cx.1, cx.2)) := by
    simp only [Forking.fork, firstS, pmf_norm]
    rfl
  rw [hfs]
  simp only [bdnCoCdhGame, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.map_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun α _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun β _ => ?_
  by_cases hβ : β = 0
  · subst hβ
    refine le_trans (PMF.coe_le_one _ true) (le_of_eq ?_)
    simp [forkCoCDHReduction]
  · have hv : β • P.G₀.generator d ≠ 0 := fun h0 =>
      hβ (P.G₀.smul_generator_injective d (h0.trans (zero_smul _ _).symm))
    have hprog : (fun cx : A.Coins × (Fin K → ForkRaw P d) => progS A (α, β, cx.1, cx.2)) =
        forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) :=
      funext fun cx => by simp [progS, hβ]
    rw [hprog]
    simp only [forkCoCDHReduction_uniform_eq, hv, ↓reduceIte, PMF.bind_map, Function.comp_def]
    rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun r hr => ?_
    rcases r with _ | ⟨j, out, out'⟩
    · simp
    · have := forkExtract_eq_of_mem_support_fork A α β (first := firstIn P d A K coin) hr
      simp [this]

/-! ### Ideal simulation equals the EUF-CMA game -/

private noncomputable def unifPair (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] : PMF (P.G₀.Carrier d × Wt P d) :=
  (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun h =>
    (PMF.uniformOfFintype (Wt P d)).map fun w => (h, w)

private def idealTape (α : Scalar P d) {K : ℕ} (hw : Fin K → P.G₀.Carrier d × Wt P d) :
    List (ForkEntry P d) :=
  List.ofFn fun t => idealEntry α (hw t).1 (hw t).2

private noncomputable abbrev cu : (q : ForkQuery P d) → StateT ℕ PMF (ForkSpec P d q) :=
  countingUniform (Query := ForkQuery P d) (H := Scalar P d)

private noncomputable def countStep (pk : P.G₁.Carrier d) (v : ForkEntry P d) (q : Query P d) :
    StateT (ForkCoreState P d × ℕ) PMF (Spec P d q) := fun s =>
  (fun r : (Spec P d q × ForkCoreState P d) × ℕ => (r.1.1, (r.1.2, r.2))) <$>
    (interpret cu (forkCoreStep pk v q s.1)).run s.2

private theorem countingUniform_run_hdl {β : Type} (pk : P.G₁.Carrier d)
    (prog : OracleComp (Spec P d) β) (st : ForkCoreState P d) (tape : List (ForkEntry P d)) :
    (interpret cu ((interpret (hdl pk) prog).run (st, tape))).run 0 =
      ((interpret (withSampleList forkDefaultEntry (countStep pk)) prog).run ((st, 0), tape)).map
        fun r => ((r.1, (r.2.1.1, r.2.2)), r.2.1.2) := by
  rw [run_interpret_run_interpret]
  have h := run_interpret_map_state
    (fun q (state : (ForkCoreState P d × List (ForkEntry P d)) × ℕ) =>
      (fun x : (Spec P d q × ForkCoreState P d × List (ForkEntry P d)) × ℕ =>
        (x.1.1, x.1.2, x.2)) <$> (interpret cu ((hdl pk q).run state.1)).run state.2)
    (withSampleList forkDefaultEntry (countStep pk))
    (fun s => ((s.1.1, s.2), s.1.2)) (fun q s => by
      rcases s with ⟨⟨st, t⟩, n⟩
      simp only [hdl_run, withSampleList, countStep, interpret_map, StateT.run_map,
        PMF.monad_map_eq_map, PMF.map_comp]
      rfl) prog ((st, tape), 0)
  rw [show ((st, 0), tape) = (fun s : (ForkCoreState P d × List (ForkEntry P d)) × ℕ =>
    ((s.1.1, s.2), s.1.2)) ((st, tape), 0) from rfl, ← h, PMF.map_comp, PMF.monad_map_eq_map]
  rfl

private def represent (s : ForkCoreState P d × ℕ) : GameState P d :=
  ⟨s.1.tab₀.map fun x => (x.1, x.2.1.hash), s.1.tab₁, s.1.signed⟩

private def IdealRows (α : Scalar P d) (s : ForkCoreState P d × ℕ) : Prop :=
  ∀ x ∈ s.1.tab₀, x.2.1.sig = α • x.2.1.hash

private theorem lookup_represent (s : ForkCoreState P d × ℕ) (m : List Bool) :
    @List.lookup _ _ instBEqOfDecidableEq m (represent s).tab₀ =
      (s.1.tab₀.lookup m).map fun p => p.1.hash := by
  rw [List.lookup_beq_congr instBEqOfDecidableEq _]
  exact List.lookup_map_snd s.1.tab₀ (fun p : ForkEntry P d × ℕ => p.1.hash) m

section IdealSimulation

variable [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)]

private noncomputable def lazyStep (pk : P.G₁.Carrier d) (α : Scalar P d) (q : Query P d) :
    StateT (ForkCoreState P d × ℕ) PMF (Spec P d q) := fun s =>
  ((unifPair P d).map fun hw => idealEntry α hw.1 hw.2).bind fun v => countStep pk v q s

private theorem lazyStep_represent_H₀ (α : Scalar P d) (isSign : Bool) (m : List Bool)
    (s : ForkCoreState P d × ℕ) (hs : IdealRows α s) :
    (lazyStep (α • P.G₁.generator d) α (cond isSign (.inl m) (.inr (.inl m))) s).map
        (fun r => (r.1, represent r.2)) =
      gameHandler α (cond isSign (.inl m) (.inr (.inl m))) (represent s) := by
  cases isSign <;>
    (simp only [cond, lazyStep, countStep, forkCoreStep, gameHandler,
        PMF.monad_pure_eq_pure, PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.map_bind]
     cases hl : s.1.tab₀.lookup m with
     | some e =>
       have hr : @List.lookup _ _ instBEqOfDecidableEq m (represent s).tab₀ = some e.1.hash := by
         rw [lookup_represent, hl]
         rfl
       rw [ROMSignature.run_oracle_of_lookup_eq_some hr, PMF.pure_bind]
       simp only [interp_norm, pmf_norm, forkEntryOf, forkInsert₀, hl, Option.getD_some]
       rw [PMF.bind_const]
       have he : e.1.sig = α • e.1.hash := hs _ (List.mem_of_lookup_eq_some hl)
       simp [represent, he]
     | none =>
       have hr : @List.lookup _ _ instBEqOfDecidableEq m (represent s).tab₀ = none := by
         rw [lookup_represent, hl]
         rfl
       rw [ROMSignature.run_oracle_of_lookup_eq_none hr]
       simp only [interp_norm, pmf_norm, forkEntryOf, forkInsert₀, hl, Option.getD_none, unifPair]
       refine congrArg _ (funext fun h => ?_)
       simp [represent, idealEntry, PMF.bind_const])

private theorem lazyStep_represent (α : Scalar P d) (q : Query P d) (s : ForkCoreState P d × ℕ)
    (hs : IdealRows α s) :
    (lazyStep (α • P.G₁.generator d) α q s).map (fun r => (r.1, represent r.2)) =
      gameHandler α q (represent s) := by
  rcases q with m | m | L
  · exact lazyStep_represent_H₀ α true m s hs
  · exact lazyStep_represent_H₀ α false m s hs
  · simp only [lazyStep, countStep, forkCoreStep, gameHandler,
      PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure]
    cases hl : s.1.tab₁.lookup L with
    | some w =>
      have hr : @List.lookup _ _ instBEqOfDecidableEq L (represent s).tab₁ = some w := by
        rw [List.lookup_beq_congr instBEqOfDecidableEq _]
        exact hl
      rw [ROMSignature.run_oracle_of_lookup_eq_some hr, PMF.pure_bind]
      simp only [interp_norm, pmf_norm, PMF.bind_const]
      simp [represent]
    | none =>
      have hr : @List.lookup _ _ instBEqOfDecidableEq L (represent s).tab₁ = none := by
        rw [List.lookup_beq_congr instBEqOfDecidableEq _]
        exact hl
      rw [ROMSignature.run_oracle_of_lookup_eq_none hr]
      by_cases hpk : α • P.G₁.generator d ∈ L
      · simp only [hpk, ↓reduceIte, interp_norm, pmf_norm, unifPair, idealEntry]
        rw [PMF.bind_const]
        conv_rhs =>
          rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
            (fun _ => α • P.G₁.generator d) (fun _ _ => rfl)]
        refine congrArg _ (funext fun w => ?_)
        simp [cu, countingUniform, StateT.run, pmf_norm, represent, PMF.map]
      · simp only [hpk, ↓reduceIte, interp_norm, pmf_norm, unifPair, idealEntry]
        rw [PMF.bind_const]
        simp [represent]

private theorem idealRows_preserve (pk : P.G₁.Carrier d) (α : Scalar P d) (q : Query P d)
    (s : ForkCoreState P d × ℕ) (hs : IdealRows α s) (a : Spec P d q) (s' : ForkCoreState P d × ℕ)
    (h : (a, s') ∈ (lazyStep pk α q s).support) : IdealRows α s' := by
  simp only [lazyStep, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨v, ⟨hw, -, rfl⟩, hv⟩ := h
  have hrow : ∀ m, ∀ x ∈ forkInsert₀ s.1 m (idealEntry α hw.1 hw.2), x.2.1.sig = α • x.2.1.hash :=
    fun m x hx => (mem_insert₀_iff hx).elim (hs x) fun heq => heq ▸ rfl
  rcases q with m | m | L
  · simp only [countStep, forkCoreStep, interp_norm, pmf_norm, PMF.support_pure,
      Set.mem_singleton_iff] at hv
    exact (Prod.mk.inj hv).2 ▸ hrow m
  · simp only [countStep, forkCoreStep, interp_norm, pmf_norm, PMF.support_pure,
      Set.mem_singleton_iff] at hv
    exact (Prod.mk.inj hv).2 ▸ hrow m
  · simp only [countStep, forkCoreStep] at hv
    split at hv
    · simp only [interp_norm, pmf_norm, PMF.support_pure, Set.mem_singleton_iff] at hv
      exact (Prod.mk.inj hv).2 ▸ hs
    · split_ifs at hv
      · simp only [interp_norm, pmf_norm, cu, PMF.support_map, Set.mem_image] at hv
        obtain ⟨_, -, hx⟩ := hv
        exact (Prod.mk.inj hx).2 ▸ hs
      · simp only [interp_norm, pmf_norm, PMF.support_pure, Set.mem_singleton_iff] at hv
        exact (Prod.mk.inj hv).2 ▸ hs

private theorem ideal_eq_game (α : Scalar P d) (A : Forger P d) (c : A.Coins) {K : ℕ}
    (hK : (bdnRun A (α • P.G₁.generator d) c).IsQueryBounded K) :
    (PMF.iid (unifPair P d) K).bind (fun hw => ((interpret cu ((interpret
        (hdl (α • P.G₁.generator d)) (bdnRun A (α • P.G₁.generator d) c)).run
          (ForkCoreState.init, idealTape α hw))).run 0).map
        fun r => decide (Wins (α • P.G₁.generator d) r.1.1 r.1.2.1.signed)) =
      ((interpret (gameHandler α) (bdnRun A (α • P.G₁.generator d) c)).run ⟨[], [], []⟩).map
        fun res => decide (Wins (α • P.G₁.generator d) res.1 res.2.signed) := by
  set pk := α • P.G₁.generator d
  have hpre := hK.run_interpret_presample ((unifPair P d).map fun hw => idealEntry α hw.1 hw.2)
    forkDefaultEntry (countStep pk) (ForkCoreState.init, 0)
  have hsim := run_interpret_map_state_of_invariant (lazyStep pk α) (gameHandler α) represent
    (IdealRows α) (fun q s hs a s' h => idealRows_preserve pk α q s hs a s' h)
    (fun q s hs => lazyStep_represent α q s hs) (bdnRun A pk c) (ForkCoreState.init, 0)
    (fun x hx => by simp [ForkCoreState.init] at hx)
  simp only [countingUniform_run_hdl, PMF.map_comp, idealTape]
  rw [PMF.iid_map, PMF.bind_map, PMF.bind_map] at hpre
  have hcomp : ∀ X : PMF (RunOutput P d × (ForkCoreState P d × ℕ) × List (ForkEntry P d)),
      PMF.map ((fun r : (RunOutput P d × ForkCoreState P d × List (ForkEntry P d)) × ℕ =>
        decide (Wins pk r.1.1 r.1.2.1.signed)) ∘ fun r => ((r.1, r.2.1.1, r.2.2), r.2.1.2)) X =
      PMF.map (fun r : RunOutput P d × (ForkCoreState P d × ℕ) => decide (Wins pk r.1 r.2.1.signed))
        (PMF.map (fun x => (x.1, x.2.1)) X) := fun X => by rw [PMF.map_comp]; rfl
  simp only [hcomp]
  rw [← PMF.map_bind]
  change PMF.map _ ((PMF.iid (unifPair P d) K).bind (((fun values => PMF.map
    (fun x => match x with | (result, next, _) => (result, next))
    ((interpret (withSampleList forkDefaultEntry (countStep pk)) (bdnRun A pk c)).run
      ((ForkCoreState.init, 0), values))) ∘ List.ofFn) ∘
        fun v i => idealEntry α (v i).1 (v i).2)) = _
  rw [hpre]
  change _ = PMF.map _
    ((interpret (gameHandler α) (bdnRun A pk c)).run (represent (ForkCoreState.init, 0)))
  rw [← hsim, PMF.map_comp]
  rfl

end IdealSimulation

/-! ### Tape invariants, Coron coin bound, and acceptance bound -/

private def TapeInv (T : List (ForkEntry P d))
    (s : ForkCoreState P d × List (ForkEntry P d)) : Prop :=
  s.2 = T.drop s.1.count ∧
  (∀ x ∈ s.1.tab₀, x.2.2 < s.1.count ∧ x.2.1 = T.getD x.2.2 forkDefaultEntry) ∧
  (∀ x ∈ s.1.tab₀, ∀ y ∈ s.1.tab₀, x.2.2 = y.2.2 → x.1 = y.1) ∧
  (s.1.tab₀.map Prod.fst).Nodup

private theorem nodup_insert₀ {st : ForkCoreState P d} {m : List Bool} {v : ForkEntry P d}
    (h : (st.tab₀.map Prod.fst).Nodup) : ((forkInsert₀ st m v).map Prod.fst).Nodup := by
  unfold forkInsert₀
  split
  · exact h
  · rename_i hn
    refine List.nodup_cons.mpr ⟨fun hm => ?_, h⟩
    obtain ⟨⟨k, e⟩, hk, rfl⟩ := List.mem_map.mp hm
    have := List.lookup_eq_none_iff.mp hn _ hk
    simp at this

private theorem tapeInv_step (pk : P.G₁.Carrier d) (T : List (ForkEntry P d)) (q : Query P d)
    (s : ForkCoreState P d × List (ForkEntry P d)) (ans : List (Scalar P d)) (h : TapeInv T s) :
    TapeInv T (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2 := by
  obtain ⟨hrem, hrow, hinj, hnd⟩ := h
  have hhd : s.2.headD forkDefaultEntry = T.getD s.1.count forkDefaultEntry := by
    rw [hrem, headD_drop]
  have htl : s.2.tail = T.drop (s.1.count + 1) := by rw [hrem, List.tail_drop]
  have hins : ∀ m (st' : ForkCoreState P d),
      st'.tab₀ = forkInsert₀ s.1 m (s.2.headD forkDefaultEntry) →
      st'.count = s.1.count + 1 → TapeInv T (st', s.2.tail) := fun m st' h0 hc => by
    refine ⟨?_, fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
    · rw [hc]
      exact htl
    · rw [h0] at hx
      rcases mem_insert₀_iff hx with hx | rfl
      · refine ⟨?_, (hrow x hx).2⟩
        rw [hc]
        exact Nat.lt_succ_of_lt (hrow x hx).1
      · refine ⟨?_, hhd⟩
        rw [hc]
        exact Nat.lt_succ_self _
    · rw [h0] at hx hy
      rcases mem_insert₀_iff hx with hx' | rfl <;> rcases mem_insert₀_iff hy with hy' | rfl
      · exact hinj x hx' y hy' hxy
      · exact absurd hxy (Nat.ne_of_lt (hrow x hx').1)
      · exact absurd hxy.symm (Nat.ne_of_lt (hrow y hy').1)
      · rfl
    · rw [h0]
      exact nodup_insert₀ hnd
  have hsame : ∀ st' : ForkCoreState P d, st'.tab₀ = s.1.tab₀ → st'.count = s.1.count + 1 →
      TapeInv T (st', s.2.tail) := fun st' h0 hc => by
    refine ⟨?_, fun x hx => ⟨?_, (hrow x (h0 ▸ hx)).2⟩, ?_, ?_⟩
    · rw [hc]
      exact htl
    · rw [hc]
      exact Nat.lt_succ_of_lt (hrow x (h0 ▸ hx)).1
    · rw [h0]
      exact hinj
    · rw [h0]
      exact hnd
  rw [runWithAnswers_hdl]
  rcases q with m | m | L
  · exact hins m _ rfl rfl
  · exact hins m _ rfl rfl
  · simp only [forkCoreStep, StateT.run]
    split
    · exact hsame _ rfl rfl
    · split_ifs
      · rw [runWithAnswers_map_query]
        exact hsame _ rfl rfl
      · exact hsame _ rfl rfl

private theorem tapeInv_runAns {β : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (Spec P d) β)
    (T : List (ForkEntry P d)) (ans : List (Scalar P d)) :
    TapeInv T (runAns pk prog (ForkCoreState.init, T) ans).1.2 := by
  have h := runWithAnswers_run_interpret_invariant (0 : Scalar P d) (hdl pk) ans
    (fun s _ => TapeInv T s) (fun q s _ hs => tapeInv_step pk T q s _ hs) prog
    (ForkCoreState.init, T) [] ⟨rfl, fun _ hx => by simp [ForkCoreState.init] at hx,
      fun _ hx => by simp [ForkCoreState.init] at hx, by simp [ForkCoreState.init]⟩
  simpa using h

private theorem measure_runAns {β : Type} (pk : P.G₁.Carrier d) (μ : ForkCoreState P d → ℕ)
    (cost : Query P d → ℕ)
    (hstep : ∀ q s ans, μ (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2.1 ≤
      μ s.1 + cost q)
    {prog : OracleComp (Spec P d) β} {n : ℕ} (h : IsCostBounded cost prog n) :
    ∀ s ans, μ (runAns pk prog s ans).1.2.1 ≤ μ s.1 + n := by
  induction h with
  | pure a n => intro s ans; exact Nat.le_add_right _ _
  | liftBind q cont n _ ih =>
    intro s ans
    rw [runAns_query_bind]
    dsimp only
    have h1 := ih (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.1
      (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2
      (ans.drop (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).2.length)
    have h2 := hstep q s ans
    omega

private theorem count_step (pk : P.G₁.Carrier d) (q : Query P d)
    (s : ForkCoreState P d × List (ForkEntry P d)) (ans : List (Scalar P d)) :
    (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2.1.count ≤ s.1.count + 1 := by
  rw [runWithAnswers_hdl]
  rcases q with m | m | L
  · exact le_rfl
  · exact le_rfl
  · simp only [forkCoreStep, StateT.run]
    split
    · exact le_rfl
    · split_ifs
      · rw [runWithAnswers_map_query]
      · exact le_rfl

private theorem signed_step (pk : P.G₁.Carrier d) (q : Query P d)
    (s : ForkCoreState P d × List (ForkEntry P d)) (ans : List (Scalar P d)) :
    (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2.1.signed.length ≤
      s.1.signed.length + signCost q := by
  rw [runWithAnswers_hdl]
  rcases q with m | m | L
  · simp [forkCoreStep, StateT.run, signCost]
  · simp [forkCoreStep, StateT.run, signCost]
  · simp only [forkCoreStep, StateT.run, signCost]
    split
    · exact le_rfl
    · split_ifs
      · rw [runWithAnswers_map_query]; simp
      · exact le_rfl

private theorem forall₂_ofFn {α β : Type} {R : α → β → Prop} :
    ∀ {n : ℕ} (f : Fin n → α) (g : Fin n → β), (∀ i, R (f i) (g i)) →
      List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | n + 1, f, g, h => by
    simp only [List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (forall₂_ofFn _ _ fun i => h i.succ)

private def hwOf (v₀ : P.G₀.Carrier d) {K : ℕ} (x : Fin K → ForkRaw P d) :
    Fin K → P.G₀.Carrier d × Wt P d :=
  fun t => (forkCoronH v₀ (x t).coin (x t).exp, (x t).weights)

private def csF {K : ℕ} (cs : Fin K → Bool) (i : ℕ) : Bool :=
  if h : i < K then cs ⟨i, h⟩ else false

private def Good (pk : P.G₁.Carrier d) (cs : ℕ → Bool) (out : RunOutput P d)
    (st : ForkCoreState P d) : Prop :=
  Wins pk out st.signed ∧ (∀ m e i, (m, (e, i)) ∈ st.tab₀ → m ∈ st.signed → cs i = false) ∧
  ∃ e i, st.tab₀.lookup out.forged.msg = some (e, i) ∧ cs i = true ∧ e.hash ≠ 0

private theorem getD_progTape {K : ℕ} (u₀ v₀ : P.G₀.Carrier d) (x : Fin K → ForkRaw P d) (i : ℕ) :
    ((List.ofFn fun t => forkProgEntry u₀ v₀ (x t)).getD i forkDefaultEntry).marked =
      csF (fun t => (x t).coin) i ∧
    (csF (fun t => (x t).coin) i = true →
      ((List.ofFn fun t => forkProgEntry u₀ v₀ (x t)).getD i forkDefaultEntry).hash =
      ((List.ofFn fun t => forkProgEntry u₀ v₀ (x t)).getD i forkDefaultEntry).exp • v₀) := by
  by_cases hi : i < K
  · rw [List.getD_ofFn_of_lt _ hi]
    simp only [csF, hi, dite_true, forkProgEntry, forkCoronH]
    exact ⟨trivial, fun h => by simp [h]⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]
    simp [csF, hi, forkDefaultEntry]

private theorem eRel_progEntry (α : Scalar P d) (v₀ : P.G₀.Carrier d) (x : ForkRaw P d) :
    ERel (forkProgEntry (α • P.G₀.generator d) v₀ x)
      (idealEntry α (forkCoronH v₀ x.coin x.exp) x.weights) := by
  refine ⟨rfl, rfl, fun h => ?_, rfl⟩
  simp only [forkProgEntry] at h
  simp [forkProgEntry, idealEntry, forkCoronH, h, smul_comm α]

private theorem named_of_good (A : Forger P d) (α : Scalar P d) (v₀ : P.G₀.Carrier d) {K Q : ℕ}
    (c : A.Coins) (x : Fin K → ForkRaw P d) (ans : List (Scalar P d))
    (hQ : (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d) v₀ (c, x)).IsQueryBounded Q)
    (hG : Good (α • P.G₁.generator d) (csF fun t => (x t).coin)
      (runAns (α • P.G₁.generator d) (bdnRun A (α • P.G₁.generator d) c)
        (ForkCoreState.init, idealTape α (hwOf v₀ x)) ans).1.1
      (runAns (α • P.G₁.generator d) (bdnRun A (α • P.G₁.generator d) c)
        (ForkCoreState.init, idealTape α (hwOf v₀ x)) ans).1.2.1) :
    (validIndex Q (runWithAnswers (0 : Scalar P d)
      (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d) v₀ (c, x)) ans).2.length
      (runWithAnswers (0 : Scalar P d)
        (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d) v₀ (c, x)) ans).1.1).isSome
      := by
  set pk := α • P.G₁.generator d
  set tP := List.ofFn fun t => forkProgEntry (α • P.G₀.generator d) v₀ (x t)
  have hlen := hQ.length_runWithAnswers_le (0 : Scalar P d) ans
  have hAg : Agree tP (ForkCoreState.init, tP) (ForkCoreState.init, idealTape α (hwOf v₀ x)) :=
    ⟨by simp [ForkCoreState.init], forall₂_ofFn _ _ fun t => eRel_progEntry α v₀ (x t),
      rfl, rfl, rfl, rfl, rfl, rfl, List.Forall₂.nil⟩
  obtain ⟨hwin, hsig, eI, i, hlookI, hcs, hne⟩ := hG
  rcases run_agree pk (bdnRun A pk c) _ _ ans hAg with ⟨hout, -, hAg'⟩ | ⟨m, e, j, hm, hs, hfl⟩
  swap
  · rw [(getD_progTape _ v₀ x j).1, hsig m e j hm hs] at hfl
    cases hfl
  rw [runWithAnswers_forkProgram] at hlen ⊢
  simp only at hlen ⊢
  set R := runAns pk (bdnRun A pk c) (ForkCoreState.init, tP) ans
  obtain ⟨-, -, -, -, h3, -, -, h6, hT⟩ := hAg'
  rw [← hout, ← h3] at hwin
  rw [← hout] at hlookI
  obtain ⟨eP, hlookP, hE, hEt⟩ : ∃ eP, R.1.2.1.tab₀.lookup R.1.1.forged.msg = some (eP, i) ∧
      ERel eP eI ∧ eP = tP.getD i forkDefaultEntry := by
    have hrel := lookup_rowRel hT R.1.1.forged.msg
    rw [hlookI] at hrel
    generalize hP : R.1.2.1.tab₀.lookup R.1.1.forged.msg = x at hrel
    cases hrel with
    | some hab =>
      obtain ⟨h1, h2, h3⟩ := hab
      dsimp only at h1
      exact ⟨_, by rw [← h1], h2, by rwa [h1] at h3⟩
  have hr : eP.hash = eP.exp • v₀ := by rw [hEt]; exact (getD_progTape _ v₀ x i).2 hcs
  have hr0 : eP.exp ≠ 0 := fun h0 => hne (by rw [← hE.1, hr, h0, zero_smul])
  obtain ⟨-, htab⟩ := runAns_bdnRun_final A pk c (ForkCoreState.init, tP) ans
  obtain ⟨-, hlogI, htabI⟩ := logInv_runAns pk (bdnRun A pk c) tP ans
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (htabI _ hwin.1 (by rw [htab]; rfl))
  obtain ⟨w, hqj, -⟩ := hlogI _ _ hj
  change R.1.2.1.log.lookup R.1.1.forged.pks = some j at hj
  change R.2[j]? = some (R.1.1.forged.pks, w) at hqj
  have hjlt : j < R.2.length := (List.getElem?_eq_some_iff.mp hqj).1
  have hfin : (forkFinish pk v₀ (R.1.1, R.1.2.1)).1 = some j := by
    simp only [forkFinish, hlookP, hj]
    split_ifs with hc
    · rfl
    · exact absurd ⟨hwin, h6, hr, hr0⟩ hc
  rw [hfin]
  simp [validIndex, hjlt, show j < Q by omega]

private theorem coron_le (pk : P.G₁.Carrier d) {K Qs : ℕ} (coin : PMF Bool) {a : ℝ}
    (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs : ℝ) + 1 ≤ a) (out : RunOutput P d)
    (s : ForkCoreState P d × List (ForkEntry P d)) (T : List (ForkEntry P d)) (hinv : TapeInv T s)
    (hK : s.1.count ≤ K) (hQs : s.1.signed.length ≤ Qs) (hW : Wins pk out s.1.signed)
    {e : ForkEntry P d} {i : ℕ} (hl : s.1.tab₀.lookup out.forged.msg = some (e, i))
    (hne : e.hash ≠ 0) :
    ENNReal.ofReal (1 / (2.72 * a)) ≤
      (PMF.iid coin K).toOuterMeasure {cs | Good pk (csF cs) out s.1} := by
  obtain ⟨-, hrow, hinj, hnd⟩ := hinv
  have hiK : i < K := (hrow _ (List.mem_of_lookup_eq_some hl)).1.trans_le hK
  let idx : List ℕ := s.1.signed.filterMap fun m => (s.1.tab₀.lookup m).map (·.2)
  let R : Finset (Fin K) := Finset.univ.filter fun j => j.val ∈ idx
  have hR : (R.card : ℝ) + 1 ≤ a := by
    have h1 : R.card ≤ idx.toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val (fun j hj => by simpa [R] using hj)
        (fun _ _ _ _ h => Fin.ext h)
    have h2 : idx.toFinset.card ≤ Qs :=
      (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans hQs)
    exact (by exact_mod_cast Nat.add_le_add_right (h1.trans h2) 1 : (R.card : ℝ) + 1 ≤
      (Qs : ℝ) + 1).trans ha
  have hν : (⟨i, hiK⟩ : Fin K) ∉ R := by
    intro hmem
    simp only [R, idx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filterMap,
      Option.map_eq_some_iff] at hmem
    obtain ⟨m, hm, ⟨e', j⟩, hl', rfl⟩ := hmem
    have hm_eq : m = out.forged.msg :=
      hinj _ (List.mem_of_lookup_eq_some hl') _ (List.mem_of_lookup_eq_some hl) rfl
    exact hW.2.1 (hm_eq ▸ hm)
  have hsub : {v : Fin K → Bool | v ⟨i, hiK⟩ = true ∧ ∀ j ∈ R, v j = false} ⊆
      {cs | Good pk (csF cs) out s.1} := by
    rintro v ⟨hv, hR'⟩
    refine ⟨hW, fun m e' j hm hs => ?_, e, i, hl, by simp [csF, hiK, hv], hne⟩
    have hjK : j < K := (hrow _ hm).1.trans_le hK
    simp only [csF, hjK, dite_true]
    refine hR' ⟨j, hjK⟩ ?_
    simp only [R, idx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filterMap,
      Option.map_eq_some_iff]
    exact ⟨m, hs, (e', j), (List.lookup_eq_some_iff_mem hnd).mpr hm, rfl⟩
  have hmark := Cslib.Probability.PMF.one_div_le_toOuterMeasure_iid_marked coin hcoin R hR hν
  calc ENNReal.ofReal (1 / (2.72 * a))
      ≤ ENNReal.ofReal ((PMF.iid coin K).toOuterMeasure
          {v | v ⟨i, hiK⟩ = true ∧ ∀ j ∈ R, v j = false}).toReal := ENNReal.ofReal_le_ofReal hmark
    _ = (PMF.iid coin K).toOuterMeasure {v | v ⟨i, hiK⟩ = true ∧ ∀ j ∈ R, v j = false} :=
        ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    _ ≤ _ := MeasureTheory.measure_mono hsub

private theorem coronH_bijective {v₀ : P.G₀.Carrier d} (hv : v₀ ≠ 0) (c : Bool) :
    Function.Bijective (forkCoronH v₀ c) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  cases c
  · have he : forkCoronH v₀ false = fun r : Scalar P d => r • P.G₀.generator d :=
      funext fun r => by simp [forkCoronH]
    rw [he]
    exact P.G₀.smul_generator_bijective d
  · have hfin : Finite (P.G₀.Carrier d) :=
      Nat.finite_of_card_ne_zero (by rw [P.G₀.card_carrier d]; exact (P.G₀.prime_order d).ne_zero)
    have hinj : Function.Injective fun r : Scalar P d => r • v₀ := smul_left_injective _ hv
    have he : forkCoronH v₀ true = fun r : Scalar P d => r • v₀ :=
      funext fun r => by simp [forkCoronH]
    rw [he]
    exact hinj.bijective_of_nat_card_le (by rw [P.G₀.card_carrier, Nat.card_zmod])

section MainBound

variable [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)]

private theorem rawSrc_map {v₀ : P.G₀.Carrier d} (hv : v₀ ≠ 0) (coin : PMF Bool) :
    (forkRawSrc P d coin).map (fun x => (x.coin, (forkCoronH v₀ x.coin x.exp, x.weights))) =
      coin.bind fun c => (unifPair P d).map fun hw => (c, hw) := by
  simp only [forkRawSrc, unifPair, Cslib.Probability.PMF.pi_uniformOfFintype, PMF.map_bind,
    PMF.map_comp]
  refine congrArg _ (funext fun c => ?_)
  relabel_uniform (Equiv.ofBijective _ (coronH_bijective hv c)) with r

private theorem raw_reparam {v₀ : P.G₀.Carrier d} (hv : v₀ ≠ 0) {K : ℕ} (coin : PMF Bool)
    {γ : Type} (G : (Fin K → Bool) → (Fin K → P.G₀.Carrier d × Wt P d) → PMF γ) :
    (PMF.iid (forkRawSrc P d coin) K).bind (fun x => G (fun t => (x t).coin) (hwOf v₀ x)) =
      (PMF.iid coin K).bind fun cs => (PMF.iid (unifPair P d) K).bind (G cs) := by
  have h1 : (PMF.iid (forkRawSrc P d coin) K).bind (fun x => G (fun t => (x t).coin) (hwOf v₀ x)) =
      (PMF.iid ((forkRawSrc P d coin).map fun x =>
          (x.coin, (forkCoronH v₀ x.coin x.exp, x.weights))) K).bind
        fun y => G (fun t => (y t).1) (fun t => (y t).2) := by
    rw [PMF.iid_map, PMF.bind_map]
    rfl
  rw [h1, rawSrc_map hv]
  have h2 : PMF.iid (coin.bind fun c => (unifPair P d).map fun hw => (c, hw)) K =
      (PMF.iid coin K).bind fun cs => (PMF.iid (unifPair P d) K).map fun v j => (cs j, v j) := by
    rw [← Cslib.Probability.PMF.piFin_const, ← Cslib.Probability.PMF.piFin_bind,
      ← Cslib.Probability.PMF.piFin_const]
    refine congrArg _ (funext fun cs => ?_)
    rw [Cslib.Probability.PMF.piFin_map, Cslib.Probability.PMF.piFin_const]
  rw [h2, PMF.bind_bind]
  refine congrArg _ (funext fun cs => ?_)
  rw [PMF.bind_map]
  rfl

private abbrev runI (A : Forger P d) (α : Scalar P d) (c : A.Coins) {K Q : ℕ}
    (hw : Fin K → P.G₀.Carrier d × Wt P d) (h : Fin Q → Scalar P d) :=
  runAns (α • P.G₁.generator d) (bdnRun A (α • P.G₁.generator d) c)
    (ForkCoreState.init, idealTape α hw) (List.ofFn h)

private theorem game_eq_ideal (α : Scalar P d) (A : Forger P d) (c : A.Coins) {Qs Q₀ Q₁ : ℕ}
    (hA : A.CallBounded Qs Q₀ Q₁) :
    ((interpret (gameHandler α) (bdnRun A (α • P.G₁.generator d) c)).run ⟨[], [], []⟩).map
        (fun res => decide (Wins (α • P.G₁.generator d) res.1 res.2.signed)) =
      (PMF.iid (unifPair P d) (Qs + Q₀ + Q₁ + 2)).bind fun hw =>
        (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h =>
          decide (Wins (α • P.G₁.generator d) (runI A α c hw h).1.1
            (runI A α c hw h).1.2.1.signed) := by
  obtain ⟨hK, -, h₁⟩ := bdnRun_bounds hA (α • P.G₁.generator d) c
  rw [← ideal_eq_game α A c hK]
  refine congrArg _ (funext fun hw => ?_)
  rw [run_interpret_countingUniform_eq (0 : Scalar P d) _
    (IsCostBounded.run_interpret (fun q s => isCostBounded_coreStep _ q s) h₁ _), PMF.map_comp]
  rfl

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
private theorem acc_eq (A : Forger P d) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) {K Q₁ Qs Q₀ : ℕ} (hA : A.CallBounded Qs Q₀ Q₁)
    (s : A.Coins × (Fin K → ForkRaw P d)) :
    ((interpret cu (forkProgram A u₀ u₁ v₀ s)).run 0).bind
        (fun run => PMF.pure (validIndex (Q₁ + 1) run.2 (forkNamedPosition run)).isSome) =
      (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h =>
        (validIndex (Q₁ + 1) (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s)
          (List.ofFn h)).2.length (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s)
            (List.ofFn h)).1.1).isSome := by
  rw [run_interpret_countingUniform_eq (0 : Scalar P d) _
    (isQueryBounded_forkProgram hA u₀ u₁ v₀ s), PMF.bind_map]
  simp only [zero_add, Function.comp_def]
  rfl

private theorem bind_le_mul_add {α β : Type} (μ : PMF α) (f g : α → PMF β) (b b' : β)
    (c k : ℝ≥0∞) (h : ∀ a, f a b ≤ c * g a b' + k) : (μ.bind f) b ≤ c * (μ.bind g) b' + k := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  calc ∑' a, μ a * f a b ≤ ∑' a, (c * (μ a * g a b') + μ a * k) :=
        tsum_le_tsum fun a => by
          rw [mul_left_comm, ← mul_add]
          exact mul_le_mul_of_nonneg_left (h a) zero_le
    _ = _ := by
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem zero_h_le (K : ℕ) :
    ((PMF.iid (unifPair P d) K).map fun hw => decide (∃ t, (hw t).1 = 0)) true ≤
      (K : ℝ≥0∞) / (P.G₀.order d) := by
  rw [PMF.map_decide_apply_true]
  have h := Cslib.Probability.PMF.toOuterMeasure_piFin_exists_le (fun _ : Fin K => unifPair P d)
    (fun _ => {p | p.1 = 0})
  rw [Cslib.Probability.PMF.piFin_const] at h
  refine h.trans (le_of_eq ?_)
  have h0 : (unifPair P d).toOuterMeasure {p | p.1 = 0} = ((P.G₀.order d : ℕ) : ℝ≥0∞)⁻¹ := by
    have hm : (unifPair P d).map Prod.fst = PMF.uniformOfFintype (P.G₀.Carrier d) := by
      simp only [unifPair, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hc : ∀ a : P.G₀.Carrier d,
          PMF.map (fun _ : Wt P d => a) (PMF.uniformOfFintype (Wt P d)) = PMF.pure a :=
        fun a => PMF.map_const _ _
      simp only [hc, PMF.bind_pure]
    rw [show {p : P.G₀.Carrier d × Wt P d | p.1 = 0} = Prod.fst ⁻¹' {0} from rfl,
      ← PMF.toOuterMeasure_map_apply, hm, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, ← Nat.card_eq_fintype_card, P.G₀.card_carrier]
  simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_inv]

private def WinsNonzero (A : Forger P d) (α : Scalar P d) (c : A.Coins) {K Q₁ : ℕ}
    (hw : Fin K → P.G₀.Carrier d × Wt P d) (h : Fin (Q₁ + 1) → Scalar P d) : Prop :=
  Wins (α • P.G₁.generator d) (runI A α c hw h).1.1 (runI A α c hw h).1.2.1.signed ∧
    ∃ e i, (runI A α c hw h).1.2.1.tab₀.lookup (runI A α c hw h).1.1.forged.msg = some (e, i) ∧
      e.hash ≠ 0

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
private theorem ideal_run_facts (A : Forger P d) {Qs Q₀ Q₁ : ℕ} (hA : A.CallBounded Qs Q₀ Q₁)
    (α : Scalar P d) (c : A.Coins) (hw : Fin (Qs + Q₀ + Q₁ + 2) → P.G₀.Carrier d × Wt P d)
    (h : Fin (Q₁ + 1) → Scalar P d) :
    TapeInv (idealTape α hw) (runI A α c hw h).1.2 ∧
      (runI A α c hw h).1.2.1.count ≤ Qs + Q₀ + Q₁ + 2 ∧
      (runI A α c hw h).1.2.1.signed.length ≤ Qs := by
  obtain ⟨hK, hS, -⟩ := bdnRun_bounds hA (α • P.G₁.generator d) c
  exact ⟨tapeInv_runAns _ _ _ _,
    (measure_runAns _ (·.count) (fun _ => 1) (fun q s ans => count_step _ q s ans) hK
        (ForkCoreState.init, idealTape α hw) (List.ofFn h)).trans_eq (by simp [ForkCoreState.init]),
    (measure_runAns _ (·.signed.length) signCost (fun q s ans => signed_step _ q s ans) hS
        (ForkCoreState.init, idealTape α hw) (List.ofFn h)).trans_eq (by simp [ForkCoreState.init])⟩

private theorem ideal_le_nonzero_add_zero (A : Forger P d) {Qs Q₀ Q₁ : ℕ}
    (hA : A.CallBounded Qs Q₀ Q₁) (α : Scalar P d) (c : A.Coins) :
    let K := Qs + Q₀ + Q₁ + 2
    letI : ∀ hw h, Decidable (WinsNonzero A α c (K := K) (Q₁ := Q₁) hw h) :=
      fun _ _ => Classical.dec _
    ((PMF.iid (unifPair P d) K).bind fun hw =>
      (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h =>
        decide (Wins (α • P.G₁.generator d) (runI A α c hw h).1.1
          (runI A α c hw h).1.2.1.signed)) true ≤
      ((PMF.iid (unifPair P d) K).bind fun hw =>
        (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h =>
          decide (WinsNonzero A α c hw h)) true +
      ((PMF.iid (unifPair P d) K).map fun hw => decide (∃ t, (hw t).1 = 0)) true := by
  intro K
  classical
  rw [← PMF.bind_pure_comp]
  refine Probability.PMF.bind_apply_le_add_on_support _ _ fun hw _ => ?_
  by_cases hz : ∃ t, (hw t).1 = 0
  · simp only [Function.comp_apply, hz, decide_true, PMF.pure_apply, ↓reduceIte]
    exact le_add_left (PMF.coe_le_one _ _)
  · simp only [Function.comp_apply, hz, decide_false, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, add_zero]
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun h _ => ?_
    by_cases hw' : Wins (α • P.G₁.generator d) (runI A α c hw h).1.1 (runI A α c hw h).1.2.1.signed
    · have hW : WinsNonzero A α c hw h := by
        refine ⟨hw', ?_⟩
        obtain ⟨⟨e, i, hl, -⟩, -⟩ := runAns_bdnRun_final A (α • P.G₁.generator d) c
          (ForkCoreState.init, idealTape α hw) (List.ofFn h)
        refine ⟨e, i, hl, fun h0 => hz ?_⟩
        have hf := ideal_run_facts A hA α c hw h
        have hiK : i < K := (hf.1.2.1 _ (List.mem_of_lookup_eq_some hl)).1.trans_le hf.2.1
        refine ⟨⟨i, hiK⟩, ?_⟩
        have he' : e = (idealTape α hw).getD i forkDefaultEntry :=
          (hf.1.2.1 _ (List.mem_of_lookup_eq_some hl)).2
        rw [← h0, he', idealTape, List.getD_ofFn_of_lt _ hiK]
        rfl
      simp [hw', hW]
    · simp [hw']

private theorem game_le_acc (A : Forger P d) {Qs Q₀ Q₁ : ℕ} (hA : A.CallBounded Qs Q₀ Q₁)
    (coin : PMF Bool) {a : ℝ} (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs : ℝ) + 1 ≤ a)
    (α β : Scalar P d) (hβ : β • P.G₀.generator d ≠ 0) (c : A.Coins) :
    (((interpret (gameHandler α) (bdnRun A (α • P.G₁.generator d) c)).run ⟨[], [], []⟩).map
        (fun res => decide (Wins (α • P.G₁.generator d) res.1 res.2.signed))) true ≤
      ENNReal.ofReal (2.72 * a) *
        ((PMF.iid (forkRawSrc P d coin) (Qs + Q₀ + Q₁ + 2)).bind fun x =>
          ((interpret cu (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d)
            (β • P.G₀.generator d) (c, x))).run 0).bind fun run =>
              PMF.pure (validIndex (Q₁ + 1) run.2 (forkNamedPosition run)).isSome) true +
      ((Qs + Q₀ + Q₁ + 2 : ℕ) : ℝ≥0∞) / (P.G₀.order d) := by
  classical
  set pk := α • P.G₁.generator d
  set v₀ := β • P.G₀.generator d
  set K := Qs + Q₀ + Q₁ + 2
  set c₀ := ENNReal.ofReal (2.72 * a)
  have ha_pos : 0 < a := by linarith [(Nat.cast_nonneg Qs : (0 : ℝ) ≤ Qs)]
  set Gd : (Fin K → Bool) → (Fin K → P.G₀.Carrier d × Wt P d) → (Fin (Q₁ + 1) → Scalar P d) →
      Prop := fun cs hw h => Good pk (csF cs) (runI A α c hw h).1.1 (runI A α c hw h).1.2.1
  rw [game_eq_ideal α A c hA]
  refine (ideal_le_nonzero_add_zero A hA α c).trans (add_le_add ?_ (zero_h_le K))
  have hS3 : ((PMF.iid (unifPair P d) K).bind fun hw =>
      (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h =>
        decide (WinsNonzero A α c hw h)) true ≤
      c₀ * ((PMF.iid (unifPair P d) K).bind fun hw =>
        (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).bind fun h =>
          (PMF.iid coin K).map fun cs => decide (Gd cs hw h)) true := by
    rw [← add_zero (c₀ * _)]
    refine bind_le_mul_add _ _ _ true true c₀ 0 fun hw => ?_
    rw [← PMF.bind_pure_comp, add_zero, ← add_zero (c₀ * _)]
    refine bind_le_mul_add _ _ _ true true c₀ 0 fun h => ?_
    rw [add_zero]
    by_cases hW : WinsNonzero A α c hw h
    · have ⟨hwin, e, i, hl, hne⟩ := hW
      obtain ⟨hinv, hcount, hsig⟩ := ideal_run_facts A hA α c hw h
      have hcor := coron_le pk coin hcoin ha _ _ _ hinv hcount hsig hwin hl hne
      rw [PMF.map_decide_apply_true]
      simp only [Function.comp_apply, PMF.pure_apply, decide_eq_true hW, ↓reduceIte]
      calc (1 : ℝ≥0∞) = c₀ * ENNReal.ofReal (1 / (2.72 * a)) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
              ENNReal.ofReal_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hcor zero_le
    · simp [hW]
  refine hS3.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hswap : ((PMF.iid (unifPair P d) K).bind fun hw =>
      (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).bind fun h =>
        (PMF.iid coin K).map fun cs => decide (Gd cs hw h)) =
      (PMF.iid coin K).bind fun cs => (PMF.iid (unifPair P d) K).bind fun hw =>
        (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h => decide (Gd cs hw h) := by
    pmf_swap
  rw [hswap, ← raw_reparam hβ coin]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  rw [acc_eq A _ _ _ hA (c, x), ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun h _ => ?_
  by_cases hG : Gd (fun t => (x t).coin) (hwOf v₀ x) h
  · have hn := named_of_good A α v₀ c x (List.ofFn h)
      (isQueryBounded_forkProgram hA _ _ _ (c, x)) hG
    simp only [Function.comp_apply, decide_eq_true hG, PMF.pure_apply, pk, hn, ↓reduceIte, le_rfl]
  · simp [hG]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
private theorem progS_zero_acc (A : Forger P d) {K Q : ℕ} (α : Scalar P d) (c : A.Coins)
    (x : Fin K → ForkRaw P d) :
    ((interpret cu (progS A (α, 0, c, x))).run 0).bind
      (fun run => PMF.pure (validIndex (Q + 1) run.2 (forkNamedPosition run)).isSome) =
      PMF.pure true := by
  simp only [progS, ↓reduceIte, interpret_map, interpret_query, cu, StateT.run_map,
    PMF.monad_map_eq_map, PMF.bind_map]
  change ((PMF.uniformOfFintype (Scalar P d)).map fun a => (a, 0 + 1)).bind _ = _
  simp [PMF.bind_map, Function.comp_def, PMF.bind_const, validIndex, forkNamedPosition]

private theorem coronCoin_true (Qs : ℕ) :
    (((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0)) true).toReal =
      ((Qs : ℝ) + 1)⁻¹ := by
  rw [PMF.map_apply_eq_of_unique _ (a₀ := ⟨0, Nat.succ_pos _⟩) (b := true) rfl
    fun _ _ h => Fin.ext (of_decide_eq_true h), PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_succ]

private theorem game_le_accS (A : Forger P d) {Qs Q₀ Q₁ : ℕ} (hA : A.CallBounded Qs Q₀ Q₁)
    (coin : PMF Bool) {a : ℝ} (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs : ℝ) + 1 ≤ a) :
    eufCmaGame P d A true ≤ ENNReal.ofReal (2.72 * a) *
      ((firstS P d A (Qs + Q₀ + Q₁ + 2) coin).bind fun s =>
        ((interpret cu (progS A s)).run 0).bind fun run =>
          PMF.pure (validIndex (Q₁ + 1) run.2 (forkNamedPosition run)).isSome) true +
      ((Qs + Q₀ + Q₁ + 2 : ℕ) : ℝ≥0∞) / (P.G₀.order d) := by
  have hc₀ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2.72 * a) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [(Nat.cast_nonneg Qs : (0 : ℝ) ≤ Qs)])
  unfold eufCmaGame firstS firstIn
  simp only [pmf_norm]
  refine bind_le_mul_add _ _ _ true true _ _ fun α => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype (Scalar P d)) (A.coins.bind _)]
  refine bind_le_mul_add _ _ _ true true _ _ fun β =>
    bind_le_mul_add _ _ _ true true _ _ fun c => ?_
  by_cases hβ : β = 0
  · subst hβ
    simp only [progS_zero_acc, PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one]
    exact le_add_right ((PMF.coe_le_one _ _).trans hc₀)
  · have hv : β • P.G₀.generator d ≠ 0 := fun h0 =>
      hβ (P.G₀.smul_generator_injective d (h0.trans (zero_smul _ _).symm))
    have key := game_le_acc A hA coin hcoin ha α β hv c
    simp only [progS, hβ, ↓reduceIte] at *
    exact key

/-- **Fixed-group typed ROM plain public-key BDN Coron + forking co-CDH bound for any biased coin**
(after [BonehDrijversNeven2018]): for a call-bounded forger making at most `Qs` signing, `Q₀` `H₀`,
and `Q₁` `H₁` calls (`K = Qs + Q₀ + Q₁ + 2`) and any coin distribution `coin` with
`(coin true).toReal = a⁻¹` and `(Qs : ℝ) + 1 ≤ a` (such as a dyadic coin),
`Game.succProbability (eufCmaGame P d A)` is bounded by
`2.72 * a * ((Q₁ + 1) / q + √((Q₁ + 1) * ε)) + K / q`, where `ε` is the co-CDH success probability
of `forkCoCDHReduction`. Word-level strict-PPT certification and asymptotic security live in
`CslibFrontier.Crypto.Computational.Pairing.BDN.ForkingSecurity`. -/
theorem succProbability_eufCmaGame_le_coCdh_of_coin (A : Forger P d) {Qs Q₀ Q₁ : ℕ}
    (hA : A.CallBounded Qs Q₀ Q₁) (coin : PMF Bool) {a : ℝ}
    (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs : ℝ) + 1 ≤ a) :
    (Game.succProbability (eufCmaGame P d A) : ℝ) ≤
      2.72 * a * (((Q₁ + 1 : ℝ) / P.G₀.order d) +
        Real.sqrt ((Q₁ + 1 : ℝ) * Game.succProbability (do
          let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
          let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
          let z ← forkCoCDHReduction A (Qs + Q₀ + Q₁ + 2) (Q₁ + 1) coin
            (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
          return decide (z = (α * β) • P.G₀.generator d)))) +
      ((Qs + Q₀ + Q₁ + 2 : ℝ) / P.G₀.order d) := by
  have hq : ∀ s : Scalar P d × Scalar P d × A.Coins × (Fin (Qs + Q₀ + Q₁ + 2) → ForkRaw P d),
      (progS A s).IsQueryBounded (Q₁ + 1) := fun s => by
    unfold progS
    split_ifs
    · simp only [IsQueryBounded, isCostBounded_map_iff]
      exact (IsCostBounded.query _).mono (by omega)
    · exact isQueryBounded_forkProgram hA _ _ _ _
  set accS := ((firstS P d A (Qs + Q₀ + Q₁ + 2) coin).bind fun s =>
    ((interpret cu (progS A s)).run 0).bind fun run =>
      PMF.pure (validIndex (Q₁ + 1) run.2 (forkNamedPosition run)).isSome) true
  have hacc := toReal_le_add_sqrt_fork_of_le (H := Scalar P d) (Query := ForkQuery P d)
    (firstS P d A (Qs + Q₀ + Q₁ + 2) coin) (progS A) (0 : Scalar P d) hq
    (ε := 0) ENNReal.zero_ne_top (by simp only [add_zero]; exact le_rfl)
    (fork_le_bdnCoCdhGame A (Qs + Q₀ + Q₁ + 2) (Q₁ + 1) coin) (PMF.apply_ne_top _ _)
  have hcard : (Fintype.card (Scalar P d) : ℝ) = P.G₀.order d := by simp [Scalar, ZMod.card]
  rw [hcard, ENNReal.toReal_zero, add_zero, Nat.cast_add, Nat.cast_one] at hacc
  have hqne : ((P.G₀.order d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (P.G₀.prime_order d).ne_zero
  have ha_nonneg : (0 : ℝ) ≤ a := by linarith [(Nat.cast_nonneg Qs : (0 : ℝ) ≤ Qs)]
  have hmain' : (eufCmaGame P d A true).toReal ≤
      2.72 * a * accS.toReal + (Qs + Q₀ + Q₁ + 2 : ℝ) / P.G₀.order d := by
    have h : eufCmaGame P d A true ≤ ENNReal.ofReal (2.72 * a) * accS +
        ((Qs + Q₀ + Q₁ + 2 : ℕ) : ℝ≥0∞) / (P.G₀.order d) := game_le_accS A hA coin hcoin ha
    ennreal_to_real at h
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
  change (eufCmaGame P d A true).toReal ≤
    2.72 * a * (((Q₁ + 1 : ℝ) / P.G₀.order d) +
      Real.sqrt ((Q₁ + 1 : ℝ) * (bdnCoCdhGame P d A (Qs + Q₀ + Q₁ + 2) (Q₁ + 1) coin true).toReal))
    + ((Qs + Q₀ + Q₁ + 2 : ℝ) / P.G₀.order d)
  nlinarith [hmain', hacc]

/-- **Intermediate fixed-group typed ROM step (plain public-key BDN multi-signature Coron +
forking co-CDH bound)** (after [BonehDrijversNeven2018]): specializes
`succProbability_eufCmaGame_le_coCdh_of_coin` to the exact `(Qs + 1)⁻¹` coin. For a call-bounded
forger making at most `Qs` signing, `Q₀` `H₀`, and `Q₁` `H₁` calls (`K = Qs + Q₀ + Q₁ + 2`),
`Game.succProbability (eufCmaGame P d A)` is bounded by
`2.72 * (Qs + 1) * ((Q₁ + 1) / q + √((Q₁ + 1) * ε)) + K / q`, where `ε` is the co-CDH success
probability of `forkCoCDHReduction`. Word-level strict-PPT certification and asymptotic security
live in `CslibFrontier.Crypto.Computational.Pairing.BDN.ForkingSecurity`. -/
theorem succProbability_eufCmaGame_le_coCdh (A : Forger P d) {Qs Q₀ Q₁ : ℕ}
    (hA : A.CallBounded Qs Q₀ Q₁) :
    (Game.succProbability (eufCmaGame P d A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (((Q₁ + 1 : ℝ) / P.G₀.order d) +
        Real.sqrt ((Q₁ + 1 : ℝ) * Game.succProbability (do
          let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
          let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
          let z ← forkCoCDHReduction A (Qs + Q₀ + Q₁ + 2) (Q₁ + 1)
            ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
            (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
          return decide (z = (α * β) • P.G₀.generator d)))) +
      ((Qs + Q₀ + Q₁ + 2 : ℝ) / P.G₀.order d) :=
  succProbability_eufCmaGame_le_coCdh_of_coin A hA _ (coronCoin_true Qs) le_rfl

end MainBound

end Cslib.Crypto.BDN
