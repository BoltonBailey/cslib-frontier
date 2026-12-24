/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Beaver
public import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod

/-!
# SPDZ Authenticated Secret Sharing, Online Operations, and Batch `MACCheck` Soundness

This module formalizes the SPDZ authenticated secret-sharing representation and its linear and
Beaver-triple online operations ([DamgardPastroSmartZakarias2012]), together with the
commit-then-open batch `MACCheck` protocol and the $2 / p$ bound for its standalone
cheating-equation game over prime fields `ZMod p`
([DamgardKellerLarraiaPastroSchollSmart2013]).

## Source map

Locators refer to the IACR ePrint full versions: [DamgardPastroSmartZakarias2012] is ePrint
2011/535 (revision of 2012-11-05) and [DamgardKellerLarraiaPastroSchollSmart2013] is ePrint 2012/642
(revision of 2013-08-20). LNCS page and figure numbers are not verified.

* **DPSZ12, §2 "Representation of values and MACs" and "Computations"; online phase Fig. 1:** the
  authenticated representation with public modifier $\delta$ (`AuthShare`, `AuthShare.Valid`),
  constant addition (`AuthShare.addConst`), and Beaver multiplication (`AuthShare.mulOnline`).
  DPSZ12 works over $\mathbb{F}_{p^k}$; this module works over `ZMod p` only (`#5293`).
* **DKLPSS13, §2:** the representation without $\delta$ (dropped from the MAC definition there).
* **DKLPSS13, App. D.1, Fig. 10:** `MACCheck`. `checkResidual` and `verifyResiduals` adapt its
  check $\sigma_i = \gamma_i - \alpha_i \cdot a$ to DPSZ12's $\delta$-representation; at
  $\delta = 0$ they are the source check. `macCheckProtocol` models steps 5–9 of Fig. 10
  (commitment and opening of the residual shares); steps 1–4 (coin-flipping a seed and expanding it
  with a PRG into the weights) are replaced by weights supplied as inputs.
* **DKLPSS13, §5.1, Lemma 1** (correct, and sound except with probability $2 / p$) and **App. D.3**
  (its proof game): `macCheckSoundnessGame` and `macCheckSoundnessAdvGame` formalize the App. D.3
  game, and `eval_macCheckSoundnessGame_le` its $2 / p$ bound. As in App. D.3, tampering with the
  corrupt parties' MAC shares is absorbed into the adversarial shift (`deltaOpen` / `deltaShift`).

## Contents


1. **SPDZ Authenticated Secret Sharing (`AuthShare`):** represents an authenticated value
   $\langle a \rangle = (\delta, (a_0, \dots, a_{n-1}), (\gamma_0, \dots, \gamma_{n-1}))$ over
   `ZMod p` with reconstructed secret $a = \sum_i a_i$, MAC sum $\gamma = \sum_i \gamma_i$, and
   global MAC invariant `AuthShare.Valid alpha` ($\gamma = \alpha \cdot (a + \delta)$).
2. **Linear & Online Beaver Operations (`AuthShare.add`, `AuthShare.neg`, `AuthShare.sub`,
   `AuthShare.smul`, `AuthShare.addConst`, `AuthShare.mulOnline`):** local share addition,
   negation, subtraction, public scalar multiplication, public constant addition (updating party
   `0`'s value share and shifting the public modifier $\delta \mapsto \delta - e$), and online
   Beaver multiplication
   $\langle x \cdot y \rangle = e \cdot \langle a \rangle + d \cdot \langle b \rangle + \langle c
   \rangle + d \cdot e$, all preserving `AuthShare.Valid alpha`, matching
   `Cslib.Crypto.Protocols.MPC.Beaver.beaverMulShare` on each party's value share
   (`AuthShare.valShares_mulOnline_eq_beaverMulShare`), and reconstructing $x \cdot y$ when
   $d = x - a$, $e = y - b$, and $c = a \cdot b$ (`AuthShare.secret_mulOnline_eq_mul`).
3. **Batch `MACCheck` Protocol & Completeness (`OpenedValue`, `PartyCheckInput`, `ResidualOpening`,
   `checkResidual`, `macCheckProtocol`, `eval_snd_macCheckProtocol_eq_pure_true`):** two-round
   commit-then-open protocol over `CslibFrontier.Crypto.Protocols.MPC.Basic` and
   `CslibFrontier.Crypto.Protocols.MPC.Broadcast` checking a batch of $T$ publicly opened values via
   linear combination weights $e \in (\mathbb{Z}_p)^T$ supplied as inputs (steps 5–9 of
   [DamgardKellerLarraiaPastroSchollSmart2013], App. D.1, Fig. 10, adapted to the
   $\delta$-representation). Honest executions satisfy
   $\sum_i \sigma_i = 0$ (`sum_checkResidual_eq_zero`) and accept with probability `1`.
4. **Residual Cheating Equation & $2 / p$ Standalone Cheating-Equation Game Bound
   (`sum_checkResidual_eq_neg_mul`, `sum_checkResidual_add_eq_zero_iff`, `linearCombZeroGame`,
   `macCheckSoundnessGame`, `eval_macCheckSoundnessGame_le`, `eval_macCheckSoundnessAdvGame_le`):**
   for prime `p` and any nonzero vector of opening errors `err ≠ 0` (even against an adaptive
   residual shift `deltaShift : (Fin T → ZMod p) → ZMod p` chosen as a function of the public
   weights `e`, or generated from prior randomized adversary state `adv : ProbComp S` independent
   of `alpha`), the `MACCheck` cheating equation
   `alpha * linearCombAddHom err e = deltaShift e` (standalone game) holds with probability at
   most $2 / p$ ([DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1; App. D.3):
   - Stage 1 (`eval_linearCombZeroGame_eq`): $\Pr_e[\sum_\ell e_\ell \cdot \mathrm{err}_\ell = 0]
     = 1 / p$, proved via `Cslib.Probability.toOuterMeasure_uniform_linearComb_eq_zero`.
   - Stage 2 (`eval_macKey_guess_eq`, `eval_macKey_guess_le`): whenever
     $L = \sum_\ell e_\ell \cdot \mathrm{err}_\ell \neq 0$, a uniform key
     $\alpha \in \mathbb{Z}_p$ satisfies $\alpha \cdot L = \Delta(e)$ with probability $1 / p$,
     proved via `Cslib.Probability.toOuterMeasure_uniform_linearComb_eq` on `Unit`.

Scope note (`#5293`): `macCheckProtocol` is parameterized over an abstract deterministic
commitment map
`commit : ZMod p → Coins → Comm` (checking equality of Round-1 commitments and Round-2 openings);
weights are supplied as inputs (`PartyCheckInput.weights`) whose joint generation after the
openings is not modeled, `alpha` is not sampled by the protocol, and the `AddCommMonoid` structures
on `Coins`, `Comm`, and `ResidualOpening` are only used by the `broadcastSteps` combinator.
The games `macCheckSoundnessGame` and `macCheckSoundnessAdvGame` analyze the standalone algebraic
information-theoretic cheating equation given an independent uniform MAC key
$\alpha \in \mathbb{Z}_p$ and public weights $e \in (\mathbb{Z}_p)^T$. The game's $\alpha$ plays
the role of an honest party's key share $\alpha_H$, uniform and unknown to the adversary; the
corrupt parties' contribution $\alpha_C \cdot L$ is part of `deltaShift`. The games are analyzed
directly, not as an execution of `macCheckProtocol`, a computational commitment binding
reduction, a UC emulation proof, or a polynomial-time simulator certificate. Generalizing the
$2 / p$ bound to an arbitrary finite field and removing the `AddCommMonoid` requirement from
`broadcastSteps` are left as follow-ups (`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.secret`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.macSum`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.Valid`: SPDZ `⟨·⟩`-authenticated secret sharing and
  MAC invariant.
* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.add`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.neg`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.sub`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.smul`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.addConst`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.mulOnline`: homomorphic linear operations and online
  Beaver multiplication on authenticated shares, with `Vector`-backed `@[csimp]` compiler
  implementations (`addImpl`, `negImpl`, `subImpl`, `smulImpl`, `addConstImpl`, `mulOnlineImpl`,
  `tamperPartyImpl`) preventing exponential closure trees over `Fin n → ZMod p`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.tamperParty`: a corrupt party's additive tampering
  of its value and MAC shares.
* `Cslib.Crypto.Protocols.MPC.SPDZ.OpenedValue`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.PartyCheckInput`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.PartyCheckInput.AuthenticFor`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.PartyCheckInput.Honest`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.ResidualOpening`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.checkResidual`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.verifyResiduals`: batch `MACCheck` inputs, local residuals, and
  verification predicate.
* `Cslib.Crypto.Protocols.MPC.SPDZ.macCheckSchedule`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.macCheckProtocol`: two-round commit-then-open `MACCheck`
  protocol over `CslibFrontier.Crypto.Protocols.MPC.Basic`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.linearCombZeroGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.macCheckSoundnessGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.macCheckSoundnessAdvGame`: standalone `ProbComp`
  cheating-equation games.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.Valid.add`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.Valid.neg`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.Valid.sub`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.Valid.smul`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.Valid.addConst`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.Valid.mulOnline`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.valShares_mulOnline_eq_beaverMulShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.secret_mulOnline_eq_mul`: MAC-invariant preservation,
  value-share agreement with `Beaver.beaverMulShare`, and online product correctness.
* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare.valid_tamperParty_iff`: a valid share stays valid
  after party `i` adds `(δ_x, δ_t)` to its shares iff `α * δ_x = δ_t`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.sum_checkResidual_eq_zero`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_snd_macCheckProtocol_eq_pure_true`: honest completeness of
  batch `MACCheck`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.sum_checkResidual_eq_neg_mul`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.sum_checkResidual_add_eq_zero_iff`: algebraic residual identity
  and cheating equation for forged openings.
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_linearCombZeroGame_eq`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_linearCombZeroGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.probability_linearCombZeroGame_le`: Stage 1 weight-cancellation
  probability $1 / p$.
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macKey_guess_eq`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macKey_guess_le`: Stage 2 key-guessing probability
  (exact `1 / p` for `L ≠ 0`) and bound.
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macCheckSoundnessGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.probability_macCheckSoundnessGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macCheckSoundnessAdvGame_eq_bind`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macCheckSoundnessAdvGame_le`: concrete $2 / p$ bound and
  prior-adversary decomposition for the standalone `MACCheck` cheating-equation game.

## References

* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open scoped ENNReal NNReal

/-! ### SPDZ `⟨·⟩`-authenticated secret sharing and online operations -/

/-- SPDZ authenticated secret sharing `⟨a⟩ = (δ, (a_0, …, a_{n-1}), (γ_0, …, γ_{n-1}))` over
`ZMod p` among `n` parties ([DamgardPastroSmartZakarias2012]). -/
@[ext] structure AuthShare (p n : ℕ) where
  /-- Public modifier `δ` tracked identically by all parties. -/
  delta : ZMod p
  /-- Party `i`'s additive share `a_i` of the secret `a = ∑ i, a_i`. -/
  valShares : Fin n → ZMod p
  /-- Party `i`'s additive share `γ_i` of the MAC `γ(a) = ∑ i, γ_i`. -/
  macShares : Fin n → ZMod p
  deriving DecidableEq, Inhabited

namespace AuthShare

/-- Underlying secret `a = ∑ i, a_i` represented by `s`. -/
@[expose] def secret {p n : ℕ} (s : AuthShare p n) : ZMod p :=
  ∑ i : Fin n, s.valShares i

/-- Sum `γ(a) = ∑ i, γ_i` of all `n` parties' MAC shares. -/
@[expose] def macSum {p n : ℕ} (s : AuthShare p n) : ZMod p :=
  ∑ i : Fin n, s.macShares i

/-- Global SPDZ MAC relation `∑ i, γ_i = α * ((∑ i, a_i) + δ)` under global key `alpha : ZMod p`. -/
@[expose] def Valid {p n : ℕ} (alpha : ZMod p) (s : AuthShare p n) : Prop :=
  s.macSum = alpha * (s.secret + s.delta)

instance {p n : ℕ} (alpha : ZMod p) (s : AuthShare p n) : Decidable (s.Valid alpha) :=
  inferInstanceAs (Decidable (s.macSum = alpha * (s.secret + s.delta)))

private def ofFns {p n : ℕ} (delta : ZMod p) (vals macs : Fin n → ZMod p) : AuthShare p n :=
  let v : Vector (ZMod p) n := Vector.ofFn vals
  let g : Vector (ZMod p) n := Vector.ofFn macs
  ⟨delta, fun i => v[i.val], fun i => g[i.val]⟩

private theorem ofFns_eq {p n : ℕ} (delta : ZMod p) (vals macs : Fin n → ZMod p) :
    ofFns delta vals macs = ⟨delta, vals, macs⟩ := by
  ext i <;> simp [ofFns]

/-- Coordinatewise addition `⟨a⟩ + ⟨b⟩` of authenticated shares. -/
@[expose] def add {p n : ℕ} (s₁ s₂ : AuthShare p n) : AuthShare p n where
  delta := s₁.delta + s₂.delta
  valShares i := s₁.valShares i + s₂.valShares i
  macShares i := s₁.macShares i + s₂.macShares i

/-- Materialized `Vector`-backed compiler implementation of `AuthShare.add`. -/
def addImpl {p n : ℕ} (s₁ s₂ : AuthShare p n) : AuthShare p n :=
  ofFns (s₁.delta + s₂.delta)
    (fun i => s₁.valShares i + s₂.valShares i)
    (fun i => s₁.macShares i + s₂.macShares i)

/-- Compiled code replaces `AuthShare.add` with `AuthShare.addImpl`, preventing binary closure
trees over `Fin n → ZMod p`. -/
@[csimp] theorem add_eq_addImpl : @AuthShare.add = @AuthShare.addImpl :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => (ofFns_eq ..).symm

instance {p n : ℕ} : Add (AuthShare p n) := ⟨add⟩

/-- Coordinatewise negation `-⟨a⟩` of an authenticated share. -/
@[expose] def neg {p n : ℕ} (s : AuthShare p n) : AuthShare p n where
  delta := -s.delta
  valShares i := -s.valShares i
  macShares i := -s.macShares i

/-- Materialized `Vector`-backed compiler implementation of `AuthShare.neg`. -/
def negImpl {p n : ℕ} (s : AuthShare p n) : AuthShare p n :=
  ofFns (-s.delta) (fun i => -s.valShares i) (fun i => -s.macShares i)

/-- Compiled code replaces `AuthShare.neg` with `AuthShare.negImpl`. -/
@[csimp] theorem neg_eq_negImpl : @AuthShare.neg = @AuthShare.negImpl :=
  funext fun _ => funext fun _ => funext fun _ => (ofFns_eq ..).symm

instance {p n : ℕ} : Neg (AuthShare p n) := ⟨neg⟩

/-- Coordinatewise subtraction `⟨a⟩ - ⟨b⟩` of authenticated shares. -/
@[expose] def sub {p n : ℕ} (s₁ s₂ : AuthShare p n) : AuthShare p n where
  delta := s₁.delta - s₂.delta
  valShares i := s₁.valShares i - s₂.valShares i
  macShares i := s₁.macShares i - s₂.macShares i

/-- Materialized `Vector`-backed compiler implementation of `AuthShare.sub`. -/
def subImpl {p n : ℕ} (s₁ s₂ : AuthShare p n) : AuthShare p n :=
  ofFns (s₁.delta - s₂.delta)
    (fun i => s₁.valShares i - s₂.valShares i)
    (fun i => s₁.macShares i - s₂.macShares i)

/-- Compiled code replaces `AuthShare.sub` with `AuthShare.subImpl`, preventing binary closure
trees over `Fin n → ZMod p`. -/
@[csimp] theorem sub_eq_subImpl : @AuthShare.sub = @AuthShare.subImpl :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => (ofFns_eq ..).symm

instance {p n : ℕ} : Sub (AuthShare p n) := ⟨sub⟩

/-- Public scalar multiplication `c • ⟨a⟩` of an authenticated share by `c : ZMod p`. -/
@[expose] def smul {p n : ℕ} (c : ZMod p) (s : AuthShare p n) : AuthShare p n where
  delta := c * s.delta
  valShares i := c * s.valShares i
  macShares i := c * s.macShares i

/-- Materialized `Vector`-backed compiler implementation of `AuthShare.smul`. -/
def smulImpl {p n : ℕ} (c : ZMod p) (s : AuthShare p n) : AuthShare p n :=
  ofFns (c * s.delta) (fun i => c * s.valShares i) (fun i => c * s.macShares i)

/-- Compiled code replaces `AuthShare.smul` with `AuthShare.smulImpl`. -/
@[csimp] theorem smul_eq_smulImpl : @AuthShare.smul = @AuthShare.smulImpl :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => (ofFns_eq ..).symm

instance {p n : ℕ} : SMul (ZMod p) (AuthShare p n) := ⟨smul⟩

/-- Addition of a public constant `e : ZMod p` to `⟨a⟩` ([DamgardPastroSmartZakarias2012]):
party `0` adds `e` to its value share while the public modifier shifts to `δ - e`, leaving all
MAC shares unchanged. -/
@[expose] def addConst {p n : ℕ} (e : ZMod p) (s : AuthShare p n) : AuthShare p n where
  delta := s.delta - e
  valShares i := if i.val = 0 then s.valShares i + e else s.valShares i
  macShares := s.macShares

/-- Materialized `Vector`-backed compiler implementation of `AuthShare.addConst`. -/
def addConstImpl {p n : ℕ} (e : ZMod p) (s : AuthShare p n) : AuthShare p n :=
  ofFns (s.delta - e)
    (fun i => if i.val = 0 then s.valShares i + e else s.valShares i)
    s.macShares

/-- Compiled code replaces `AuthShare.addConst` with `AuthShare.addConstImpl`. -/
@[csimp] theorem addConst_eq_addConstImpl : @AuthShare.addConst = @AuthShare.addConstImpl :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => (ofFns_eq ..).symm

/-- SPDZ online Beaver multiplication `⟨x * y⟩ = e • ⟨a⟩ + d • ⟨b⟩ + ⟨c⟩ + d * e` given
authenticated Beaver triple `⟨a⟩, ⟨b⟩, ⟨c⟩` and public masked openings `d` (claimed `x - a`)
and `e` (claimed `y - b`) ([DamgardPastroSmartZakarias2012]). The opened scalars `d` and `e` are
audited in batch by `MACCheck`. -/
@[expose] def mulOnline {p n : ℕ} (sa sb sc : AuthShare p n) (d e : ZMod p) : AuthShare p n :=
  addConst (d * e) ((e • sa + d • sb) + sc)

/-- Single-pass materialized `Vector`-backed compiler implementation of `AuthShare.mulOnline`. -/
def mulOnlineImpl {p n : ℕ} (sa sb sc : AuthShare p n) (d e : ZMod p) : AuthShare p n :=
  ofFns (((e * sa.delta + d * sb.delta) + sc.delta) - d * e)
    (fun i =>
      let base := (e * sa.valShares i + d * sb.valShares i) + sc.valShares i
      if i.val = 0 then base + d * e else base)
    (fun i => (e * sa.macShares i + d * sb.macShares i) + sc.macShares i)

/-- Compiled code replaces `AuthShare.mulOnline` with `AuthShare.mulOnlineImpl`. -/
@[csimp] theorem mulOnline_eq_mulOnlineImpl : @AuthShare.mulOnline = @AuthShare.mulOnlineImpl := by
  funext p n sa sb sc d e
  rw [mulOnlineImpl, ofFns_eq]
  rfl

@[simp] theorem secret_add {p n : ℕ} (s₁ s₂ : AuthShare p n) :
    (s₁ + s₂).secret = s₁.secret + s₂.secret :=
  Finset.sum_add_distrib

@[simp] theorem macSum_add {p n : ℕ} (s₁ s₂ : AuthShare p n) :
    (s₁ + s₂).macSum = s₁.macSum + s₂.macSum :=
  Finset.sum_add_distrib

@[simp] theorem delta_add {p n : ℕ} (s₁ s₂ : AuthShare p n) :
    (s₁ + s₂).delta = s₁.delta + s₂.delta := rfl

@[simp] theorem secret_neg {p n : ℕ} (s : AuthShare p n) :
    (-s).secret = -s.secret :=
  Finset.sum_neg_distrib ..

@[simp] theorem macSum_neg {p n : ℕ} (s : AuthShare p n) :
    (-s).macSum = -s.macSum :=
  Finset.sum_neg_distrib ..

@[simp] theorem delta_neg {p n : ℕ} (s : AuthShare p n) :
    (-s).delta = -s.delta := rfl

@[simp] theorem secret_sub {p n : ℕ} (s₁ s₂ : AuthShare p n) :
    (s₁ - s₂).secret = s₁.secret - s₂.secret :=
  Finset.sum_sub_distrib _ _

@[simp] theorem macSum_sub {p n : ℕ} (s₁ s₂ : AuthShare p n) :
    (s₁ - s₂).macSum = s₁.macSum - s₂.macSum :=
  Finset.sum_sub_distrib _ _

@[simp] theorem delta_sub {p n : ℕ} (s₁ s₂ : AuthShare p n) :
    (s₁ - s₂).delta = s₁.delta - s₂.delta := rfl

@[simp] theorem secret_smul {p n : ℕ} (c : ZMod p) (s : AuthShare p n) :
    (c • s).secret = c * s.secret :=
  (Finset.mul_sum ..).symm

@[simp] theorem macSum_smul {p n : ℕ} (c : ZMod p) (s : AuthShare p n) :
    (c • s).macSum = c * s.macSum :=
  (Finset.mul_sum ..).symm

@[simp] theorem delta_smul {p n : ℕ} (c : ZMod p) (s : AuthShare p n) :
    (c • s).delta = c * s.delta := rfl

@[simp] theorem secret_addConst {p n : ℕ} [NeZero n] (e : ZMod p) (s : AuthShare p n) :
    (addConst e s).secret = s.secret + e := by
  simp only [secret, addConst, Fin.val_eq_zero_iff, Finset.sum_ite, Finset.filter_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_singleton, Finset.filter_ne']
  rw [add_right_comm, Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]

@[simp] theorem macSum_addConst {p n : ℕ} (e : ZMod p) (s : AuthShare p n) :
    (addConst e s).macSum = s.macSum := rfl

@[simp] theorem delta_addConst {p n : ℕ} (e : ZMod p) (s : AuthShare p n) :
    (addConst e s).delta = s.delta - e := rfl

/-- `Valid alpha` is preserved under share addition `s₁ + s₂`. -/
theorem Valid.add {p n : ℕ} {alpha : ZMod p} {s₁ s₂ : AuthShare p n}
    (h₁ : s₁.Valid alpha) (h₂ : s₂.Valid alpha) :
    (s₁ + s₂).Valid alpha := by
  grind [Valid, macSum_add, secret_add, delta_add]

/-- `Valid alpha` is preserved under share negation `-s`. -/
theorem Valid.neg {p n : ℕ} {alpha : ZMod p} {s : AuthShare p n}
    (hs : s.Valid alpha) :
    (-s).Valid alpha := by
  grind [Valid, macSum_neg, secret_neg, delta_neg]

/-- `Valid alpha` is preserved under share subtraction `s₁ - s₂`. -/
theorem Valid.sub {p n : ℕ} {alpha : ZMod p} {s₁ s₂ : AuthShare p n}
    (h₁ : s₁.Valid alpha) (h₂ : s₂.Valid alpha) :
    (s₁ - s₂).Valid alpha := by
  grind [Valid, macSum_sub, secret_sub, delta_sub]

/-- `Valid alpha` is preserved under public scalar multiplication `c • s`. -/
theorem Valid.smul {p n : ℕ} {alpha : ZMod p} (c : ZMod p) {s : AuthShare p n}
    (hs : s.Valid alpha) :
    (c • s).Valid alpha := by
  grind [Valid, macSum_smul, secret_smul, delta_smul]

/-- `Valid alpha` is preserved under public constant addition `addConst e s` (`n > 0`). -/
theorem Valid.addConst {p n : ℕ} [NeZero n] {alpha : ZMod p} (e : ZMod p) {s : AuthShare p n}
    (hs : s.Valid alpha) :
    (addConst e s).Valid alpha := by
  grind [Valid, macSum_addConst, secret_addConst, delta_addConst]

/-- `Valid alpha` is preserved by `mulOnline` (`n > 0`) whenever the triple shares `sa, sb, sc`
satisfy `Valid alpha` (even for arbitrary candidate public openings `d, e`). -/
theorem Valid.mulOnline {p n : ℕ} [NeZero n] {alpha : ZMod p}
    {sa sb sc : AuthShare p n} (d e : ZMod p)
    (ha : sa.Valid alpha) (hb : sb.Valid alpha) (hc : sc.Valid alpha) :
    (mulOnline sa sb sc d e).Valid alpha :=
  Valid.addConst (d * e) (((Valid.smul e ha).add (Valid.smul d hb)).add hc)

/-- Corrupt party `i` submits tampered shares: it adds `δ_x` to its value share `a_i` and `δ_t` to
its MAC share `γ_i`, leaving the public modifier `δ` and every other party's shares unchanged. -/
@[expose] def tamperParty {p n : ℕ} (s : AuthShare p n) (i : Fin n) (δ_x δ_t : ZMod p) :
    AuthShare p n where
  delta := s.delta
  valShares := s.valShares + Pi.single i δ_x
  macShares := s.macShares + Pi.single i δ_t

/-- Materialized `Vector`-backed compiler implementation of `AuthShare.tamperParty`. -/
def tamperPartyImpl {p n : ℕ} (s : AuthShare p n) (i : Fin n) (δ_x δ_t : ZMod p) :
    AuthShare p n :=
  ofFns s.delta
    (fun j => if j = i then s.valShares j + δ_x else s.valShares j)
    (fun j => if j = i then s.macShares j + δ_t else s.macShares j)

/-- Compiled code replaces `AuthShare.tamperParty` with `AuthShare.tamperPartyImpl`. -/
@[csimp] theorem tamperParty_eq_tamperPartyImpl :
    @AuthShare.tamperParty = @AuthShare.tamperPartyImpl := by
  funext p n s i δ_x δ_t
  rw [tamperPartyImpl, ofFns_eq]
  ext j
  · rfl
  · by_cases hj : j = i <;> simp [tamperParty, hj]
  · by_cases hj : j = i <;> simp [tamperParty, hj]

@[simp] theorem secret_tamperParty {p n : ℕ} (s : AuthShare p n) (i : Fin n) (δ_x δ_t : ZMod p) :
    (s.tamperParty i δ_x δ_t).secret = s.secret + δ_x := by
  simp [tamperParty, secret, Finset.sum_add_distrib]

@[simp] theorem macSum_tamperParty {p n : ℕ} (s : AuthShare p n) (i : Fin n) (δ_x δ_t : ZMod p) :
    (s.tamperParty i δ_x δ_t).macSum = s.macSum + δ_t := by
  simp [tamperParty, macSum, Finset.sum_add_distrib]

@[simp] theorem delta_tamperParty {p n : ℕ} (s : AuthShare p n) (i : Fin n) (δ_x δ_t : ZMod p) :
    (s.tamperParty i δ_x δ_t).delta = s.delta :=
  rfl

/-- **Single-share MAC check characterization:** when `s` is valid under `α`, party `i`'s tampered
submission `(a_i + δ_x, γ_i + δ_t)` is valid under `α` if and only if `α * δ_x = δ_t`. -/
theorem valid_tamperParty_iff {p n : ℕ} {alpha : ZMod p} {s : AuthShare p n} (hs : s.Valid alpha)
    (i : Fin n) (δ_x δ_t : ZMod p) :
    (s.tamperParty i δ_x δ_t).Valid alpha ↔ alpha * δ_x = δ_t := by
  grind [Valid, macSum_tamperParty, secret_tamperParty, delta_tamperParty]

/-- Each party `i`'s value share in `mulOnline` agrees with `Beaver.beaverMulShare` applied to
the party's value-share triple `⟨sa.valShares i, sb.valShares i, sc.valShares i⟩`. -/
theorem valShares_mulOnline_eq_beaverMulShare {p n : ℕ}
    (sa sb sc : AuthShare p n) (d e : ZMod p) (i : Fin n) :
    (mulOnline sa sb sc d e).valShares i =
      beaverMulShare i (d, e) ⟨sa.valShares i, sb.valShares i, sc.valShares i⟩ := by
  change (if i.val = 0 then ((e * sa.valShares i + d * sb.valShares i) + sc.valShares i) + d * e
      else (e * sa.valShares i + d * sb.valShares i) + sc.valShares i) =
    (if i.val = 0 then d * e else 0) + d * sb.valShares i + e * sa.valShares i + sc.valShares i
  split_ifs <;> ring

/-- Reconstructed secret of `mulOnline` before substituting `d` and `e`. -/
@[simp] theorem secret_mulOnline {p n : ℕ} [NeZero n]
    (sa sb sc : AuthShare p n) (d e : ZMod p) :
    (mulOnline sa sb sc d e).secret =
      e * sa.secret + d * sb.secret + sc.secret + d * e := by
  simp [mulOnline]

/-- Online multiplication correctness ([DamgardPastroSmartZakarias2012]): when the public
openings satisfy `d = sx.secret - sa.secret` and `e = sy.secret - sb.secret` and the triple
satisfies `sc.secret = sa.secret * sb.secret`, `mulOnline` reconstructs `sx.secret * sy.secret`. -/
theorem secret_mulOnline_eq_mul {p n : ℕ} [NeZero n]
    (sx sy sa sb sc : AuthShare p n) (d e : ZMod p)
    (hd : d = sx.secret - sa.secret) (he : e = sy.secret - sb.secret)
    (hc : sc.secret = sa.secret * sb.secret) :
    (mulOnline sa sb sc d e).secret = sx.secret * sy.secret := by
  grind [secret_mulOnline]

end AuthShare

/-! ### Batch `MACCheck` data structures, residual equations, and commit-then-open protocol -/

/-- Publicly opened value `(a'_ℓ, δ_ℓ)` audited during SPDZ `MACCheck`. -/
@[ext] structure OpenedValue (p : ℕ) where
  /-- Claimed public value `a'_ℓ` reconstructed by opening `⟨a_ℓ⟩`. -/
  value : ZMod p
  /-- Public modifier `δ_ℓ` associated with `⟨a_ℓ⟩`. -/
  delta : ZMod p
  deriving DecidableEq, Inhabited, Repr

/-- Party `i`'s local input to a batch `MACCheck` over `T` opened values
([DamgardKellerLarraiaPastroSchollSmart2013], App. D.1, Fig. 10). -/
@[ext] structure PartyCheckInput (p T : ℕ) where
  /-- The `T` publicly opened values and modifiers `(a'_ℓ, δ_ℓ)`. -/
  opened : Fin T → OpenedValue p
  /-- Party `i`'s local MAC shares `γ(a_ℓ)_i` for `ℓ : Fin T`. -/
  macShares : Fin T → ZMod p
  /-- Party `i`'s additive share `α_i` of the global MAC key `α = ∑ i, α_i`. -/
  keyShare : ZMod p
  /-- Public random linear-combination weights `(e_0, …, e_{T-1})`. -/
  weights : Fin T → ZMod p
  deriving DecidableEq, Inhabited

/-- Round-2 opening message `(σ_j, decommit_j)` broadcast by party `j` in `macCheckProtocol`. -/
@[ext] structure ResidualOpening (p : ℕ) (Coins : Type) where
  /-- Party `j`'s claimed residual share `σ_j`. -/
  sigma : ZMod p
  /-- Decommitment randomness matching party `j`'s Round-1 commitment. -/
  decommit : Coins
  deriving DecidableEq, Inhabited

/-- Equivalence between `ResidualOpening p Coins` and `ZMod p × Coins`, used to transport
`AddCommMonoid` from `ZMod p × Coins` for `broadcastSteps`. -/
@[expose] def ResidualOpening.equivProd (p : ℕ) (Coins : Type) :
    ResidualOpening p Coins ≃ ZMod p × Coins where
  toFun u := (u.sigma, u.decommit)
  invFun | (sigma, decommit) => ⟨sigma, decommit⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {p : ℕ} {Coins : Type} [AddCommMonoid Coins] :
    AddCommMonoid (ResidualOpening p Coins) :=
  (ResidualOpening.equivProd p Coins).addCommMonoid

/-- Party `i`'s local `MACCheck` residual share
`σ_i = (∑ ℓ, e_ℓ * γ(a_ℓ)_i) - α_i * (∑ ℓ, e_ℓ * (a'_ℓ + δ_ℓ))`: an adaptation of the check
`σ_i = γ_i - α_i * a` of [DamgardKellerLarraiaPastroSchollSmart2013] (App. D.1, Fig. 10) to the
`δ`-representation of [DamgardPastroSmartZakarias2012]; at `δ = 0` it is the source check. -/
@[expose] def checkResidual {p T : ℕ} (inp : PartyCheckInput p T) : ZMod p :=
  (∑ l : Fin T, inp.weights l * inp.macShares l) -
    inp.keyShare * ∑ l : Fin T, inp.weights l * ((inp.opened l).value + (inp.opened l).delta)

/-- Verify that every party's Round-2 residual opening matches its Round-1 commitment and that the
opened residual shares sum to `0` ([DamgardKellerLarraiaPastroSchollSmart2013], App. D.1,
Fig. 10). -/
@[expose] def verifyResiduals {p n : ℕ} {Coins Comm : Type} [DecidableEq Comm]
    (commit : ZMod p → Coins → Comm)
    (commits : Fin n → Comm) (openings : Fin n → ResidualOpening p Coins) : Bool :=
  decide ((∀ j : Fin n, commit (openings j).sigma (openings j).decommit = commits j) ∧
    (∑ j : Fin n, (openings j).sigma) = 0)

/-- Predicate stating that `inp : Fin n → PartyCheckInput p T` arises from validly authenticated
shares `shares : Fin T → AuthShare p n` under global key `alpha = ∑ i, α_i` with common public
`opened` values and common public `weights` `e` (allowing `opened` to differ from the true secrets
by `err_ℓ = (opened ℓ).value - (shares ℓ).secret`). Following
[DamgardKellerLarraiaPastroSchollSmart2013], App. D.3, tampering with the corrupt parties' MAC
shares is not modeled here; it is absorbed into the adversarial shift `deltaOpen` /
`deltaShift`. -/
structure PartyCheckInput.AuthenticFor {p n T : ℕ} (alpha : ZMod p)
    (shares : Fin T → AuthShare p n) (opened : Fin T → OpenedValue p)
    (e : Fin T → ZMod p) (inp : Fin n → PartyCheckInput p T) : Prop where
  /-- Every party sees the same public opened values `opened`. -/
  opened_eq : ∀ i, (inp i).opened = opened
  /-- Every party uses the same public random weights `e`. -/
  weights_eq : ∀ i, (inp i).weights = e
  /-- Every party holds its corresponding MAC share of each `shares ℓ`. -/
  macShares_eq : ∀ i l, (inp i).macShares l = (shares l).macShares i
  /-- Each public modifier `(opened ℓ).delta` matches `(shares ℓ).delta`. -/
  delta_eq : ∀ l, (opened l).delta = (shares l).delta
  /-- The key shares sum to the global MAC key `alpha`. -/
  sum_keyShare : (∑ i : Fin n, (inp i).keyShare) = alpha
  /-- Each authenticated share in the batch satisfies the SPDZ MAC invariant under `alpha`. -/
  valid_shares : ∀ l, (shares l).Valid alpha

/-- Predicate stating that `inp` is a completely honest `MACCheck` instance in which every opened
value `(opened ℓ).value` equals the true shared secret `(shares ℓ).secret`. -/
structure PartyCheckInput.Honest {p n T : ℕ} (alpha : ZMod p)
    (shares : Fin T → AuthShare p n) (opened : Fin T → OpenedValue p)
    (e : Fin T → ZMod p) (inp : Fin n → PartyCheckInput p T) : Prop extends
    PartyCheckInput.AuthenticFor alpha shares opened e inp where
  /-- Every opened value equals the true secret `(shares ℓ).secret`. -/
  value_eq : ∀ l, (opened l).value = (shares l).secret

/-- Core algebraic residual identity of SPDZ `MACCheck` (the `δ`-adapted check of
[DamgardKellerLarraiaPastroSchollSmart2013], App. D.1, Fig. 10): when `inp` is authenticated
for `shares` with claimed public openings `opened`,
`∑ i, checkResidual (inp i) = - alpha * ∑ ℓ, e_ℓ * ((opened ℓ).value - (shares ℓ).secret)`. -/
theorem sum_checkResidual_eq_neg_mul {p n T : ℕ} {alpha : ZMod p}
    {shares : Fin T → AuthShare p n} {opened : Fin T → OpenedValue p}
    {e : Fin T → ZMod p} {inp : Fin n → PartyCheckInput p T}
    (hauth : PartyCheckInput.AuthenticFor alpha shares opened e inp) :
    (∑ i : Fin n, checkResidual (inp i)) =
      -alpha * linearCombAddHom (fun l => (opened l).value - (shares l).secret) e := by
  have hvalid (l : Fin T) : ∑ i : Fin n, (shares l).macShares i =
      alpha * ((shares l).secret + (shares l).delta) := hauth.valid_shares l
  simp only [checkResidual, Finset.sum_sub_distrib, linearCombAddHom_apply,
    hauth.weights_eq, hauth.opened_eq, hauth.delta_eq, hauth.macShares_eq,
    ← Finset.sum_mul, hauth.sum_keyShare]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hvalid]
  sum_ring

/-- Honest completeness of `checkResidual`: when all opened values match the true secrets, the
parties' residuals sum to `0`. -/
theorem sum_checkResidual_eq_zero {p n T : ℕ} {alpha : ZMod p}
    {shares : Fin T → AuthShare p n} {opened : Fin T → OpenedValue p}
    {e : Fin T → ZMod p} {inp : Fin n → PartyCheckInput p T}
    (hhon : PartyCheckInput.Honest alpha shares opened e inp) :
    (∑ i : Fin n, checkResidual (inp i)) = 0 := by
  simp [sum_checkResidual_eq_neg_mul hhon.toAuthenticFor, hhon.value_eq]

/-- Cheating equation equivalence ([DamgardKellerLarraiaPastroSchollSmart2013], App. D.3): adding an
adversarial residual shift `deltaOpen` to the honest residual sum yields `0` if and only if
`alpha * linearCombAddHom err e = deltaOpen`. -/
theorem sum_checkResidual_add_eq_zero_iff {p n T : ℕ} {alpha : ZMod p}
    {shares : Fin T → AuthShare p n} {opened : Fin T → OpenedValue p}
    {e : Fin T → ZMod p} {inp : Fin n → PartyCheckInput p T}
    (hauth : PartyCheckInput.AuthenticFor alpha shares opened e inp) (deltaOpen : ZMod p) :
    (∑ i : Fin n, checkResidual (inp i)) + deltaOpen = 0 ↔
      alpha * linearCombAddHom (fun l => (opened l).value - (shares l).secret) e = deltaOpen := by
  grind [sum_checkResidual_eq_neg_mul hauth]

/-- Schedule for the two-round commit-then-open `macCheckProtocol`: Round 1 broadcasts commitments
`Comm` and Round 2 broadcasts `ResidualOpening p Coins`. -/
@[expose, reducible] def macCheckSchedule (p n : ℕ) (Coins Comm : Type) : Schedule n noOracleSpec :=
  allToAllSchedule n (spec := noOracleSpec) Comm ++
    allToAllSchedule n (spec := noOracleSpec) (ResidualOpening p Coins)

/-- Two-round commit-then-open `MACCheck` protocol over `CslibFrontier.Crypto.Protocols.MPC.Basic`,
modeling steps 5–9 of [DamgardKellerLarraiaPastroSchollSmart2013], App. D.1, Fig. 10 (steps 1–4,
which coin-flip a seed and expand it with a PRG into the weights, are replaced by the input
weights `PartyCheckInput.weights`), with the residual adapted to the `δ`-representation:
1. Each party `i` samples commitment coins `r_i ← sampleCoins`, computes `σ_i = checkResidual`,
   and broadcasts `commit σ_i r_i` in Round 1.
2. Each party `i` broadcasts `⟨σ_i, r_i⟩ : ResidualOpening p Coins` in Round 2.
3. Each party outputs `verifyResiduals commit commits openings`. -/
@[expose] def macCheckProtocol (p n T : ℕ) {Coins Comm : Type}
    [AddCommMonoid Coins] [AddCommMonoid Comm] [DecidableEq Comm]
    (sampleCoins : ProbComp Coins) (commit : ZMod p → Coins → Comm) :
    Protocol n noOracleSpec (macCheckSchedule p n Coins Comm)
      (fun _ => PartyCheckInput p T) (fun _ => Coins) (fun _ => Bool) where
  sampleCoins _ := sampleCoins
  steps :=
    Steps.append
      (broadcastSteps n (spec := noOracleSpec)
        (State := fun _ => PartyCheckInput p T × Coins)
        (Out := fun _ => (PartyCheckInput p T × Coins) × (Fin n → Comm))
        (fun _ (inp_i, r_i) => commit (checkResidual inp_i) r_i)
        (fun _ st commits => (st, commits)))
      (broadcastSteps n (spec := noOracleSpec)
        (State := fun _ => (PartyCheckInput p T × Coins) × (Fin n → Comm))
        (Out := fun _ => Bool)
        (fun _ ((inp_i, r_i), _) => (⟨checkResidual inp_i, r_i⟩ : ResidualOpening p Coins))
        (fun _ (_, commits) openings => verifyResiduals commit commits openings))

/-- Honest completeness of `macCheckProtocol`: for every commitment scheme `(sampleCoins, commit)`
and every honest `PartyCheckInput.Honest` batch, all `n` parties output `true` with probability `1`.
-/
theorem eval_snd_macCheckProtocol_eq_pure_true {p n T : ℕ} {Coins Comm : Type}
    [AddCommMonoid Coins] [AddCommMonoid Comm] [DecidableEq Comm]
    (sampleCoins : ProbComp Coins) (commit : ZMod p → Coins → Comm)
    {alpha : ZMod p} {shares : Fin T → AuthShare p n}
    {opened : Fin T → OpenedValue p} {e : Fin T → ZMod p}
    {inp : Fin n → PartyCheckInput p T}
    (hhon : PartyCheckInput.Honest alpha shares opened e inp) :
    ((macCheckProtocol p n T sampleCoins commit).evalWith noOracleWorld inp).map Prod.snd =
      PMF.pure (fun _ => true) := by
  rw [Protocol.evalWith_eq, PMF.map_bind]
  convert PMF.bind_const _ (PMF.pure (fun _ : Fin n => true)) with r
  simp [macCheckProtocol, Steps.evalWith_append, evalWith_broadcastSteps, outputAt_broadcastSteps,
    Protocol.outputOfView, Steps.outputAt_append, verifyResiduals,
    sum_checkResidual_eq_zero hhon]

/-! ### Concrete $2 / p$ bound for the standalone `MACCheck` cheating-equation game -/

/-- Stage-1 `ProbComp` game testing whether random weights `e ← $ᵗ (Fin T → ZMod p)`
annihilate a fixed nonzero error vector `err : Fin T → ZMod p`. -/
@[expose] noncomputable def linearCombZeroGame (p T : ℕ) [NeZero p] (err : Fin T → ZMod p) :
    ProbComp Bool := do
  let e ← $ᵗ (Fin T → ZMod p)
  return decide (linearCombAddHom err e = 0)

/-- Standalone `MACCheck` cheating-equation game, the game from the proof of
[DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1 (App. D.3):
samples an independent uniform MAC key `alpha ← $ᵗ ZMod p` and public weights
`e ← $ᵗ (Fin T → ZMod p)`, and tests whether the adversary's (possibly `e`-adaptive)
residual shift `deltaShift e` satisfies the cheating equation
`alpha * linearCombAddHom err e = deltaShift e`. -/
@[expose] noncomputable def macCheckSoundnessGame (p T : ℕ) [NeZero p]
    (err : Fin T → ZMod p) (deltaShift : (Fin T → ZMod p) → ZMod p) : ProbComp Bool := do
  let alpha ← $ᵗ ZMod p
  let e ← $ᵗ (Fin T → ZMod p)
  return decide (alpha * linearCombAddHom err e = deltaShift e)

/-- Stateful randomized-adversary standalone `MACCheck` cheating-equation game (the game of
[DamgardKellerLarraiaPastroSchollSmart2013], App. D.3, paralleling
`CslibFrontier.Crypto.Protocols.VOLE.MulCheck`): an arbitrary prior computation `adv : ProbComp S`
selects state `s` determining both the opening error vector `err s` and the `e`-adaptive shift
`deltaShift s` before the independent key `alpha` is sampled, winning if `err s ≠ 0` and
`alpha * linearCombAddHom (err s) e = deltaShift s e`. -/
@[expose] noncomputable def macCheckSoundnessAdvGame (p T : ℕ) [NeZero p] {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod p)
    (deltaShift : S → (Fin T → ZMod p) → ZMod p) : ProbComp Bool := do
  let s ← adv
  let alpha ← $ᵗ ZMod p
  let e ← $ᵗ (Fin T → ZMod p)
  return decide (err s ≠ 0 ∧ alpha * linearCombAddHom (err s) e = deltaShift s e)

/-- Stage 1 exact probability: for prime `p` and `err ≠ 0`, `linearCombZeroGame p T err` outputs
`true` with exact probability `p⁻¹` (via `toOuterMeasure_uniform_linearComb_eq_zero`). -/
theorem eval_linearCombZeroGame_eq {p T : ℕ} [Fact (Nat.Prime p)]
    {err : Fin T → ZMod p} (herr : err ≠ 0) :
    (ProbComp.eval (linearCombZeroGame p T err)) true = (p : ℝ≥0∞)⁻¹ := by
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp herr
  simp only [linearCombZeroGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    Cslib.Probability.PMF.map_decide_apply_true, linearCombAddHom_apply,
    toOuterMeasure_uniform_linearComb_eq_zero hl₀, ZMod.card, one_div]

/-- Stage 1 upper bound in `ℝ≥0∞`. -/
theorem eval_linearCombZeroGame_le {p T : ℕ} [Fact (Nat.Prime p)]
    {err : Fin T → ZMod p} (herr : err ≠ 0) :
    (ProbComp.eval (linearCombZeroGame p T err)) true ≤ (p : ℝ≥0∞)⁻¹ :=
  (eval_linearCombZeroGame_eq herr).le

/-- Stage 1 real-valued probability bound `≤ 1 / p`. -/
theorem probability_linearCombZeroGame_le {p T : ℕ} [Fact (Nat.Prime p)]
    {err : Fin T → ZMod p} (herr : err ≠ 0) :
    Pr[linearCombZeroGame p T err] ≤ 1 / p := by
  rw [eval_linearCombZeroGame_eq herr, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Stage-2 exact key-guessing probability: for any `L ≠ 0` and `d : ZMod p`, a uniform key
`alpha : ZMod p` satisfies `alpha * L = d` with probability exactly `p⁻¹` (via
`toOuterMeasure_uniform_linearComb_eq` on `Unit`). -/
theorem eval_macKey_guess_eq {p : ℕ} [Fact (Nat.Prime p)] {L : ZMod p} (hL : L ≠ 0)
    (d : ZMod p) :
    ((PMF.uniformOfFintype (ZMod p)).map fun alpha => decide (alpha * L = d)) true =
      (p : ℝ≥0∞)⁻¹ := by
  simp [← eq_mul_inv_iff_mul_eq₀ hL]

/-- Stage-2 pointwise key-guessing bound: for any `L, d : ZMod p`, a uniform key `alpha : ZMod p`
satisfies `alpha * L = d` with probability at most `(if L = 0 then 1 else 0) + p⁻¹` (the
`L ≠ 0` branch is `eval_macKey_guess_eq`). -/
theorem eval_macKey_guess_le {p : ℕ} [Fact (Nat.Prime p)] (L d : ZMod p) :
    ((PMF.uniformOfFintype (ZMod p)).map fun alpha => decide (alpha * L = d)) true ≤
      (if L = 0 then (1 : ℝ≥0∞) else 0) + (p : ℝ≥0∞)⁻¹ := by
  by_cases hL : L = 0
  · simpa only [hL, ↓reduceIte] using (PMF.coe_le_one _ _).trans le_self_add
  · simpa only [hL, ↓reduceIte, zero_add] using (eval_macKey_guess_eq hL d).le

/-- Concrete $2 / p$ bound for the standalone `MACCheck` cheating-equation game
([DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1; App. D.3): for prime `p`, any
nonzero opening error vector `err ≠ 0`, and any `e`-adaptive residual shift `deltaShift`,
`macCheckSoundnessGame p T err deltaShift` outputs `true` with probability at most `2 / p`. -/
theorem eval_macCheckSoundnessGame_le {p T : ℕ} [Fact (Nat.Prime p)]
    {err : Fin T → ZMod p} (herr : err ≠ 0)
    (deltaShift : (Fin T → ZMod p) → ZMod p) :
    (ProbComp.eval (macCheckSoundnessGame p T err deltaShift)) true ≤ 2 / (p : ℝ≥0∞) := by
  simp only [macCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_comm, ← PMF.toOuterMeasure_apply_singleton]
  refine (toOuterMeasure_uniform_linearBatch_le err (Function.ne_iff.mp herr) _ {true}
    (ε := (p : ℝ≥0∞)⁻¹) fun e he => ?_).trans ?_
  · simpa only [PMF.toOuterMeasure_apply_singleton, linearCombAddHom_apply, PMF.map,
      Function.comp_def] using (eval_macKey_guess_eq he (deltaShift e)).le
  · rw [ZMod.card, div_eq_mul_inv, two_mul]
    exact add_le_add_right ((mul_le_mul_left tsub_le_self _).trans_eq (one_mul _)) _

/-- Real-valued `2 / p` bound for `macCheckSoundnessGame`. -/
theorem probability_macCheckSoundnessGame_le {p T : ℕ} [Fact (Nat.Prime p)]
    {err : Fin T → ZMod p} (herr : err ≠ 0)
    (deltaShift : (Fin T → ZMod p) → ZMod p) :
    Pr[macCheckSoundnessGame p T err deltaShift] ≤ 2 / p := by
  have : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  ennreal_to_real using eval_macCheckSoundnessGame_le herr deltaShift

/-- Evaluating `macCheckSoundnessAdvGame` decomposes as sampling `s ← adv`, returning `false` when
`err s = 0` and running `macCheckSoundnessGame` otherwise. -/
theorem eval_macCheckSoundnessAdvGame_eq_bind {p T : ℕ} [NeZero p] {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod p)
    (deltaShift : S → (Fin T → ZMod p) → ZMod p) :
    ProbComp.eval (macCheckSoundnessAdvGame p T adv err deltaShift) =
      (ProbComp.eval adv).bind fun s =>
        if err s = 0 then PMF.pure false
        else ProbComp.eval (macCheckSoundnessGame p T (err s) (deltaShift s)) := by
  rw [macCheckSoundnessAdvGame, ProbComp.eval_bind]
  congr 1 with s : 1
  by_cases herr : err s = 0
  · simp [herr, ProbComp.eval_bind, PMF.bind_const, -bind_pure_comp]
  · simp [herr, macCheckSoundnessGame]

/-- Standalone `MACCheck` cheating-equation bound against any prior randomized adversary
`adv : ProbComp S` that selects state `s` (fixing `err s` and `deltaShift s`) before the
independent uniform key `alpha : ZMod p` is sampled. -/
theorem eval_macCheckSoundnessAdvGame_le {p T : ℕ} [Fact (Nat.Prime p)] {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod p)
    (deltaShift : S → (Fin T → ZMod p) → ZMod p) :
    (ProbComp.eval (macCheckSoundnessAdvGame p T adv err deltaShift)) true ≤ 2 / (p : ℝ≥0∞) := by
  rw [eval_macCheckSoundnessAdvGame_eq_bind]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun s _ => ?_
  by_cases herr : err s = 0
  · simp [herr]
  · simpa [herr] using eval_macCheckSoundnessGame_le herr (deltaShift s)

end Cslib.Crypto.Protocols.MPC.SPDZ
