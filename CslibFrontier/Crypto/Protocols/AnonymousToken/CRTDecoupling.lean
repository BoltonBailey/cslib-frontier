/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTHazard
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.UntilBad
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Non-black-box `G8 → G8.5` CRT witness-reuse decoupling for VOLE-ACT

This module formalizes the non-black-box CRT witness-reuse decoupling hop (`G8 → G8.5`, where `G8`
follows `[BaumEtAl2026FAEST]` §10.10 Theorem 10.42 and `G8.5` is this library's intermediate hop)
as a standalone concrete finite query-bounded step (`#7068`). Given `qTok` non-adaptive `ck`-fixed
token bundles (`r j` as witness prefix in `r`-first layout, raw-`H5` output `cmult`), `g8Game`
is coupled to `g85Game` via `OracleComp.IdenticalUntilBad` (`crtDecouple_identicalUntilBad`), and
`crtDecouple_advantage_le` bounds their distinguishing advantage by
`qTok * (Adv^hide + Pr[binding]) + g85IvCollisionProb` through `badH5HidingReduction` and
`badH5BindingReduction`. The certified word-level lazy-`H5` PPT reductions
(`badH5HidingReductionWord`, `badH5BindingReductionWord`) and asymptotic batch decoupling theorem
live in `CRTDecouplingPolyTime`; end-to-end composition from `G1–G8` remains open under `#7068`.
The `correctionOnlyBatchGame` test in `AnonymousTokenCRTDecoupling.lean` shows that the
`G9` correction-only replacement can change advantage when the commitment opening is known.

## Main definitions

* `CRTProofToken`, `G85Setup`, `samplePi`.
* `badH5Key`, `isBadH5Query`, `g8Game`, `g8Handler`, `g85Handler`, `g85HandlerP`, `g85FullRun`,
  `g85Game`, `g85IvCollisionProb`.
* `sampleDecoupledCRTBatch`, `g85SimulatorGame`.
* `BadH5HidingState`, `badH5HidingReduction`, `badH5BindingReduction`.

## Main results

* `crtDecouple_identicalUntilBad`: pointwise `IdenticalUntilBad` coupling between `g8Handler` and
  `g85Handler`.
* `crtDecouple_advantage_le`: concrete finite query-bounded `G8 → G8.5` decoupling bound via
  hiding, binding, and `g85IvCollisionProb`.

* `g85Game_eq_simulator`: erasing both flags leaves an opening-free sampler for the CRT fields
  given the commitments and IV samplers, with an unprogrammed `H5`.

## Implementation notes

* The games in `crtDecouple_advantage_le` share two factored sampling prefixes, `setupDraws`
  (drawing `(ck, r, d, iv)`) and `tableDraws` (drawing uniform `(h5, cmult)`).
* For injective `iv`, `g8_tables_eq_g8Handler` swaps `cmult` with the `H5` entries on the bad-key
  image via an involutive `Function.extend` permutation, aligning `G8` with `g8Handler` so
  `crtDecouple_identicalUntilBad` bounds the gap by the `badH5` event.
* `badH5HidingReduction` is left unexposed; `badH5HidingReduction_choose` and
  `badH5HidingReduction_guess` supply its defining equations in explicit `>>=` normal form for
  downstream reduction proofs in `CRTDecouplingPolyTime`.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], §§3.1–3.3 (pp. 13–18),
  §6 (pp. 35–43, Figs. 6.1–6.3), and §10.10 Theorem 10.42 (`G6`–`G11`, pp. 115–121).
* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Initial Issuance (`#issuance`), Spending
  (`#spending`), and Proof status (`#proof-status`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.CRTDecoupling

open Probability
open Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv)
open Cslib.Crypto.AnonymousToken.Unlinkability
open Cslib.Crypto.AnonymousToken.CRTHazard
open scoped ENNReal NNReal

/-- Transcript token bundle exposed to an `H5`-querying distinguisher in the CRT witness-reuse
model (`G8` coupled vs `G8.5` decoupled). -/
structure CRTProofToken (C IV : Type) (nMult lam nMask : ℕ) where
  /-- Note commitment `c = Com.eval ck m r`. -/
  com : C
  /-- Per-proof initialization vector `iv`. -/
  iv : IV
  /-- Verifier mask delta `d`. -/
  d : Fin lam → ZMod 2
  /-- Garbled gate multiplier table `cmult`. -/
  cmult : Fin nMult → Fin nMask → ZMod 2

/-- Configuration for non-black-box CRT witness-reuse decoupling (`G8 → G8.5`, where `G8` follows
[BaumEtAl2026FAEST] §10.10 Theorem 10.42 and `G8.5` is this library's intermediate hop): `qTok`
token events (`0 < qTok`) with non-adaptive `ck`-fixed messages, openings `r j` in `r`-first
layout (`Fin lam → ZMod 2`), IV generator `ivGen`, gate labels `baseLabel`, and `adv` making
adaptive `H5` queries over all `qTok` token bundles delivered together. -/
structure G85Setup
    (CommitKey C Nullifier Context IV : Type) (nMult lam nMask qTok : ℕ) where
  /-- Deterministic-evaluation opening commitment with openings in `Fin lam → ZMod 2`. -/
  Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C (Fin lam → ZMod 2)
  /-- Non-adaptive real note message per token event `j : Fin qTok`, fixed by `ck`. -/
  msgs : CommitKey → Fin qTok → CommitMsg Nullifier Context
  /-- Per-token IV distribution. -/
  ivGen : CommitKey → Fin qTok → ProbComp IV
  /-- Base garbled-circuit wire labels `(j, e) ↦ L₀(j, e)`. -/
  baseLabel : CommitKey → Fin qTok → Fin nMult → Fin lam → ZMod 2
  /-- `H5`-adaptive distinguisher receiving all `qTok` token bundles together. -/
  adv : CommitKey → (Fin qTok → CRTProofToken C IV nMult lam nMask) →
    ProbOracleComp (H5Spec IV nMult lam nMask) Bool

variable {CommitKey C Nullifier Context IV : Type} {nMult lam nMask qTok : ℕ}
variable [DecidableEq IV]

/-- Sample a tuple over `Fin n` from independent component distributions. -/
@[expose] def samplePi : (n : ℕ) → {α : Type} → (Fin n → ProbComp α) → ProbComp (Fin n → α)
  | 0, _, _ => pure Fin.elim0
  | n + 1, _, f => do
    let x ← f 0
    let rest ← samplePi n (fun i => f i.succ)
    return Fin.cases x rest

/-- Replacing component `j` of `samplePi` with an independent draw `y ← f j` preserves the
product distribution. -/
private lemma samplePi_replace {n : ℕ} {α : Type}
    (f : Fin n → ProbComp α) (default : Fin n → α) (j : Fin n) :
    ((ProbComp.eval (samplePi n (fun i => if i = j then pure (default i) else f i))).bind
      fun rest => (ProbComp.eval (f j)).map fun y => Function.update rest j y) =
      ProbComp.eval (samplePi n f) := by
  induction n generalizing α with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [samplePi, Fin.succ_ne_zero, ↓reduceIte, pmf_norm]
      pmf_swap
      exact congrArg PMF.pure (Fin.update_cons_zero ..)
    · simp only [samplePi, (Fin.succ_ne_zero j).symm, Fin.succ_inj, ↓reduceIte, pmf_norm]
      rw [← ih (fun i => f i.succ) (fun i => default i.succ) j]
      pmf_swap
      exact congrArg PMF.pure (Fin.cons_update ..).symm

/-- Complementary `H5` query key `(iv j, e, baseLabel ck j e + d j + r j)` for token `j` and
gate `e`. -/
@[expose] def badH5Key (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (ck : CommitKey) (iv : Fin qTok → IV) (d r : Fin qTok → Fin lam → ZMod 2)
    (j : Fin qTok) (e : Fin nMult) : H5Query IV nMult lam :=
  ⟨iv j, e, setup.baseLabel ck j e + d j + r j⟩

/-- Boolean check testing whether an `H5` query hits `badH5Key` for some token `j` and gate `e`. -/
@[expose] def isBadH5Query (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (ck : CommitKey) (iv : Fin qTok → IV) (d r : Fin qTok → Fin lam → ZMod 2)
    (q : H5Query IV nMult lam) : Bool :=
  decide (∃ j : Fin qTok, ∃ e : Fin nMult, q = badH5Key setup ck iv d r j e)

/-- Coupled `G8` game ([BaumEtAl2026FAEST] §10.10, Theorem 10.42) under the witness-reuse CRT mask
option reusing commitment opening `r j` (`r`-first layout, rather than a flag named in
[BaumEtAl2026FAEST] or [VOLEACT2026]): draws `u j`, sets `d j := r j + u j`, and sets `cmult j e`
directly to the raw `H5` value at `badH5Key`. -/
@[expose] noncomputable def g8Game [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) : Game :=
  ProbComp.eval do
    let ck ← setup.Com.keyGen
    let h5 ← ProbComp.uniform (H5Query IV nMult lam → Fin nMask → ZMod 2)
    let r ← samplePi qTok (fun _ => setup.Com.openSample)
    let u ← ProbComp.uniform (Fin qTok → Fin lam → ZMod 2)
    let iv ← samplePi qTok (setup.ivGen ck)
    let tok : Fin qTok → CRTProofToken C IV nMult lam nMask := fun j =>
      let d := r j + u j
      let cmult : Fin nMult → Fin nMask → ZMod 2 :=
        fun e => h5 ⟨iv j, e, setup.baseLabel ck j e + u j⟩
      ⟨setup.Com.eval ck (setup.msgs ck j) (r j), iv j, d, cmult⟩
    (setup.adv ck tok).run (fun q => pure (h5 q))

/-- Coupled `G8` `StateT Bool` oracle returning `cmult` on `badH5Key` and `h5` otherwise. -/
@[expose] noncomputable def g8Handler
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (ck : CommitKey) (iv : Fin qTok → IV) (d r : Fin qTok → Fin lam → ZMod 2)
    (cmult : Fin qTok → Fin nMult → Fin nMask → ZMod 2)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2)
    (q : H5Query IV nMult lam) (bad : Bool) : PMF ((Fin nMask → ZMod 2) × Bool) :=
  open Classical in
  if h : ∃ p : Fin qTok × Fin nMult, q = badH5Key setup ck iv d r p.1 p.2 then
    pure (cmult (Classical.choose h).1 (Classical.choose h).2, true)
  else
    pure (h5 q, bad)

/-- Decoupled `G8.5` (this library's intermediate hop between FAEST's `G8` and `G9`) `StateT Bool`
oracle returning `h5 q` uniformly while latching `bad := true` if `isBadH5Query` triggers. -/
@[expose] noncomputable def g85Handler
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (ck : CommitKey) (iv : Fin qTok → IV) (d r : Fin qTok → Fin lam → ZMod 2)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2)
    (q : H5Query IV nMult lam) (bad : Bool) : PMF ((Fin nMask → ZMod 2) × Bool) :=
  pure (h5 q, bad || isBadH5Query setup ck iv d r q)

/-- `ProbComp`-valued variant of `g85Handler` for `ProbOracleComp.runState`. -/
@[expose] def g85HandlerP (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (ck : CommitKey) (iv : Fin qTok → IV) (d r : Fin qTok → Fin lam → ZMod 2)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2)
    (q : H5Query IV nMult lam) : StateT Bool ProbComp (Fin nMask → ZMod 2) :=
  fun bad => pure (h5 q, bad || isBadH5Query setup ck iv d r q)

/-- Full decoupled `G8.5` (library intermediate hop) joint execution over
`(output, badH5, ivCollision)`. -/
@[expose] noncomputable def g85FullRun [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) :
    ProbComp (Bool × Bool × Bool) := do
  let ck ← setup.Com.keyGen
  let h5 ← ProbComp.uniform (H5Query IV nMult lam → Fin nMask → ZMod 2)
  let r ← samplePi qTok (fun _ => setup.Com.openSample)
  let d ← ProbComp.uniform (Fin qTok → Fin lam → ZMod 2)
  let iv ← samplePi qTok (setup.ivGen ck)
  let cmult ← ProbComp.uniform (Fin qTok → Fin nMult → Fin nMask → ZMod 2)
  let tok : Fin qTok → CRTProofToken C IV nMult lam nMask := fun j =>
    ⟨setup.Com.eval ck (setup.msgs ck j) (r j), iv j, d j, cmult j⟩
  let res ← ((setup.adv ck tok).runState (g85HandlerP setup ck iv d r h5)).run false
  let ivColl : Bool := decide (¬ Function.Injective iv)
  return (res.1, res.2, ivColl)

/-- Decoupled `G8.5` (library intermediate hop) distinguishing game: `d j` and `cmult j` are
uniform and independent of `r j` and `h5`. -/
@[expose] noncomputable def g85Game [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) : Game :=
  (ProbComp.eval (g85FullRun setup)).map fun (out, _, _) => out

/-- Probability `Pr[¬ Function.Injective iv]` of an IV collision across the `qTok` proofs in
`g85FullRun` (`0` for counter IVs; replaces a fixed `2 ^ (-λ)` constant bound). -/
@[expose] noncomputable def g85IvCollisionProb [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) : ℝ :=
  (((ProbComp.eval (g85FullRun setup)).map fun (_, _, ivColl) => ivColl) true).toReal

/-- `IdenticalUntilBad` connecting `g8Handler` and `g85Handler` lifted to `ProbOracleComp`:
both agree identically while `bad = false` and preserve `bad = true` once triggered. -/
theorem crtDecouple_identicalUntilBad
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (ck : CommitKey) (iv : Fin qTok → IV) (d r : Fin qTok → Fin lam → ZMod 2)
    (cmult : Fin qTok → Fin nMult → Fin nMask → ZMod 2)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) :
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (g8Handler setup ck iv d r cmult h5))
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (g85Handler setup ck iv d r h5))
      (fun bad : Bool => bad = true) where
  agree q s hs a s' hs' := by
    cases q with
    | inl n => rfl
    | inr q =>
      simp only [OracleComp.sumHandler, g8Handler, g85Handler, Bool.not_eq_true] at hs hs' ⊢
      by_cases hex : ∃ p : Fin qTok × Fin nMult, q = badH5Key setup ck iv d r p.1 p.2 <;>
        simp_all [isBadH5Query, Prod.exists]
  absorb_first q s hs x hx := by
    cases q with
    | inl n =>
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact hs
    | inr q =>
      simp only [OracleComp.sumHandler, g8Handler] at hx
      split_ifs at hx <;> simp_all
  absorb_second q s hs x hx := by
    cases q with
    | inl n =>
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact hs
    | inr q =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
      simp only [hs, Bool.true_or]

/-- Query-logging `StateT` handler answering all `H5` queries from `h5` while recording queries. -/
private noncomputable def h5LogHandler {IV : Type} {nMult lam nMask : ℕ}
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2)
    (q : H5Query IV nMult lam) (qs : List (H5Query IV nMult lam)) :
    PMF ((Fin nMask → ZMod 2) × List (H5Query IV nMult lam)) :=
  pure (h5 q, q :: qs)

/-- State passed across the two stages of `badH5HidingReduction`. -/
structure BadH5HidingState (CommitKey : Type) (qTok : ℕ) where
  /-- Commitment key `ck`. -/
  ck : CommitKey
  /-- Uniformly sampled target token index `j* : Fin qTok`. -/
  jStar : Fin qTok

/-- Shared `BadH5` log-running helper executing `setup.adv` with challenge commitment `cStar` at
target token index `jStar` and logging all `H5` queries. -/
@[expose] noncomputable def runBadH5WithChallenge [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (ck : CommitKey) (jStar : Fin qTok) (cStar : C) :
    ProbComp (IV × (Fin lam → ZMod 2) × List (H5Query IV nMult lam)) := do
  let h5 ← ProbComp.uniform (H5Query IV nMult lam → Fin nMask → ZMod 2)
  let rOthers ← samplePi qTok (fun j => if j = jStar then pure 0 else setup.Com.openSample)
  let d ← ProbComp.uniform (Fin qTok → Fin lam → ZMod 2)
  let iv ← samplePi qTok (setup.ivGen ck)
  let cmult ← ProbComp.uniform (Fin qTok → Fin nMult → Fin nMask → ZMod 2)
  let tok : Fin qTok → CRTProofToken C IV nMult lam nMask := fun j =>
    let c := if j = jStar then cStar else setup.Com.eval ck (setup.msgs ck j) (rOthers j)
    ⟨c, iv j, d j, cmult j⟩
  let res ← ((setup.adv ck tok).runState (fun q qs => pure (h5 q, q :: qs))).run []
  return (iv jStar, d jStar, res.2)

/-- Explicit `TwoStage` hiding reduction for `BadH5` (concrete query-bounded step, `#7068`,
sampling the full `H5` table rather than lazy oracle simulation): chooses a uniform target token
`j*`, submits `(msgs ck j*, (msgs ck j*).bumpBal)` (`bumpBal ≠ msgs ck j*`) to `Com.toScheme`,
plugs challenge `c*` into token `j*`, and tests whether any logged `H5` query recovers an opening
`r*` satisfying `Com.eval ck (msgs ck j*) r* = c*`. -/
noncomputable def badH5HidingReduction [DecidableEq C] [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) [NeZero qTok] :
    TwoStage CommitKey (MessagePair (CommitMsg Nullifier Context)) C Bool
      (BadH5HidingState CommitKey qTok) where
  choose ck := do
    let jStar ← ProbComp.uniform (Fin qTok)
    return (⟨setup.msgs ck jStar, (setup.msgs ck jStar).bumpBal⟩, ⟨ck, jStar⟩)
  guess st cStar := do
    let (ivStar, dStar, qs) ← runBadH5WithChallenge setup st.ck st.jStar cStar
    return qs.any fun q =>
      decide (q.iv = ivStar) &&
        decide (setup.Com.eval st.ck (setup.msgs st.ck st.jStar)
          (q.label + setup.baseLabel st.ck st.jStar q.gate + dStar) = cStar)

/-- Defining equation for the first stage of `badH5HidingReduction`. -/
theorem badH5HidingReduction_choose [DecidableEq C] [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    [NeZero qTok] (ck : CommitKey) :
    (badH5HidingReduction setup).choose ck =
      ProbComp.uniform (Fin qTok) >>= fun jStar =>
        pure (⟨setup.msgs ck jStar, (setup.msgs ck jStar).bumpBal⟩, ⟨ck, jStar⟩) := by
  rfl

/-- Defining equation for the second stage of `badH5HidingReduction`. -/
theorem badH5HidingReduction_guess [DecidableEq C] [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    [NeZero qTok] (st : BadH5HidingState CommitKey qTok) (cStar : C) :
    (badH5HidingReduction setup).guess st cStar =
      runBadH5WithChallenge setup st.ck st.jStar cStar >>= fun (ivStar, dStar, qs) =>
        pure (qs.any fun q =>
          decide (q.iv = ivStar) &&
            decide (setup.Com.eval st.ck (setup.msgs st.ck st.jStar)
              (q.label + setup.baseLabel st.ck st.jStar q.gate + dStar) = cStar)) := by
  rfl

/-- Explicit commitment-binding reduction (concrete step, `#7068`, sampling the full `H5` table)
extracting a `BindingCollision` between `msgs ck j*` and `(msgs ck j*).bumpBal` whenever
`badH5HidingReduction` hits under `b_hide = true`. -/
@[expose] noncomputable def badH5BindingReduction [DecidableEq C] [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    [NeZero qTok] (ck : CommitKey) :
    ProbComp (Commitment.BindingCollision (CommitMsg Nullifier Context) C (Fin lam → ZMod 2)) := do
  let jStar ← ProbComp.uniform (Fin qTok)
  let rDummy ← setup.Com.openSample
  let m0 := setup.msgs ck jStar
  let cStar := setup.Com.eval ck m0.bumpBal rDummy
  let (ivStar, dStar, qs) ← runBadH5WithChallenge setup ck jStar cStar
  let found? := qs.find? fun q =>
    decide (q.iv = ivStar) &&
      decide (setup.Com.eval ck m0 (q.label + setup.baseLabel ck jStar q.gate + dStar) = cStar)
  match found? with
  | some q =>
    return {
      commitment := cStar
      msg₀ := m0
      opening₀ := q.label + setup.baseLabel ck jStar q.gate + dStar
      msg₁ := m0.bumpBal
      opening₁ := rDummy
    }
  | none =>
    return {
      commitment := cStar
      msg₀ := m0
      opening₀ := 0
      msg₁ := m0
      opening₁ := 0
    }

/-! ### Sampling chains shared by the games of the decoupling bound -/

/-- Tables of `H5` answers. -/
private abbrev H5Table (IV : Type) (nMult lam nMask : ℕ) : Type :=
  H5Query IV nMult lam → Fin nMask → ZMod 2

/-- Per-token gate tables `cmult`. -/
private abbrev GateTables (qTok nMult nMask : ℕ) : Type := Fin qTok → Fin nMult → Fin nMask → ZMod 2

/-- Per-token vectors in `Fin lam → ZMod 2`, such as the openings `r` and the masks `d`. -/
private abbrev TokVec (qTok lam : ℕ) : Type := Fin qTok → Fin lam → ZMod 2

/-- The token bundle committing to `msgs ck j` under opening `r j`, with IV `iv j`, mask `d j` and
gate table `cmult j`. -/
private abbrev mkTok (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    (ck : CommitKey) (r d : TokVec qTok lam) (iv : Fin qTok → IV)
    (cmult : GateTables qTok nMult nMask) : Fin qTok → CRTProofToken C IV nMult lam nMask :=
  fun j => ⟨setup.Com.eval ck (setup.msgs ck j) (r j), iv j, d j, cmult j⟩

/-- Draw the commitment key, openings, masks and IVs of `g85FullRun`, then continue with `f`. -/
private noncomputable def setupDraws
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) {α : Type}
    (f : CommitKey → TokVec qTok lam → TokVec qTok lam → (Fin qTok → IV) → PMF α) : PMF α :=
  (ProbComp.eval setup.Com.keyGen).bind fun ck =>
  (ProbComp.eval (samplePi qTok fun _ => setup.Com.openSample)).bind fun r =>
  (uniformOfFintype (TokVec qTok lam)).bind fun d =>
  (ProbComp.eval (samplePi qTok (setup.ivGen ck))).bind fun iv => f ck r d iv

/-- Draw a uniform `H5` table and uniform gate tables, then continue with `f`. -/
private noncomputable def tableDraws [Fintype IV] {α : Type}
    (f : H5Table IV nMult lam nMask → GateTables qTok nMult nMask → PMF α) : PMF α :=
  (uniformOfFintype _).bind fun h5 => (uniformOfFintype _).bind fun cmult => f h5 cmult

/-- Relabelling the uniform tables by a permutation leaves `tableDraws` unchanged. -/
private lemma tableDraws_perm [Fintype IV] {α : Type}
    (e : Equiv.Perm (H5Table IV nMult lam nMask × GateTables qTok nMult nMask))
    (f : H5Table IV nMult lam nMask × GateTables qTok nMult nMask → PMF α) :
    tableDraws (fun h5 cmult => f (e (h5, cmult))) = tableDraws fun h5 cmult => f (h5, cmult) :=
  (Probability.PMF.uniformOfFintype_bind_bind_equiv e f).trans
    (Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _) f).symm

/-- The decoupled `G8.5` run of the adversary, with its bad flag. -/
private noncomputable def badRun
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) (ck : CommitKey)
    (r d : TokVec qTok lam) (iv : Fin qTok → IV) (h5 : H5Table IV nMult lam nMask)
    (cmult : GateTables qTok nMult nMask) : PMF (Bool × Bool) :=
  ProbOracleComp.runWith (g85Handler setup ck iv d r h5)
    (setup.adv ck (mkTok setup ck r d iv cmult)) false

/-- The run of the adversary answering `H5` from `h5` and logging its queries. -/
private noncomputable def logRun
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) (ck : CommitKey)
    (r d : TokVec qTok lam) (iv : Fin qTok → IV) (h5 : H5Table IV nMult lam nMask)
    (cmult : GateTables qTok nMult nMask) : PMF (Bool × List (H5Query IV nMult lam)) :=
  ProbOracleComp.runWith (h5LogHandler h5) (setup.adv ck (mkTok setup ck r d iv cmult)) []

/-- Whether a logged query recovers the opening of token `jStar`, the test of
`badH5HidingReduction`. -/
private def hitAt (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    [DecidableEq C] (ck : CommitKey) (r d : TokVec qTok lam) (iv : Fin qTok → IV)
    (qs : List (H5Query IV nMult lam)) (jStar : Fin qTok) : Bool :=
  qs.any fun q =>
    decide (q.iv = iv jStar) &&
      decide (setup.Com.eval ck (setup.msgs ck jStar)
        (q.label + setup.baseLabel ck jStar q.gate + d jStar) =
        setup.Com.eval ck (setup.msgs ck jStar) (r jStar))

/-- With distinct IVs the bad keys are distinct, so swapping the gate tables with the `H5` answers
at the bad keys is a permutation of the uniform tables. It turns `G8`, whose gate tables are the
`H5` answers at the bad keys, into a run against `g8Handler`, which answers the bad keys from
independent gate tables. -/
private lemma g8_tables_eq_g8Handler [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) (ck : CommitKey)
    (r d : TokVec qTok lam) (iv : Fin qTok → IV) (hInj : Function.Injective iv) :
    tableDraws (fun h5 (_ : GateTables qTok nMult nMask) => ProbComp.eval
      ((setup.adv ck (mkTok setup ck r d iv fun j e => h5 (badH5Key setup ck iv d r j e))).run
        fun q => pure (h5 q))) =
    tableDraws fun h5 cmult => (ProbOracleComp.runWith (g8Handler setup ck iv d r cmult h5)
      (setup.adv ck (mkTok setup ck r d iv cmult)) false).map Prod.fst := by
  classical
  -- Build the involutive permutation swapping `h5` at `badH5Key` with `cmult`.
  let φ : Fin qTok × Fin nMult → H5Query IV nMult lam := fun p => badH5Key setup ck iv d r p.1 p.2
  have hφ : φ.Injective := fun _ _ hp =>
    Prod.ext (hInj (congrArg H5Query.iv hp)) (congrArg H5Query.gate hp)
  let swap (t : H5Table IV nMult lam nMask × GateTables qTok nMult nMask) :
      H5Table IV nMult lam nMask × GateTables qTok nMult nMask :=
    (Function.extend φ (Function.uncurry t.2) t.1, fun j e => t.1 (φ (j, e)))
  have hswap : Function.Involutive swap := fun ⟨h5, cmult⟩ => by
    refine Prod.ext (funext fun q => ?_) (funext₂ fun j e => hφ.extend_apply _ _ (j, e))
    by_cases hq : ∃ p, φ p = q
    · obtain ⟨p, rfl⟩ := hq
      simp only [swap, hφ.extend_apply]
      rfl
    · simp only [swap, Function.extend_apply' _ _ _ hq]
  -- Match the swapped oracle answers against the first projection of `g8Handler`.
  have hans (h5 : H5Table IV nMult lam nMask) (cmult : GateTables qTok nMult nMask) (q s) :
      (g8Handler setup ck iv d r cmult h5 q s).map Prod.fst =
        PMF.pure (Function.extend φ (Function.uncurry cmult) h5 q) := by
    unfold g8Handler
    split_ifs with hq
    · have hext : Function.extend φ (Function.uncurry cmult) h5 q =
          cmult (Classical.choose hq).1 (Classical.choose hq).2 := by
        conv_lhs => rw [Classical.choose_spec hq]
        exact hφ.extend_apply _ _ _
      simp [hext]
    · rw [Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hq ⟨p, hp.symm⟩]
      simp
  have hext (h5 : H5Table IV nMult lam nMask) (cmult : GateTables qTok nMult nMask) (j e) :
      Function.extend φ (Function.uncurry cmult) h5 (badH5Key setup ck iv d r j e) = cmult j e :=
    hφ.extend_apply _ _ (j, e)
  refine (tableDraws_perm (hswap.toPerm _) fun t => ProbComp.eval ((setup.adv ck
    (mkTok setup ck r d iv fun j e => t.1 (badH5Key setup ck iv d r j e))).run
      fun q => pure (t.1 q))).symm.trans (congrArg tableDraws (funext₂ fun h5 cmult => ?_))
  rw [ProbOracleComp.runWith_map_fst_of_reply _ _ (hans h5 cmult)]
  simp [OracleComp.evalWith_eq_interpret, ProbOracleComp.eval_run, swap, hext]

/-- `G8` over the draws of `G8.5`: substitute the mask `d = r + u` and draw `H5` after the IVs. -/
private lemma g8Game_eq_setupDraws [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) :
    g8Game setup = setupDraws setup fun ck r d iv =>
      tableDraws fun h5 (_ : GateTables qTok nMult nMask) =>
        ProbComp.eval ((setup.adv ck (mkTok setup ck r d iv fun j e =>
          h5 (badH5Key setup ck iv d r j e))).run fun q => pure (h5 q)) := by
  dsimp only [g8Game, setupDraws, tableDraws]
  simp only [PMF.bind_const, ProbComp.eval_uniform, pmf_norm]
  peel_binds ck h5 r
  conv_rhs =>
    rw [← uniformOfFintype_map_equiv (Equiv.addLeft r), PMF.bind_map, Function.comp_def]
  pmf_swap
  have hlab (a b c : Fin lam → ZMod 2) : a + (b + c) + b = a + c := by
    rw [add_comm b c, ← add_assoc, add_assoc, zmod2_vec_add_self, add_zero]
  simp only [Equiv.coe_addLeft, Pi.add_apply, badH5Key, hlab]
  rfl

/-- `G8.5` with its ghost events, over the same draws. -/
private lemma eval_g85FullRun [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) :
    ProbComp.eval (g85FullRun setup) = setupDraws setup fun ck r d iv =>
      tableDraws fun h5 cmult => (badRun setup ck r d iv h5 cmult).map fun res =>
        (res.1, res.2, decide ¬ Function.Injective iv) := by
  dsimp only [g85FullRun, setupDraws, tableDraws, badRun, g85HandlerP]
  simp only [ProbComp.eval_uniform, ProbOracleComp.eval_runState, pmf_norm]
  pmf_swap

/-- A bad query recovers the opening of some token, which the hiding reduction guesses with
probability `1 / qTok`. -/
private lemma g85Bad_le_hiding [DecidableEq C] [Fintype IV]
    [Nonempty Nullifier] [Nonempty Context]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) [NeZero qTok] :
    ((ProbComp.eval (g85FullRun setup)).map fun (_, bad, _) => bad) true ≤ (qTok : ℝ≥0∞) *
      ProbComp.eval
        (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) false) true := by
  -- Express the `b_hide = false` hiding experiment over `setupDraws`, `tableDraws`, and `logRun`.
  have hhide :
      ProbComp.eval (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) false) =
        setupDraws setup fun ck r d iv => tableDraws fun h5 cmult =>
          (logRun setup ck r d iv h5 cmult).bind fun res =>
            (uniformOfFintype (Fin qTok)).map (hitAt setup ck r d iv res.2) := by
    rw [Commitment.Scheme.eval_hidingExperiment]
    dsimp only [setupDraws, tableDraws, logRun, Game.withSetup, badH5HidingReduction,
      runBadH5WithChallenge, OpeningCommitment.toScheme]
    simp only [eval_lrExperiment, Commitment.Scheme.commitment, MessagePair.select_false,
      ProbComp.eval_uniform, ite_true, pmf_norm]
    peel_binds ck jStar
    rw [← samplePi_replace (fun _ : Fin qTok => setup.Com.openSample)
      (fun _ : Fin qTok => (0 : Fin lam → ZMod 2)) jStar]
    pmf_swap with rOthers rStar d iv h5 cmult
    have htok : (fun j => (⟨if j = jStar then setup.Com.eval ck (setup.msgs ck jStar) rStar
        else setup.Com.eval ck (setup.msgs ck j) (rOthers j), iv j, d j, cmult j⟩ :
          CRTProofToken C IV nMult lam nMask)) =
        mkTok setup ck (Function.update rOthers jStar rStar) d iv cmult :=
      funext fun j => by by_cases hj : j = jStar <;> simp [hj]
    simp only [htok, ProbOracleComp.eval_runState, hitAt, Function.update_self, pmf_norm]
    rfl
  have hlog (ck r d iv h5 cmult) :
      (logRun setup ck r d iv h5 cmult).map (fun res => res.2.any (isBadH5Query setup ck iv d r)) =
        (badRun setup ck r d iv h5 cmult).map Prod.snd :=
    (PMF.map_comp ..).symm.trans (congrArg (PMF.map Prod.snd)
      (ProbOracleComp.runWith_map_state (h5LogHandler h5) (g85Handler setup ck iv d r h5)
        (fun qs => qs.any (isBadH5Query setup ck iv d r))
        (fun q qs => by simp [h5LogHandler, g85Handler, Bool.or_comm])
        (setup.adv ck (mkTok setup ck r d iv cmult)) []))
  -- Pointwise bound: any bad query recovers some token `j₀`'s opening (chosen w.p. `1 / qTok`).
  have hpoint (ck r d iv) (qs : List (H5Query IV nMult lam)) :
      (PMF.pure (qs.any (isBadH5Query setup ck iv d r))) true ≤
        (qTok : ℝ≥0∞) * ((uniformOfFintype (Fin qTok)).map (hitAt setup ck r d iv qs)) true := by
    cases hhit : qs.any (isBadH5Query setup ck iv d r)
    · simp
    obtain ⟨q, hqmem, hqbad⟩ := List.any_eq_true.mp hhit
    obtain ⟨j₀, e₀, rfl⟩ := of_decide_eq_true hqbad
    have hpred : hitAt setup ck r d iv qs j₀ = true := by
      refine List.any_eq_true.mpr ⟨_, hqmem, ?_⟩
      have hlab : setup.baseLabel ck j₀ e₀ + d j₀ + r j₀ + setup.baseLabel ck j₀ e₀ + d j₀ =
          r j₀ := by
        rw [add_assoc _ _ (d j₀), add_comm _ (r j₀), add_assoc, zmod2_vec_add_self, add_zero]
      simp [badH5Key, hlab]
    calc (PMF.pure true) true = (qTok : ℝ≥0∞) * (qTok : ℝ≥0∞)⁻¹ := by
          rw [PMF.pure_apply_self, ENNReal.mul_inv_cancel (by simp [NeZero.ne qTok])
            (ENNReal.natCast_ne_top qTok)]
      _ ≤ _ := by
        gcongr
        simpa [uniformOfFintype_apply, hpred] using
          Probability.PMF.le_map_apply (uniformOfFintype (Fin qTok)) (hitAt setup ck r d iv qs) j₀
  rw [hhide, eval_g85FullRun]
  simp only [setupDraws, tableDraws, PMF.map_bind, PMF.map_comp, Function.comp_def, ← hlog]
  refine Probability.PMF.bind_apply_le_mul_bind_apply _ fun ck =>
    Probability.PMF.bind_apply_le_mul_bind_apply _ fun r =>
    Probability.PMF.bind_apply_le_mul_bind_apply _ fun d =>
    Probability.PMF.bind_apply_le_mul_bind_apply _ fun iv =>
    Probability.PMF.bind_apply_le_mul_bind_apply _ fun h5 =>
    Probability.PMF.bind_apply_le_mul_bind_apply _ fun cmult =>
    Probability.PMF.bind_apply_le_mul_bind_apply _ fun res => hpoint ck r d iv res.2

/-- A hit against a commitment to `bumpBal` is a binding collision. -/
private lemma hiding_true_le_binding [DecidableEq C] [Fintype IV] [DecidableEq Nullifier]
    [DecidableEq Context] [Nonempty Nullifier] [Nonempty Context]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok)
    [NeZero qTok] :
    ProbComp.eval (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) true) true ≤
      ProbComp.eval
        (setup.Com.toScheme.bindingExperiment (badH5BindingReduction setup)) true := by
  rw [Commitment.Scheme.eval_hidingExperiment]
  dsimp only [Commitment.Scheme.bindingExperiment, Game.withSetup, badH5HidingReduction,
    badH5BindingReduction, OpeningCommitment.toScheme]
  simp only [eval_lrExperiment, Commitment.Scheme.commitment, MessagePair.select_true,
    ite_true, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ck _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun jStar _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun rDummy _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun ⟨ivStar, dStar, qs⟩ _ => ?_
  cases hq : (qs.find? fun q =>
      decide (q.iv = ivStar) &&
        decide (setup.Com.eval ck (setup.msgs ck jStar)
          (q.label + setup.baseLabel ck jStar q.gate + dStar) =
          setup.Com.eval ck (setup.msgs ck jStar).bumpBal rDummy)) with
  | none => simp [List.any_eq_false.mpr (List.find?_eq_none.mp hq)]
  | some q =>
    have hqp := List.find?_some hq
    have hqev := of_decide_eq_true (Bool.and_eq_true_iff.mp hqp).2
    refine (PMF.coe_le_one _ true).trans_eq ?_
    simp [Commitment.Scheme.isBindingCollision, hqev, (CommitMsg.bumpBal_ne _).symm]

/-- Non-black-box CRT witness-reuse decoupling step (`G8 → G8.5`), original to this library as a
concrete finite query-bounded bound (`#7068`, where `G8` follows `[BaumEtAl2026FAEST]` §10.10
Theorem 10.42 and `G8.5` is this library's intermediate hop): assuming `0 < qTok` (`NeZero qTok`),
any `H5`-adaptive distinguisher over the `qTok` non-adaptive `ck`-fixed token bundles (`r j` as
witness prefix in `r`-first layout, raw-`H5` `cmult`) has advantage between coupled `g8Game` and
decoupled `g85Game` at most `qTok * (Adv^hide + Pr[binding]) + g85IvCollisionProb` via
`badH5HidingReduction` and `badH5BindingReduction` (`g85IvCollisionProb` tracks IV injectivity
instead of a fixed `2 ^ (-λ)` term; the certified word-level lazy-`H5` PPT reductions and
asymptotic batch decoupling theorem live in `CRTDecouplingPolyTime`, while end-to-end composition
from `G1–G8` remains open under `#7068`). -/
theorem crtDecouple_advantage_le [DecidableEq C] [Fintype IV]
    [DecidableEq Nullifier] [DecidableEq Context] [Nonempty Nullifier] [Nonempty Context]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) [NeZero qTok] :
    (Game.advantage (g8Game setup) (g85Game setup) : ℝ) ≤
      (qTok : ℝ) *
        ((Experiment.advantage
          (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) false)
          (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) true) : ℝ) +
          (Experiment.succProbability
            (setup.Com.toScheme.bindingExperiment (badH5BindingReduction setup)) : ℝ)) +
        g85IvCollisionProb setup := by
  -- Phase 1: couple `G8` and `G8.5` until `badH5 || ivColl`.
  set E : Game := (ProbComp.eval (g85FullRun setup)).map fun (_, bad, ivColl) => bad || ivColl
    with hE
  have hmix : g8Game setup true ≤ g85Game setup true + E true ∧
      g85Game setup true ≤ g8Game setup true + E true := by
    rw [g8Game_eq_setupDraws, g85Game, hE, eval_g85FullRun]
    simp only [setupDraws, PMF.map_bind]
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun ck =>
      Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun r =>
      Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun d =>
      Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun iv => ?_
    by_cases hInj : Function.Injective iv
    on_goal 1 => rw [g8_tables_eq_g8Handler setup ck r d iv hInj]
    all_goals
      simp only [tableDraws, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun h5 =>
        Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun cmult => ?_
    · simp only [hInj, not_true_eq_false, decide_false, Bool.or_false]
      have hub := crtDecouple_identicalUntilBad setup ck iv d r cmult h5
      have hbad (μ : PMF (Bool × Bool)) :
          μ.toOuterMeasure {x | x.2 = true} = (μ.map Prod.snd) true := by
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        rfl
      have h1 := ProbOracleComp.IdenticalUntilBad.bind_apply_le hub
        (setup.adv ck (mkTok setup ck r d iv cmult)) false (PMF.pure ∘ Prod.fst) true
      have h2 := ProbOracleComp.IdenticalUntilBad.bind_apply_le hub.symm
        (setup.adv ck (mkTok setup ck r d iv cmult)) false (PMF.pure ∘ Prod.fst) true
      rw [ProbOracleComp.IdenticalUntilBad.bad_eq hub, hbad] at h1
      rw [hbad] at h2
      exact ⟨h1, h2⟩
    · simp only [hInj, not_false_eq_true, decide_true, Bool.or_true]
      rw [PMF.map_apply (fun _ => true)]
      simp only [↓reduceIte, PMF.tsum_coe]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
  -- Phase 2: union-bound `E` into `badH5` + `ivColl`, then substitute hiding and binding bounds.
  have hunion : E true ≤ ((ProbComp.eval (g85FullRun setup)).map fun (_, bad, _) => bad) true +
      ((ProbComp.eval (g85FullRun setup)).map fun (_, _, ivColl) => ivColl) true :=
    Probability.PMF.bind_apply_le_add_on_support _ true fun ⟨_, b, c⟩ _ => by
      cases b <;> cases c <;> simp
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ _) hmix.1 hmix.2
  have hB := g85Bad_le_hiding setup
  have hb := hiding_true_le_binding setup
  ennreal_to_real at hunion hB hb
  rw [Experiment.coe_advantage, Experiment.coe_succProbability, g85IvCollisionProb]
  nlinarith [Nat.cast_nonneg (α := ℝ) qTok, le_abs_self
    ((ProbComp.eval
        (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) false) true).toReal -
      (ProbComp.eval
        (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) true) true).toReal)]

/-! ### Opening-free batch simulation -/

/-- Sample the masked correction and CRT gate table independently of openings, given the
public commitments and IV samplers. -/
@[expose] noncomputable def sampleDecoupledCRTBatch
    (com : Fin qTok → C) (ivGen : Fin qTok → ProbComp IV) :
    ProbComp (Fin qTok → CRTProofToken C IV nMult lam nMask) := do
  let d ← ProbComp.uniform (Fin qTok → Fin lam → ZMod 2)
  let iv ← samplePi qTok ivGen
  let cmult ← ProbComp.uniform (Fin qTok → Fin nMult → Fin nMask → ZMod 2)
  return fun j => ⟨com j, iv j, d j, cmult j⟩

/-- Run the batch CRT simulator. Openings are used to generate the commitments, not supplied to
`sampleDecoupledCRTBatch` or the unprogrammed `H5` handler. -/
@[expose] noncomputable def g85SimulatorGame [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) : Game :=
  ProbComp.eval do
    let ck ← setup.Com.keyGen
    let h5 ← ProbComp.uniform (H5Query IV nMult lam → Fin nMask → ZMod 2)
    let r ← samplePi qTok (fun _ => setup.Com.openSample)
    let tokens ← sampleDecoupledCRTBatch (fun j => setup.Com.eval ck (setup.msgs ck j) (r j))
      (setup.ivGen ck)
    (setup.adv ck tokens).run (fun q => pure (h5 q))

/-- Erasing the ghost events in `g85FullRun` gives exactly the opening-free CRT simulator on
public commitments, including adaptive `H5` queries made after the batch is delivered. -/
theorem g85Game_eq_simulator [Fintype IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) :
    g85Game setup = g85SimulatorGame setup := by
  simp only [g85Game, g85FullRun, g85SimulatorGame, sampleDecoupledCRTBatch,
    ProbOracleComp.eval_runState, pmf_norm]
  peel_binds
  exact (PMF.bind_pure_comp Prod.fst _).trans (by
    simpa only [OracleComp.evalWith_eq_interpret, ProbOracleComp.eval_run, ProbComp.eval_pure] using
      ProbOracleComp.runWith_map_fst_of_reply _ _ (fun q s => by simp [g85HandlerP]) _ false)

end Cslib.Crypto.AnonymousToken.CRTDecoupling
