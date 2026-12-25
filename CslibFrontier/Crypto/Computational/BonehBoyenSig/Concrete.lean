/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete finite-control Weak-CMA security, degree/query bounds, and refutations for Boneh–Boyen

Packages the Weak and Full Boneh–Boyen signature reductions of
`CslibFrontier.Crypto.Computational.BonehBoyenSig.Security` and
`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity` into concrete security bounds and
`0`-query sharpness/refutation results (with [BonehShoup2023], Section 13.1.1 providing background
for the underlying attack games in `Security.lean` and `FullWord.lean`):

* **Finite-control `q`-SDH predicate and asymptotic recovery**: `WithinQSDHControl` and
  `qsdhHard_of_controlWithin`, plus `not_qsdh_succWithin_of_guessGen` from `qsdhGuessGen`.
* **Concrete finite-control Weak Boneh–Boyen security**: `WithinWeakControl` bounds the two stages
  `(A.commit, A.forge)` of any `WeakForger` directly (no proof-internal predicates on
  `qsdhAdversary`). `exists_withinQSDHControl_qsdhAdversary` lifts any `WithinWeakControl` budget
  on `A` to `WithinQSDHControl` on `qsdhAdversary P deg A` at `weakQSDHControlProfile` with
  existential reduction overheads `(kGlue, sGlue, c, d)` depending only on `(P, deg)`, yielding
  the self-contained concrete `Game.SuccWithin` bound
  `exists_weakCma_succWithin_of_qsdhControlWithin` (with `(kGlue, sGlue, c, d)` hoisted outside
  `setup`, `LD`, and `εQSDH`) alongside the degree-cap instantiation
  `succProbability_weakCmaGame_le_of_computesInTimeOn`.
* **Full Boneh–Boyen degree/query-cap instantiations**: `fullForgerInputLen`,
  `fullCmaConcreteSlack`, `fullCmaConcreteSlack_lt_one`,
  `succProbability_fullSufCmaWordGame_le_of_queryBounded`, and
  `succProbability_fullSufCmaWordGame_le_of_computesOracleInTimeOn` (explicit query-cap
  instantiations of `succProbability_fullSufCmaWordGame_le`; finite-control lifting of adaptive
  oracle forgers awaits oracle finite-control infrastructure in `#5285`).
* **`0`-query uniform strict-PPT `G₁` exponent-decoding refutation witnesses**:
  `weakZeroQueryDLogForger` and `fullZeroQueryDLogForger`, winning `weakCmaGame` and
  `fullEufCmaWordGame` with exact probability `1` and zero queries whenever `G₁` exponents are
  efficiently decodable, refuting concrete `Game.SuccWithin` and asymptotic `WeakCMA`,
  `FullEUFCMA`, and `QSDHHard`.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.WithinQSDHControl`: finite-control concrete predicate for
  `QSDHAdversary` over `encProd encUnary (encQSDHInput P)`.
* `Cslib.Crypto.BonehBoyenSig.WithinWeakControl`,
  `Cslib.Crypto.BonehBoyenSig.weakQSDHControlProfile`: adversary-side two-stage finite-control
  predicate on `WeakForger` and lifted `q`-SDH reduction profile.
* `Cslib.Crypto.BonehBoyenSig.weakCommitInputLen`,
  `Cslib.Crypto.BonehBoyenSig.weakCmaConcreteSlack`,
  `Cslib.Crypto.BonehBoyenSig.fullForgerInputLen`,
  `Cslib.Crypto.BonehBoyenSig.fullCmaConcreteSlack`: input-length envelopes and concrete
  statistical slack terms for Weak and Full Boneh–Boyen.

## Main results

* `Cslib.Crypto.BonehBoyenSig.qsdhHard_of_controlWithin`: asymptotic `QSDHHard` recovery from
  concrete finite-control `q`-SDH bounds.
* `Cslib.Crypto.BonehBoyenSig.exists_withinQSDHControl_qsdhAdversary`,
  `Cslib.Crypto.BonehBoyenSig.exists_weakCma_succWithin_of_qsdhControlWithin`,
  `Cslib.Crypto.BonehBoyenSig.polynomiallyBounded_weakQSDHControlProfile`: genuine finite-control
  Weak-CMA reduction lift and concrete `Game.SuccWithin` security from `q`-SDH.
* `Cslib.Crypto.BonehBoyenSig.succProbability_weakCmaGame_le_of_computesInTimeOn`,
  `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaWordGame_le_of_queryBounded`,
  `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaWordGame_le_of_computesOracleInTimeOn`:
  degree and signing-query-cap instantiations of `succProbability_weakCmaGame_le` and
  `succProbability_fullSufCmaWordGame_le`.
* `Cslib.Crypto.BonehBoyenSig.not_qsdh_succWithin_of_guessGen`,
  `Cslib.Crypto.BonehBoyenSig.not_weakCma_succWithin_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenSig.not_weakCma_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenSig.not_qsdhHard_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenSig.not_fullEufCma_succWithin_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenSig.not_fullEufCma_of_zeroQueryDLog`: concrete and asymptotic
  impossibility / refutation theorems.

## Witness constructions and regime checks

* `Cslib.Crypto.BonehBoyenSig.weakCmaConcreteSlack_lt_one`,
  `Cslib.Crypto.BonehBoyenSig.fullCmaConcreteSlack_lt_one`: `< 1` slack regime criteria.
* `Cslib.Crypto.BonehBoyenSig.weakZeroQueryDLogForger`,
  `Cslib.Crypto.BonehBoyenSig.fullZeroQueryDLogForger`,
  `Cslib.Crypto.BonehBoyenSig.weakCmaGame_weakZeroQueryDLogForger_eq_pure_true`,
  `Cslib.Crypto.BonehBoyenSig.fullEufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true`: `0`-query
  forger witnesses and exact win-law evaluations.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73; expanded version in *Journal of Cryptology* 21(2), pp. 149–177, 2008.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 13.1.1 (Attack Game 13.1; background for the attack games
  in `Security.lean` and `FullWord.lean`).
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control `q`-SDH predicate, recovery, and generator-guess refutation -/

/-- Finite-control concrete predicate on `q`-SDH adversaries over
`encProd encUnary (encQSDHInput P)`. -/
abbrev WithinQSDHControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : QSDHAdversary P) : Prop :=
  WithinControlProfile (encProd encUnary (encQSDHInput P)) (encProd encNat encBits) n B
    fun x => adversary x.1 x.2

/-- Recover asymptotic `QSDHHard` from concrete finite-control `WithinQSDHControl` bounds that are
negligible along every polynomially bounded degree and step profile. -/
theorem qsdhHard_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {ε : (ℕ → ℕ) → ℕ → ControlProfile → ℝ≥0}
    (hQSDH : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      Game.SuccWithin (qsdhGame P deg setup) (WithinQSDHControl P) (ε deg))
    (hneg : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε deg n B) :
    QSDHHard P setup := by
  intro deg hdeg adversary hadv
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg deg hdeg B hB) fun n => hQSDH deg hdeg n B adversary (hw n)

/-- Any concrete resource predicate `Within` admitting `qsdhGuessGen P` at `(n, r)` cannot satisfy
`Game.SuccWithin (qsdhGame P deg setup) Within ε` below `E_{d ← setup n}[(order d)⁻¹]`. -/
theorem not_qsdh_succWithin_of_guessGen (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) {Resource : Type*}
    {Within : ℕ → Resource → QSDHAdversary P → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hw : Within n r (qsdhGuessGen P))
    (hε : ε n r < (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal) :
    ¬ Game.SuccWithin (qsdhGame P deg setup) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (qsdhGuessGen P) hw ?_
  rwa [Game.succProbability, qsdhGame_qsdhGuessGen_apply_true]

/-! ### Weak Boneh–Boyen finite-control concrete security and degree-cap instantiation -/

/-- Encoded input-length envelope passed to `WeakForger.commit` given group-parameter encoding
length `≤ LD`. -/
@[expose] def weakCommitInputLen (n LD : ℕ) : ℕ :=
  2 * n + 1 + LD

private theorem length_weakCommitInput_le (P : PairingGroupFamily) (n : ℕ) {LD : ℕ}
    {d : P.G₀.Desc} (hd : (P.G₀.encDesc d).length ≤ LD) :
    (encProd encUnary P.G₀.encDesc (n, d)).length ≤ weakCommitInputLen n LD := by
  dsimp only [weakCommitInputLen]
  enc_len

/-- Concrete fair-coin sampling slack `3 / 2 ^ n` for Weak Boneh–Boyen (`weakCmaGame`). -/
@[expose] noncomputable def weakCmaConcreteSlack (n : ℕ) : ℝ≥0 :=
  3 / 2 ^ n

/-- Concrete `< 1` regime criterion for `weakCmaConcreteSlack`: `3 < 2 ^ n` (i.e. `2 ≤ n`). -/
theorem weakCmaConcreteSlack_lt_one {n : ℕ} (hn : 2 ≤ n) : weakCmaConcreteSlack n < 1 := by
  unfold weakCmaConcreteSlack
  rw [div_lt_one (by positivity)]
  have hpow : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact_mod_cast (by omega : 3 < 2 ^ n)

/-- Adversary-side two-stage finite-control admissibility predicate on a `WeakForger`: bounds
`A.commit` by `B.1` and `A.forge` by `B.2` directly, with no reference to `qsdhAdversary`. -/
@[expose] def WithinWeakControl (P : PairingGroupFamily) (n : ℕ)
    (B : ControlProfile × ControlProfile) (A : WeakForger P) : Prop :=
  WithinControlProfile (encProd encUnary P.G₀.encDesc) (encProd (encList encNat) A.encState)
      n B.1 (fun x => A.commit x.1 x.2) ∧
    WithinControlProfile
      (encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) A.encState)))
      (encProd encNat encBits) n B.2 (fun ⟨k, pk, sigs, st⟩ => A.forge k pk sigs st)

/-- Every uniform strict-PPT `WeakForger` satisfies `WithinWeakControl` for some pair of
polynomially bounded finite-control profiles across all `n`. -/
theorem exists_withinWeakControl_of_isPPT {P : PairingGroupFamily} {A : WeakForger P}
    (hA : A.IsPPT) :
    ∃ B : ControlProfile × ControlProfile,
      PolynomiallyBounded B.1.profile ∧ PolynomiallyBounded B.2.profile ∧
        ∀ n, WithinWeakControl P n B A := by
  obtain ⟨b₁, hb₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨b₂, hb₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact ⟨(b₁, b₂), hb₁, hb₂, fun n => ⟨hw₁ n, hw₂ n⟩⟩

/-- Lifted `q`-SDH finite-control profile achieved by `qsdhAdversary P deg A` for reduction
overheads `(kGlue, sGlue, c, d)` and forger profile `B = (B.1, B.2)`. -/
@[expose] def weakQSDHControlProfile (kGlue sGlue c d : ℕ)
    (B : ControlProfile × ControlProfile) : ControlProfile where
  tapes := B.1.tapes + B.2.tapes + kGlue
  states := B.1.states + B.2.states + sGlue
  profile :=
    seqTime
      (seqTime
        (seqTime (fun m => 3 * gluePoly c d m + stepEnvelope B.1.profile (gluePoly c d m) + 4)
          (fun k => 2 * gluePoly c d k))
        (fun m => 3 * gluePoly c d m + stepEnvelope B.2.profile (gluePoly c d m) + 4))
      (gluePoly c d)

/-- Polynomial closure of the lifted `weakQSDHControlProfile` step schedule. -/
theorem polynomiallyBounded_weakQSDHControlProfile {kGlue sGlue c d : ℕ}
    {B : ControlProfile × ControlProfile}
    (h₁ : PolynomiallyBounded B.1.profile) (h₂ : PolynomiallyBounded B.2.profile) :
    PolynomiallyBounded (weakQSDHControlProfile kGlue sGlue c d B).profile := by
  have hg := polynomiallyBounded_gluePoly c d
  have hs (t : ℕ → ℕ) (ht : PolynomiallyBounded t) :
      PolynomiallyBounded (fun m => 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) :=
    (((PolynomiallyBounded.const 3).mul hg).add
      ((polynomiallyBounded_stepEnvelope ht).comp hg)).add (.const 4)
  exact polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime
      (polynomiallyBounded_seqTime (hs B.1.profile h₁) ((PolynomiallyBounded.const 2).mul hg))
      (hs B.2.profile h₂)) hg

private theorem computesInControlTimeOn_pullback {α β α' β' : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encA' : α' ↪ List Bool} {encB' : β' ↪ List Bool}
    {tapes states : ℕ} {t' : α' → ℕ}
    {prog : α → ProbComp β} {prog' : α' → ProbComp β'}
    (fA : α → α') (fB : β → β')
    (hA : ∀ a, encA a = encA' (fA a)) (hB : ∀ b, encB b = encB' (fB b))
    (hdist : ∀ a, (ProbComp.eval (prog a)).map fB = ProbComp.eval (prog' (fA a)))
    (h : ComputesInControlTimeOn encA' encB' tapes states t' prog') :
    ComputesInControlTimeOn encA encB tapes states (fun a => t' (fA a)) prog := by
  rcases h with ⟨k, State, hfin, m, hk, hs, hm⟩
  refine ⟨k, State, hfin, m, hk, hs, fun a => ?_⟩
  obtain ⟨hout, hhalt⟩ := hm (fA a)
  refine ⟨?_, by rwa [hA a]⟩
  have hmap : (ProbComp.eval (prog a)).map encB =
      ((ProbComp.eval (prog a)).map fB).map encB' := by
    rw [PMF.map_comp]
    congr 1
    funext b
    exact hB b
  rw [hmap, hdist a, hA a]
  exact hout

private noncomputable def qsdhPrepForge (P : PairingGroupFamily) (deg : ℕ → ℕ) {St : Type}
    (z : ((ℕ × QSDHInput P) × (List ℕ × St)) × ℕ) :
    ℕ × PublicKey P × List (List Bool) × St :=
  let x := z.1.1
  let msgs := z.1.2.1
  let st := z.1.2.2
  let β := z.2
  if deg x.1 < msgs.length then
    (x.1, ⟨x.2.desc, [], x.2.uWord⟩, [], st)
  else
    match qsdhFindZero P x.2.desc x.2.powers msgs with
    | some _ => (x.1, ⟨x.2.desc, [], x.2.uWord⟩, [], st)
    | none =>
      let q := P.G₀.order x.2.desc
      let cap := P.G₀.elemLenBound x.2.desc
      let f := polyProd q β msgs
      let g₀Word := P.G₀.evalPowers cap x.2.desc f x.2.powers
      let sigs := qsdhSimSignatures P cap x.2.desc x.2.powers f msgs
      (x.1, ⟨x.2.desc, g₀Word, x.2.uWord⟩, sigs, st)

private noncomputable def qsdhPost (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (w : (((ℕ × QSDHInput P) × List ℕ) × ℕ) × (ℕ × List Bool)) : ℕ × List Bool :=
  let x := w.1.1.1
  let msgs := w.1.1.2
  let β := w.1.2
  let mStar := w.2.1
  let σWord := w.2.2
  if deg x.1 < msgs.length then
    (0, [])
  else
    match qsdhFindZero P x.2.desc x.2.powers msgs with
    | some m => (m + 1, x.2.powers.getD 0 [])
    | none =>
      let q := P.G₀.order x.2.desc
      let cap := P.G₀.elemLenBound x.2.desc
      let f := polyProd q β msgs
      qsdhFinish P cap x.2.desc x.2.powers f mStar σWord

private theorem computableInPolyTime_qsdhPrepForge (P : PairingGroupFamily) {deg : ℕ → ℕ}
    (hdeg : ComputableInPolyTime deg encUnary encUnary) :
    ComputableInPolyTime (qsdhPrepForge P deg (St := List Bool))
      (encProd (encProd (encProd encUnary (encQSDHInput P)) (encProd (encList encNat) encBits))
        encNat)
      (encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) encBits))) := by
  realize_ppt [qsdhPrepForge, qsdhFindZero, qsdhSimSignatures]

private theorem computableInPolyTime_qsdhPost (P : PairingGroupFamily) {deg : ℕ → ℕ}
    (hdeg : ComputableInPolyTime deg encUnary encUnary) :
    ComputableInPolyTime (qsdhPost P deg)
      (encProd (encProd (encProd (encProd encUnary (encQSDHInput P)) (encList encNat)) encNat)
        (encProd encNat encBits))
      (encProd encNat encBits) := by
  realize_ppt [qsdhPost, qsdhFindZero, qsdhFinish]

private theorem eval_qsdhAdversary_eq_straightLine (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P) (x : ℕ × QSDHInput P) :
    ProbComp.eval
      (((((fun res => (x, res)) <$> A.commit x.1 x.2.desc) >>= fun z₁ =>
        (fun β => (z₁, β)) <$> P.G₀.sampleNonzeroExp z₁.1.1 z₁.1.2.desc) >>= fun z₂ =>
          (fun out => (((z₂.1.1, z₂.1.2.1), z₂.2), out)) <$>
            (pure (qsdhPrepForge P deg z₂) >>= fun p =>
              A.forge p.1 p.2.1 p.2.2.1 p.2.2.2)) >>= fun w =>
        pure (qsdhPost P deg w)) =
      ProbComp.eval (qsdhAdversary P deg A x.1 x.2) := by
  simp only [qsdhAdversary, pmf_norm, Function.comp_def]
  congr 1
  funext ⟨msgs, st⟩
  by_cases hlen : deg x.1 < msgs.length
  · simp [hlen, qsdhPost, PMF.bind_const]
  · cases hzero : qsdhFindZero P x.2.desc x.2.powers msgs with
    | some m => simp [hlen, hzero, qsdhPost, PMF.bind_const]
    | none =>
      simp only [hlen, ↓reduceIte, ProbComp.eval_bind]
      congr 1
      funext β
      simp only [qsdhPrepForge, qsdhPost, hlen, ↓reduceIte, hzero, ProbComp.eval_pure]

private theorem weakQSDHStep1_mono (c d : ℕ) (t : ℕ → ℕ) :
    Monotone (fun m => 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_right c d h
    have h₂ := stepEnvelope_mono t h₁
    dsimp only
    omega

private theorem weakQSDHStep1_le {c₁ d₁ c₂ d₂ c d m : ℕ} {t : ℕ → ℕ}
    (hc₁ : c₁ ≤ c) (hd₁ : d₁ ≤ d) (hc₂ : c₂ ≤ c) (hd₂ : d₂ ≤ d) :
    gluePoly c₁ d₁ m + (2 * gluePoly c₂ d₂ m + stepEnvelope t (gluePoly c₂ d₂ m) + 4) ≤
      3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4 := by
  have h₁ := gluePoly_mono hc₁ hd₁ (le_refl m)
  have h₂ := gluePoly_mono hc₂ hd₂ (le_refl m)
  have hse := stepEnvelope_mono t h₂
  omega

/-- **Finite-control lift of `qsdhAdversary`.** Fixed reduction overheads `(kGlue, sGlue, c, d)`
depending only on `(P, deg)` (independent of `n`, `B`, and the forger `A`, including `A.State` and
`A.encState`) lift any `WithinWeakControl` budget on `A` to `WithinQSDHControl` on
`qsdhAdversary P deg A` at `weakQSDHControlProfile kGlue sGlue c d B`. -/
theorem exists_withinQSDHControl_qsdhAdversary (P : PairingGroupFamily) {deg : ℕ → ℕ}
    (hdeg : ComputableInPolyTime deg encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile × ControlProfile) (A : WeakForger P),
        WithinWeakControl P n B A →
        WithinQSDHControl P n (weakQSDHControlProfile kGlue sGlue c d B)
          (qsdhAdversary P deg A) := by
  let encX := encProd encUnary (encQSDHInput P)
  let encZ1W := encProd encX (encProd (encList encNat) encBits)
  obtain ⟨t₁a, s₁a, c₁a, d₁a, hc₁a, hd₁a, h1a⟩ := exists_prepare_controlTime
    (input := encX) (prepare := fun x => (x.1, x.2.desc)) (by realize_ppt)
  obtain ⟨t₁b, s₁b, c₁b, d₁b, hc₁b, hd₁b, h1b⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := encX) fun _ => rfl)
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2W⟩ := exists_keep_ppt_controlTime
    (input := encZ1W) (program := fun z => P.G₀.sampleNonzeroExp z.1.1 z.1.2.desc) (by realize_ppt)
  obtain ⟨t₃a, s₃a, c₃a, d₃a, hc₃a, hd₃a, h3aW⟩ :=
    exists_pure_controlTime (computableInPolyTime_qsdhPrepForge P hdeg)
  obtain ⟨t₃b, s₃b, c₃b, d₃b, hc₃b, hd₃b, h3b⟩ := exists_keep_controlTime_of_enc
    (enc₀ := encProd encZ1W encNat) (keep₀ := fun z => ((z.1.1, z.1.2.1), z.2)) (by realize_ppt)
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ :=
    exists_pure_controlTime (computableInPolyTime_qsdhPost P hdeg)
  let c := c₁a + c₁b + c₂ + c₃a + c₃b + c₄
  let d := d₁a + d₁b + d₂ + d₃a + d₃b + d₄
  refine ⟨t₄ + (t₃b + (t₃a + 2) + (t₂ + (t₁b + (t₁a + 2)) + 2) + 2) + 2,
    s₁b + (s₁a + compOverheadStates) + s₂ + compOverheadStates +
      (s₃b + (s₃a + compOverheadStates)) + compOverheadStates + s₄ + compOverheadStates,
    c, d, by omega, by omega, fun n B A ⟨hCommit, hForge⟩ => ?_⟩
  let encZ1 := encProd encX (encProd (encList encNat) A.encState)
  let fZ1 := fun z : (ℕ × QSDHInput P) × List ℕ × A.State => (z.1, (z.2.1, A.encState z.2.2))
  let fZ2 := fun z : ((ℕ × QSDHInput P) × List ℕ × A.State) × ℕ => (fZ1 z.1, z.2)
  let step1 (t : ℕ → ℕ) (m : ℕ) := 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4
  have hs1 := (h1b (h1a hCommit)).mono le_rfl le_rfl
    (t₂ := fun x => step1 B.1.profile (encX x).length)
    fun _ => weakQSDHStep1_le (by omega) (by omega) (by omega) (by omega)
  have hs2 := (computesInControlTimeOn_pullback (encA := encZ1) (encB := encProd encZ1 encNat)
    (prog := fun z => (fun β => (z, β)) <$> P.G₀.sampleNonzeroExp z.1.1 z.1.2.desc)
    fZ1 fZ2 (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [pmf_norm]; rfl) h2W).mono
    le_rfl le_rfl (t₂ := fun z => 2 * gluePoly c d (encZ1 z).length) fun _ =>
      Nat.mul_le_mul_left 2 (gluePoly_mono (by omega) (by omega) le_rfl)
  have hs3a := computesInControlTimeOn_pullback (encA := encProd encZ1 encNat)
    (encB := encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) A.encState)))
    (prog := fun z => pure (qsdhPrepForge P deg z))
    fZ2 (fun p => (p.1, p.2.1, p.2.2.1, A.encState p.2.2.2)) (fun _ => rfl) (fun _ => rfl)
    (fun z => by
      simp only [ProbComp.eval_pure, PMF.pure_map, qsdhPrepForge, fZ2, fZ1]
      split_ifs <;> try rfl
      cases qsdhFindZero P z.1.1.2.desc z.1.1.2.powers z.1.2.1 <;> rfl) h3aW
  have hs3ab := hs3a.bind
    (t₂' := fun z => stepEnvelope B.2.profile (gluePoly c₃a d₃a (encProd encZ1 encNat z).length))
    hForge fun z p hp => by
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
      exact hp ▸ le_stepEnvelope B.2.profile (hs3a.length_le z (by simp))
  have hs3 := (h3b (f := fZ2) (fun _ => rfl) hs3ab).mono le_rfl le_rfl
    (t₂ := fun z => step1 B.2.profile (encProd encZ1 encNat z).length)
    fun _ => weakQSDHStep1_le (by omega) (by omega) (by omega) (by omega)
  have hs4 := h4.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hcomb := ((hs1.bind_seqTime (t₁ := step1 B.1.profile)
    (fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right c d h)) hs2).bind_seqTime
      (weakQSDHStep1_mono c d B.2.profile) hs3).bind_seqTime (gluePoly_mono_right c d) hs4
  dsimp only [WithinQSDHControl, WithinControlProfile, WithinGlobalControlProfile,
    weakQSDHControlProfile]
  exact (hcomb.mono (by omega) (by omega) fun _ => le_rfl).congr
    (eval_qsdhAdversary_eq_straightLine P deg A)

/-- **Concrete finite-control Weak Boneh–Boyen security from `q`-SDH.** There exist reduction
overheads `(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`, existential rather than numeric constants)
depending only on `(P, deg)` (independent of `setup`, `LD`, `εQSDH`, `n`, `B`, and `A`) such that
for any descriptor schedule `setup` with encoding length bounded by `LD` and any concrete
finite-control `q`-SDH bound `εQSDH`, every `WeakForger` obeying `WithinWeakControl` whose
commit-stage step envelope fits within `deg n` has Weak-CMA success probability at most
`εQSDH n (weakQSDHControlProfile kGlue sGlue c d B) + weakCmaConcreteSlack n`. -/
theorem exists_weakCma_succWithin_of_qsdhControlWithin (P : BiDecodablePairingGroupFamily)
    {deg : ℕ → ℕ} (hdeg : ComputableInPolyTime deg encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF P.G₀.Desc) {LD : ℕ → ℕ},
        (∀ n, ∀ desc ∈ (setup n).support, (P.G₀.encDesc desc).length ≤ LD n) →
        ∀ {εQSDH : ℕ → ControlProfile → ℝ≥0},
          Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup)
            (WithinQSDHControl P.toPairingGroupFamily) εQSDH →
          Game.SuccWithin (weakCmaGame P setup)
            (fun n (B : ControlProfile × ControlProfile) A =>
              stepEnvelope B.1.profile (weakCommitInputLen n (LD n)) ≤ deg n ∧
                WithinWeakControl P.toPairingGroupFamily n B A)
            (fun n B =>
              εQSDH n (weakQSDHControlProfile kGlue sGlue c d B) + weakCmaConcreteSlack n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hred⟩ :=
    exists_withinQSDHControl_qsdhAdversary P.toPairingGroupFamily hdeg
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun setup {LD} hGroup {εQSDH} hQSDH n B A ⟨hcap, hA⟩ => ?_⟩
  have hbound : ∀ desc ∈ (setup n).support,
      ∀ res ∈ (ProbComp.eval (A.commit n desc)).support, res.1.length ≤ deg n := by
    intro desc hdesc res hres
    have hlen1 := length_le_length_encList encNat res.1
    have hlen2 := length_le_encProd_left (encList encNat) A.encState res
    have hlen3 := hA.1.length_le (n, desc) hres
    have hlenIn := length_weakCommitInput_le P.toPairingGroupFamily n (hGroup n desc hdesc)
    exact hlen1.trans (hlen2.trans (hlen3.trans ((le_stepEnvelope B.1.profile hlenIn).trans hcap)))
  exact (succProbability_weakCmaGame_le P deg setup A n hbound).trans
    (add_le_add (hQSDH n _ _ (hred n B A hA)) le_rfl)

/-- Degree-cap instantiation of `succProbability_weakCmaGame_le`: derives `deg := stepEnvelope
t₁ (weakCommitInputLen n LD)` from a halting `ComputesInTimeOn` commit clock `t₁` without
existential schedule unpacking (this does not bound the running time of `qsdhAdversary`). -/
theorem succProbability_weakCmaGame_le_of_computesInTimeOn
    (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) {LD : ℕ} {t₁ : ℕ → ℕ}
    (hGroup : ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ LD)
    (hCommit : ComputesInTimeOn (encProd encUnary P.G₀.encDesc)
      (encProd (encList encNat) A.encState)
      (fun x => t₁ (encProd encUnary P.G₀.encDesc x).length) (fun x => A.commit x.1 x.2)) :
    let deg := fun _ : ℕ => stepEnvelope t₁ (weakCommitInputLen n LD)
    Game.succProbability (weakCmaGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (qsdhAdversary P.toPairingGroupFamily deg A) n) + weakCmaConcreteSlack n := by
  intro deg
  refine succProbability_weakCmaGame_le P deg setup A n fun d hd res hres => ?_
  have hlen1 := length_le_length_encList encNat res.1
  have hlen2 := length_le_encProd_left (encList encNat) A.encState res
  have hlen3 := hCommit.length_le (n, d) hres
  have hlenIn := length_weakCommitInput_le P.toPairingGroupFamily n (hGroup d hd)
  exact hlen1.trans (hlen2.trans (hlen3.trans (le_stepEnvelope t₁ hlenIn)))

/-! ### Full Boneh–Boyen concrete slack and degree/query-cap instantiations -/

/-- Encoded input-length envelope passed to `FullForger` given group-parameter encoding length
`≤ LD`, `G₀` element encoding length `≤ LE₀`, and `G₁` element encoding length `≤ LE₁`. -/
@[expose] def fullForgerInputLen (n LD LE₀ LE₁ : ℕ) : ℕ :=
  2 * n + 1 + (2 * LD + 1 + (2 * LE₀ + 1 + (2 * LE₁ + 1 + LE₁)))

private theorem length_fullForgerInput_le (P : PairingGroupFamily) (n : ℕ) {LD LE₀ LE₁ : ℕ}
    {d : P.G₀.Desc} {g₀ : P.G₀.Carrier d} {u v : P.G₁.Carrier d}
    (hd : (P.G₀.encDesc d).length ≤ LD) (hg₀ : (P.G₀.encode d g₀).length ≤ LE₀)
    (hu : (P.G₁.encode d u).length ≤ LE₁) (hv : (P.G₁.encode d v).length ≤ LE₁) :
    (encProd encUnary (encFullPublicKeyWord P)
      (n, ⟨d, P.G₀.encode d g₀, P.G₁.encode d u, P.G₁.encode d v⟩)).length ≤
      fullForgerInputLen n LD LE₀ LE₁ := by
  dsimp only [fullForgerInputLen]
  enc_len [encFullPublicKeyWord_apply]

/-- Concrete statistical slack for `fullSufCmaWordGame` and `fullEufCmaWordGame` at query cap `qₛ`,
expected inverse group order `invOrderExp = (∑' d, setup n d * (order d)⁻¹).toNNReal`, and
security parameter `n`: `(4 * qₛ) * invOrderExp + (3 * qₛ + 7) / 2 ^ n`. -/
@[expose] noncomputable def fullCmaConcreteSlack (qₛ : ℕ) (invOrderExp : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ((4 * qₛ : ℕ) : ℝ≥0) * invOrderExp + ((3 * qₛ + 7 : ℕ) : ℝ≥0) / 2 ^ n

/-- Concrete `< 1` regime criterion for `fullCmaConcreteSlack`: if `invOrderExp ≤ invDenom⁻¹` with
`8 * qₛ < invDenom` and `2 * (3 * qₛ + 7) < 2 ^ n`, then
`fullCmaConcreteSlack qₛ invOrderExp n < 1`. -/
theorem fullCmaConcreteSlack_lt_one {qₛ invDenom n : ℕ} {invOrderExp : ℝ≥0}
    (hinv : invOrderExp ≤ (invDenom : ℝ≥0)⁻¹)
    (hq : 8 * qₛ < invDenom) (hn : 2 * (3 * qₛ + 7) < 2 ^ n) :
    fullCmaConcreteSlack qₛ invOrderExp n < 1 := by
  unfold fullCmaConcreteSlack
  have hinvPos : 0 < invDenom := by omega
  have h1 : ((4 * qₛ : ℕ) : ℝ≥0) * invOrderExp < (1 / 2 : ℝ≥0) := by
    refine (mul_le_mul_of_nonneg_left hinv zero_le).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : (0 : ℝ≥0) < invDenom), one_div,
      ← div_eq_inv_mul, lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
    exact_mod_cast (by omega : 4 * qₛ * 2 < invDenom)
  have h2 : ((3 * qₛ + 7 : ℕ) : ℝ≥0) / 2 ^ n < (1 / 2 : ℝ≥0) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ n), one_div, ← div_eq_inv_mul,
      lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
    exact_mod_cast (by omega : (3 * qₛ + 7) * 2 < 2 ^ n)
  calc
    ((4 * qₛ : ℕ) : ℝ≥0) * invOrderExp + ((3 * qₛ + 7 : ℕ) : ℝ≥0) / 2 ^ n <
        (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) := add_lt_add h1 h2
    _ = 1 := by norm_num

/-- Degree/query-cap instantiation of `succProbability_fullSufCmaWordGame_le` from any
length-indexed query bound `qₐ` via `fullForgerInputLen`: tracks the explicit signing-query cap
`Qₛ` without existential schedule unpacking (this does not bound the running time of
`fullType1QSDHAdversary` or `fullType2QSDHAdversary`). -/
theorem succProbability_fullSufCmaWordGame_le_of_queryBounded
    (P : BiDecodablePairingGroupFamily) (deg : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (A : FullForger P.toPairingGroupFamily) (n : ℕ) {LD LE₀ LE₁ : ℕ} {qₐ : ℕ → ℕ}
    (hGroup : ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ LD ∧
        (∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ LE₀) ∧
        (∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ LE₁))
    (hA : ∀ x : ℕ × FullPublicKeyWord P.toPairingGroupFamily,
      (A x.1 x.2).IsQueryBounded
        (qₐ (encProd encUnary (encFullPublicKeyWord P.toPairingGroupFamily) x).length))
    (hdeg : stepEnvelope qₐ (fullForgerInputLen n LD LE₀ LE₁) ≤ deg n) :
    let Qₛ := fun _ : ℕ => stepEnvelope qₐ (fullForgerInputLen n LD LE₀ LE₁)
    Game.succProbability (fullSufCmaWordGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType1QSDHAdversary P.toPairingGroupFamily Qₛ A) n) +
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType2QSDHAdversary P.toDecodablePairingGroupFamily Qₛ A) n) +
      fullCmaConcreteSlack (Qₛ n)
        (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal n := by
  intro Qₛ
  have hqb : ∀ d ∈ (setup n).support, ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded
        (Qₛ n) := by
    intro d hd pk
    obtain ⟨hdLen, hE₀, hE₁⟩ := hGroup d hd
    have hlen := length_fullForgerInput_le P.toPairingGroupFamily n hdLen
      (hE₀ pk.g₀') (hE₁ pk.u) (hE₁ pk.v)
    exact (hA (n, ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩)).mono
      (le_stepEnvelope qₐ hlen)
  simpa only [fullCmaConcreteSlack, add_assoc] using
    succProbability_fullSufCmaWordGame_le P deg Qₛ setup A n hdeg hqb

/-- Degree/query-cap instantiation of `succProbability_fullSufCmaWordGame_le` deriving the
signing-query cap `Qₛ := stepEnvelope tₐ (fullForgerInputLen n LD LE₀ LE₁)` from
`ComputesOracleInTimeOn.isQueryBounded` (this does not bound the running time of
`fullType1QSDHAdversary` or `fullType2QSDHAdversary`). -/
theorem succProbability_fullSufCmaWordGame_le_of_computesOracleInTimeOn
    (P : BiDecodablePairingGroupFamily) (deg : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (A : FullForger P.toPairingGroupFamily) (n : ℕ) {LD LE₀ LE₁ : ℕ} {tₐ : ℕ → ℕ}
    (hGroup : ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ LD ∧
        (∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ LE₀) ∧
        (∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ LE₁))
    (hA : ComputesOracleInTimeOn
      (encProd encUnary (encFullPublicKeyWord P.toPairingGroupFamily))
      (encProd encNat encFullSigWord)
      (fun x => tₐ (encProd encUnary (encFullPublicKeyWord P.toPairingGroupFamily) x).length)
      (fun input => A input.1 input.2))
    (hdeg : stepEnvelope tₐ (fullForgerInputLen n LD LE₀ LE₁) ≤ deg n) :
    let Qₛ := fun _ : ℕ => stepEnvelope tₐ (fullForgerInputLen n LD LE₀ LE₁)
    Game.succProbability (fullSufCmaWordGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType1QSDHAdversary P.toPairingGroupFamily Qₛ A) n) +
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType2QSDHAdversary P.toDecodablePairingGroupFamily Qₛ A) n) +
      fullCmaConcreteSlack (Qₛ n)
        (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal n :=
  succProbability_fullSufCmaWordGame_le_of_queryBounded
    P deg setup A n hGroup (fun _ => hA.isQueryBounded _) hdeg

/-! ### `0`-query uniform strict-PPT `G₁` exponent-decoding refutation witnesses -/

/-- A `0`-message uniform strict-PPT Weak Boneh–Boyen forger exploiting any deterministic `G₁`
exponent extractor `decodeG1Exp`: commits to `[]`, recovers `x` from `pk.uWord`, sets
`mStar = (q - x % q + 1) % q` so `x + mStar = 1 (mod q)`, and outputs `(mStar, pk.g₀Word)`. -/
@[expose] def weakZeroQueryDLogForger (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : WeakForger P where
  State := List Bool
  encState := encBits
  commit _ _ := pure ([], [])
  forge _ pk _ _ :=
    let q := P.G₀.order pk.desc
    let x := decodeG1Exp (pk.desc, pk.uWord)
    let mStar := (q - x % q + 1) % q
    pure (mStar, pk.g₀Word)

/-- `weakZeroQueryDLogForger` is uniformly strict PPT whenever `decodeG1Exp` is computable in
polynomial time. -/
theorem isPPT_weakZeroQueryDLogForger (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (weakZeroQueryDLogForger P decodeG1Exp).IsPPT := by
  refine ⟨by realize_ppt [weakZeroQueryDLogForger], ?_⟩
  realize_ppt [weakZeroQueryDLogForger]

private theorem verify_zeroQueryDLog_scalar {q : ℕ} (hq : q.Prime) (xNat x : ℕ)
    (hx : (xNat : ZMod q) = (x : ZMod q)) :
    (x : ZMod q) + (((q - xNat % q + 1) % q : ℕ) : ZMod q) = 1 := by
  have hlt : xNat % q < q := Nat.mod_lt _ hq.pos
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_mod,
    Nat.cast_one, ← hx]
  ring

/-- `weakZeroQueryDLogForger` wins `weakCmaGame` with exact law `PMF.pure true` (`0` messages). -/
theorem weakCmaGame_weakZeroQueryDLogForger_eq_pure_true (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (n : ℕ) :
    weakCmaGame P setup (weakZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp) n =
      PMF.pure true := by
  simp only [weakCmaGame, weakZeroQueryDLogForger, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  obtain ⟨hpkd, -, hα1, hαlt, hg₀, hu⟩ := mem_support_weakKeyGen P.toPairingGroupFamily n d hkeys
  rcases pk with ⟨d', g₀W, uW⟩
  dsimp only at hpkd hα1 hαlt hg₀ hu
  subst d' g₀W uW
  have hq : (P.G₀.order d).Prime := P.G₀.prime_order d
  let q := P.G₀.order d
  let xNat := decodeG1Exp (d, P.G₁.encode d ((sk.xNat : ZMod q) • P.G₁.generator d))
  let mStar := (q - xNat % q + 1) % q
  have hxm : (sk.xNat : ZMod q) + (mStar : ZMod q) = 1 :=
    verify_zeroQueryDLog_scalar hq xNat sk.xNat (hExp d (sk.xNat : ZMod q))
  have hα0 : (sk.αNat : ZMod q) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hαlt, ZMod.val_zero] at hval
    omega
  have hg₀ne : P.G₀.encode d ((sk.αNat : ZMod q) • P.G₀.generator d) ≠ P.G₀.encode d 0 :=
    fun h => hα0 (P.G₀.smul_generator_injective d (by simpa using P.G₀.encode_injective d h))
  have hver : weakVerifyWord P ⟨d, P.G₀.encode d ((sk.αNat : ZMod q) • P.G₀.generator d),
      P.G₁.encode d ((sk.xNat : ZMod q) • P.G₁.generator d)⟩ mStar
      (P.G₀.encode d ((sk.αNat : ZMod q) • P.G₀.generator d)) = true := by
    rw [weakVerifyWord_eq_true_iff]
    refine ⟨P.toDecodableG₀.isElem_encode d _, P.toDecodableG₀.isElem_encode d _, hg₀ne,
      P.G₁Dec.isElem_encode d _, ?_⟩
    rw [P.G₁.smul_encode, P.G₁.add_encode, ← add_smul, hxm, one_smul]
  dsimp only [mStar, xNat, q] at hver
  exact congrArg PMF.pure hver

/-- Any concrete resource predicate `Within` admitting `weakZeroQueryDLogForger P decodeG1Exp`
at `(n, r)` cannot satisfy `Game.SuccWithin (weakCmaGame P setup) Within ε` below `1` when `G₁`
generator exponents are decodable by `decodeG1Exp`. -/
theorem not_weakCma_succWithin_of_zeroQueryDLog (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    {Resource : Type*} {Within : ℕ → Resource → WeakForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (weakZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (weakCmaGame P setup) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (weakZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp)
    hw ?_
  rw [weakCmaGame_weakZeroQueryDLogForger_eq_pure_true P setup hExp n]
  simpa [Game.succProbability] using hε

/-- Asymptotic `WeakCMA` refutation whenever `G₁` generator exponents are efficiently decodable. -/
theorem not_weakCma_of_zeroQueryDLog (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ WeakCMA P setup := by
  intro hWeak
  exact not_negligible_const (c := 1) one_ne_zero <| by
    simpa only [weakCmaGame_weakZeroQueryDLogForger_eq_pure_true P setup hExp,
      Game.succProbability_pure_true] using hWeak _ (isPPT_weakZeroQueryDLogForger _ hExpPoly)

private def qsdhZeroQueryDLogAdversary (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : QSDHAdversary P :=
  fun _ inp =>
    let q := P.G₀.order inp.desc
    let x := decodeG1Exp (inp.desc, inp.uWord)
    pure ((q - x % q + 1) % q, P.G₀.encode inp.desc (P.G₀.generator inp.desc))

private theorem isPPT_qsdhZeroQueryDLogAdversary (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (qsdhZeroQueryDLogAdversary P decodeG1Exp).IsPPT := by
  rw [QSDHAdversary.IsPPT]
  realize_ppt [qsdhZeroQueryDLogAdversary]

/-- Asymptotic `QSDHHard` refutation whenever `G₁` generator exponents are efficiently decodable
(directly via `qsdhZeroQueryDLogAdversary`, without requiring `DecodablePairingGroupFamily` or a
polynomial-length setup hypothesis). -/
theorem not_qsdhHard_of_zeroQueryDLog (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ QSDHHard P setup := by
  intro hQSDH
  have hneg := hQSDH (fun _ => 0) (PolynomiallyBounded.const 0)
    (qsdhZeroQueryDLogAdversary P decodeG1Exp) (isPPT_qsdhZeroQueryDLogAdversary P hExpPoly)
  have hwin : ∀ n, qsdhGame P (fun _ => 0) setup
      (qsdhZeroQueryDLogAdversary P decodeG1Exp) n = PMF.pure true := fun n => by
    simp only [qsdhGame, qsdhZeroQueryDLogAdversary, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun x _ => ?_
    have hq : (P.G₀.order d).Prime := P.G₀.prime_order d
    have : Fact (P.G₀.order d).Prime := ⟨hq⟩
    have hxm : x + (((P.G₀.order d -
        decodeG1Exp (d, P.G₁.encode d (x • P.G₁.generator d)) % P.G₀.order d + 1) %
        P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) = 1 := by
      simpa only [ZMod.natCast_zmod_val] using
        verify_zeroQueryDLog_scalar hq _ x.val
          (by simpa only [ZMod.natCast_zmod_val] using hExp d x)
    rw [hxm]
    simp
  simp only [hwin, Game.succProbability_pure_true] at hneg
  exact not_negligible_const (c := 1) one_ne_zero hneg

/-- A `0`-query uniform strict-PPT adaptive `FullForger` exploiting any deterministic `G₁` exponent
extractor `decodeG1Exp`: recovers `x` from `pk.uWord`, sets `mStar = (q - x % q + 1) % q`, and
outputs `(mStar, ⟨pk.g₀Word, 0⟩)`. -/
@[expose] def fullZeroQueryDLogForger (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : FullForger P :=
  fun _ pk =>
    let q := P.G₀.order pk.desc
    let x := decodeG1Exp (pk.desc, pk.uWord)
    let mStar := (q - x % q + 1) % q
    pure (mStar, ⟨pk.g₀Word, 0⟩)

/-- `fullZeroQueryDLogForger` makes `0` signing queries on every input. -/
theorem isQueryBounded_fullZeroQueryDLogForger (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) (n : ℕ) (pk : FullPublicKeyWord P) :
    (fullZeroQueryDLogForger P decodeG1Exp n pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `fullZeroQueryDLogForger` is uniformly strict oracle PPT whenever `decodeG1Exp` is computable
in polynomial time. -/
theorem isPPT_fullZeroQueryDLogForger (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (fullZeroQueryDLogForger P decodeG1Exp).IsPPT := by
  rw [FullForger.IsPPT]
  realize_ppt [fullZeroQueryDLogForger]

private theorem fullVerifyWord_zeroQueryDLog (P : BiDecodablePairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (n : ℕ) (d : P.G₀.Desc) {pk : FullPublicKeyWord P.toPairingGroupFamily}
    {sk : FullSecretKeyWord P.toPairingGroupFamily}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (fullKeyGenWord P.toPairingGroupFamily n d)).support) :
    let q := P.G₀.order pk.desc
    let x := decodeG1Exp (pk.desc, pk.uWord)
    let mStar := (q - x % q + 1) % q
    fullVerifyWord P pk mStar ⟨pk.g₀Word, 0⟩ = true := by
  supp_cases hkeys [fullKeyGenWord] with ⟨γ, hγ, x, -, y, hy, rfl, rfl⟩
  have hq : (P.G₀.order d).Prime := P.G₀.prime_order d
  let q := P.G₀.order d
  have hγ0 : (γ : ZMod q) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hγ
  have hy0 : (y : ZMod q) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hy
  let xNat := decodeG1Exp (d, P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d)))
  let mStar := (q - xNat % q + 1) % q
  have hxEq : xNat = decodeG1Exp (d, P.G₁.encode d ((x : ZMod q) • P.G₁.generator d)) := by
    dsimp only [xNat]
    rw [P.G₁.smul_encode]
  have hxm : (x : ZMod q) + (mStar : ZMod q) = 1 :=
    verify_zeroQueryDLog_scalar hq xNat x (hxEq ▸ hExp d (x : ZMod q))
  have he0 : P.isElem₀ (d, P.G₀.encode d ((γ : ZMod q) • P.G₀.generator d)) = true :=
    P.toDecodableG₀.isElem_encode d _
  have hg₀ne : (P.G₀.encode d ((γ : ZMod q) • P.G₀.generator d) != P.G₀.encode d 0) = true :=
    bne_iff_ne.mpr fun h =>
      hγ0 (P.G₀.smul_generator_injective d (by simpa using P.G₀.encode_injective d h))
  have heU : P.isElem₁ (d, P.G₁.encode d ((x : ZMod q) • P.G₁.generator d)) = true :=
    P.G₁Dec.isElem_encode d _
  have heV : P.isElem₁ (d, P.G₁.encode d ((y : ZMod q) • P.G₁.generator d)) = true :=
    P.G₁Dec.isElem_encode d _
  have hvne : (P.G₁.encode d ((y : ZMod q) • P.G₁.generator d) != P.G₁.encode d 0) = true :=
    bne_iff_ne.mpr fun h =>
      hy0 (P.G₁.toFamily.smul_generator_injective d (by simpa using P.G₁.encode_injective d h))
  dsimp only [mStar] at hxm
  rw [hxEq] at hxm
  dsimp only [q] at hxm
  dsimp only
  simp only [fullVerifyWord, hq.pos, decide_true, P.G₀.smul_encode, he0, hg₀ne, P.G₁.smul_encode,
    heU, heV, hvne, P.G₁.add_encode, Bool.true_and, Nat.cast_zero, zero_smul, add_zero]
  rw [← add_smul, hxm, one_smul, beq_self_eq_true]

/-- `fullZeroQueryDLogForger` wins `fullEufCmaWordGame` with exact law `PMF.pure true`. -/
theorem fullEufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (n : ℕ) :
    fullEufCmaWordGame P setup (fullZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp) n =
      PMF.pure true := by
  simp only [fullEufCmaWordGame, fullZeroQueryDLogForger,
    ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  simp [fullVerifyWord_zeroQueryDLog P hExp n d hkeys]

/-- Any concrete resource predicate `Within` admitting `fullZeroQueryDLogForger P decodeG1Exp`
at `(n, r)` cannot satisfy `Game.SuccWithin (fullEufCmaWordGame P setup) Within ε` below `1` when
`G₁` generator exponents are decodable by `decodeG1Exp`. -/
theorem not_fullEufCma_succWithin_of_zeroQueryDLog (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    {Resource : Type*} {Within : ℕ → Resource → FullForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (fullZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fullEufCmaWordGame P setup) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (fullZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp)
    hw ?_
  rw [fullEufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true P setup hExp n]
  simpa [Game.succProbability] using hε

/-- Asymptotic `FullEUFCMA` refutation whenever `G₁` generator exponents are efficiently decodable
(which also rules out `FullSUFCMA` via `succProbability_fullEufCmaWordGame_le_sufCma`). -/
theorem not_fullEufCma_of_zeroQueryDLog (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ FullEUFCMA P setup := by
  intro hFull
  exact not_negligible_const (c := 1) one_ne_zero <| by
    simpa only [fullEufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true P setup hExp,
      Game.succProbability_pure_true] using hFull _ (isPPT_fullZeroQueryDLogForger _ hExpPoly)

end Cslib.Crypto.BonehBoyenSig
