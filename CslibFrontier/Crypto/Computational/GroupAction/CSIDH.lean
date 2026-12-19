/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GroupAction.Basic
public import CslibFrontier.Crypto.Computational.KeyExchange
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Commutative group-action (CSIDH) key exchange

This module formalizes CSIDH / Couveignes–Rostovtsev–Stolbunov commutative group-action key
exchange ([Smith2018], Section 10, Algorithms 7–8, p. 16, and Section 14, pp. 26–28) over an
arbitrary `GroupActionFamily`, instantiating the canonical `Cslib.Crypto.KeyExchange` interface
(`CslibFrontier.Crypto.Computational.KeyExchange`).

Alice and Bob agree on public parameters `d : F.Desc` with base element `x₀ = F.base d`. Alice
samples `a ∈ F.Group d` and sends `eA = a ★ x₀`; Bob samples `b ∈ F.Group d` and sends
`eB = b ★ x₀`. Alice outputs `a ★ eB` and Bob outputs `b ★ eA`. By commutativity of the abelian
group action (`HardHomogeneousSpace.act_comm`), both output `(a + b) ★ x₀`.

We formalize both execution models and the corresponding attacks:

* **Ideal-uniform execution (`csidhExecution`, `csidhKeyExchange`)**: Alice and Bob draw exact
  uniform elements from `PMF.uniformOfFintype (F.Group d)`. Exact game identities relate its
  eavesdropping games (`KeyExchange.realGame`, `KeyExchange.idealGame` with `csidhIdealKey`) to
  `gaDDHRealGame` and `gaDDHRandomGame`, providing the private ideal-sampling step
  (`GADDH.csidhKeyExchange_eavSecure_ideal`) consumed by the fair-coin theorem below.
* **Fair-coin strict-PPT execution (`csidhExecutionProb`, `csidhKeyExchangeProb`)**: Alice and Bob
  sample secrets with the family's fair-coin PPT sampler `F.sampleGroup n d`, giving an explicit
  uniform strict-PPT execution certificate (`isPPTOn_csidhExecutionProb`), exact correctness
  (`csidhKeyExchangeProb_correct`), statistical closeness `2 * F.sampleErr n` to ideal execution
  (`advantage_bind_csidhKeyExchangeProb_le`), explicit `4 * F.sampleErr n` passive-eavesdropping
  loss (`advantage_eavGame_csidhKeyExchangeProb_le`), and `EavSecureForTarget` under `GADDH`
  (`GADDH.csidhKeyExchangeProb_eavSecure`).
* **Active man-in-the-middle attack (`csidhMitmExecution`)**: an active adversary substituting
  fresh shares `a' ★ x₀` and `b' ★ x₀` shares Alice's key with Alice and Bob's key with Bob
  (`csidhMitmExecution_keys`) while preserving the exact view distribution of both parties
  (`map_aliceView_csidhMitmExecution`, `map_bobView_csidhMitmExecution`).
* **Negative attack & non-vacuity witnesses**:
  * On the trivial additive translation family `zmodTranslationFamily`, an explicit PPT
    eavesdropper distinguishes the real shared key with exact advantage `1 - 1 / q`, refuting
    `EavSecureForTarget` on both ideal and fair-coin CSIDH (`not_eavSecure_zmodCSIDHKeyExchange`,
    `not_eavSecure_zmodCSIDHKeyExchangeProb`).
  * A broken variant (`leakingCSIDHKeyExchange`) that appends Alice's secret to the transcript
    remains correct (`leakingCSIDHKeyExchange_correct`) yet is broken with advantage `≥ 1 / 2` on
    any family with `2 ≤ |G|` (`not_eavSecure_leakingCSIDHKeyExchange`).
  * A dummy constant-`false` eavesdropper achieves advantage `0 < 1` on fair-coin CSIDH
    (`advantage_csidhProbEav_constFalse`).

## Main definitions

* `Cslib.Crypto.GroupActionFamily.CSIDHTranscript`, `encCSIDHTranscript`, `CSIDHKey`,
  `encCSIDHKey`: transcripts, keys, and encodings.
* `Cslib.Crypto.GroupActionFamily.csidhExecution`, `csidhKeyExchange`, `csidhIdealKey`:
  ideal-uniform CSIDH key exchange and its uniform ideal-key law.
* `Cslib.Crypto.GroupActionFamily.csidhExecutionProb`, `csidhKeyExchangeProb`: fair-coin
  strict-PPT CSIDH key exchange.
* `Cslib.Crypto.GroupActionFamily.csidhEavToGADDH`: reduction from passive eavesdropping to GA-DDH.
* `Cslib.Crypto.GroupActionFamily.CSIDHMitmOutcome`, `csidhMitmExecution`: active MITM attack.
* `Cslib.Crypto.GroupActionFamily.LeakingCSIDHTranscript`, `leakingCSIDHKeyExchange`,
  `leakingCSIDHEavesdropper`: broken leaking-secret CSIDH variant and PPT attacker.

## Main results

* `Cslib.Crypto.GroupActionFamily.csidhKeyExchange_correct`,
  `Cslib.Crypto.GroupActionFamily.csidhKeyExchangeProb_correct`,
  `Cslib.Crypto.GroupActionFamily.isPPTOn_csidhExecutionProb`: correctness and PPT efficiency.
* `Cslib.Crypto.GroupActionFamily.isPPT_csidhEavToGADDH`,
  `Cslib.Crypto.GroupActionFamily.advantage_eavGame_csidhKeyExchangeProb_le`,
  `Cslib.Crypto.GroupActionFamily.GADDH.csidhKeyExchangeProb_eavSecure`: passive eavesdropper
  security of fair-coin CSIDH under `GADDH`.
* `Cslib.Crypto.GroupActionFamily.csidhMitmExecution_keys`,
  `Cslib.Crypto.GroupActionFamily.map_aliceView_csidhMitmExecution`,
  `Cslib.Crypto.GroupActionFamily.map_bobView_csidhMitmExecution`: active MITM attack witnesses.
* `Cslib.Crypto.GroupActionFamily.not_eavSecure_leakingCSIDHKeyExchange`,
  `Cslib.Crypto.not_eavSecure_zmodCSIDHKeyExchange`,
  `Cslib.Crypto.not_eavSecure_zmodCSIDHKeyExchangeProb`: negative eavesdropping attack witnesses.

## References

* [B. Smith, *Pre- and Post-Quantum Diffie–Hellman from Groups, Actions, and Isogenies*][Smith2018],
  arXiv:1809.04803v3, Sections 10 and 14 (Algorithms 7–8, p. 16; pp. 26–28).
* [M. Zhandry, *Quantum Money from Abelian Group Actions*][Zhandry2025], arXiv:2307.12120v5,
  Section 2.3 (Assumption 2.6, p. 18).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 10.1 and 10.4.1 (pp. 399–400, 407–408).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace GroupActionFamily

open KeyExchange (Eavesdropper View realView idealView)

variable (F : GroupActionFamily)

/-! ### Transcripts, keys, and encodings -/

/-- A CSIDH key-exchange transcript: public parameters `d` together with Alice's public share
`a ★ x₀` and Bob's public share `b ★ x₀`. -/
structure CSIDHTranscript where
  /-- Public parameters selecting the hard homogeneous space. -/
  params : F.Desc
  /-- Alice's public share `a ★ x₀`. -/
  aliceShare : F.Elem params
  /-- Bob's public share `b ★ x₀`. -/
  bobShare : F.Elem params

/-- Encoding of a CSIDH transcript (`encCSIDHTranscript_apply`). -/
enc_structure encCSIDHTranscript (F : GroupActionFamily) : CSIDHTranscript F where
  params : F.encDesc,
  aliceShare : (F.encElem params) using ((F.encElem params).injective),
  bobShare : (F.encElem params) using ((F.encElem params).injective)

/-- A CSIDH shared key is a set element in the space named by the transcript. -/
abbrev CSIDHKey (t : F.CSIDHTranscript) : Type :=
  F.Elem t.params

/-- Encoding of a CSIDH shared key in the space named by the transcript. -/
@[expose] def encCSIDHKey (t : F.CSIDHTranscript) : F.CSIDHKey t ↪ List Bool :=
  F.encElem t.params

/-- Evaluating `encCSIDHKey` applies `F.encElem t.params`. -/
@[simp] theorem encCSIDHKey_apply (t : F.CSIDHTranscript) (k : F.CSIDHKey t) :
    F.encCSIDHKey t k = F.encElem t.params k := rfl

variable {F} in
/-- Encoding a computed CSIDH key is polynomial-time when its element encoding is. -/
@[fun_prop] theorem computableInPolyTime_encCSIDHKey {α : Type} {enc : α ↪ List Bool}
    {t : α → F.CSIDHTranscript} {k : (a : α) → F.CSIDHKey (t a)}
    (h : ComputableInPolyTime (fun a => F.encElem (t a).params (k a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encCSIDHKey (t a) (k a)) enc encBits :=
  h

/-! ### Ideal-uniform CSIDH key exchange -/

/-- Ideal-uniform honest execution of CSIDH key exchange in the space `d` ([Smith2018], Section 10,
Algorithms 7–8, p. 16): Alice and Bob draw independent uniform group elements `a, b ← F.Group d`,
exchange `eA = a ★ x₀` and `eB = b ★ x₀`, and output `a ★ eB` and `b ★ eA`. -/
@[expose] noncomputable def csidhExecution (d : F.Desc) :
    PMF (KeyExchange.Outcome F.CSIDHTranscript F.CSIDHKey) := do
  let a ← PMF.uniformOfFintype (F.Group d)
  let b ← PMF.uniformOfFintype (F.Group d)
  let eA := F.act d a (F.base d)
  let eB := F.act d b (F.base d)
  return { transcript := ⟨d, eA, eB⟩, aliceKey := F.act d a eB, bobKey := F.act d b eA }

/-- The ideal-uniform CSIDH key-exchange protocol: draw parameters `d ← setup n`, then run
`csidhExecution d`. -/
@[expose] noncomputable def csidhKeyExchange (setup : ℕ → PMF F.Desc) :
    KeyExchange F.CSIDHTranscript F.CSIDHKey where
  execute n := (setup n).bind F.csidhExecution

/-- Every honest ideal-uniform CSIDH execution has both keys equal to `(a + b) ★ x₀`. -/
theorem mem_support_csidhExecution {d : F.Desc}
    {outcome : KeyExchange.Outcome F.CSIDHTranscript F.CSIDHKey}
    (h : outcome ∈ (F.csidhExecution d).support) :
    ∃ a b : F.Group d, outcome = {
      transcript := ⟨d, F.act d a (F.base d), F.act d b (F.base d)⟩
      aliceKey := F.act d (a + b) (F.base d)
      bobKey := F.act d (a + b) (F.base d) } := by
  supp_cases h [csidhExecution] with ⟨a, b, rfl⟩
  dsimp only [act]
  exact ⟨a, b, by rw [← (F.space d).add_act, ← (F.space d).add_act, add_comm b a]⟩

/-- **Correctness of ideal-uniform CSIDH**: Alice and Bob always output the same shared key
`(a + b) ★ x₀`. -/
theorem csidhKeyExchange_correct (setup : ℕ → PMF F.Desc) :
    (F.csidhKeyExchange setup).Correct := by
  intro n outcome h
  supp_cases h [csidhKeyExchange] with ⟨d, -, h⟩
  obtain ⟨_, _, rfl⟩ := F.mem_support_csidhExecution h
  rfl

/-- The ideal key for CSIDH: `c ★ x₀` for a uniform `c ← F.Group t.params`, which equals the
uniform distribution on `F.Elem t.params` by regularity. -/
@[expose] noncomputable def csidhIdealKey (t : F.CSIDHTranscript) : PMF (F.CSIDHKey t) :=
  (PMF.uniformOfFintype (F.Group t.params)).map fun c => F.act t.params c (F.base t.params)

/-- By uniform transport (`HardHomogeneousSpace.map_act_uniformOfFintype`), `csidhIdealKey t` is
exactly `PMF.uniformOfFintype (F.Elem t.params)`. -/
theorem csidhIdealKey_eq_uniformOfFintype (t : F.CSIDHTranscript) :
    F.csidhIdealKey t = PMF.uniformOfFintype (F.Elem t.params) :=
  (F.space t.params).map_act_uniformOfFintype (F.base t.params)

/-- Reduction from a CSIDH eavesdropper to a GA-DDH distinguisher: forward `(d, u, v, w)` as the
transcript `⟨d, u, v⟩` paired with candidate key `w`. -/
def csidhEavToGADDH (adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey) :
    F.GADDHDistinguisher :=
  fun n d u v w => adversary n ⟨⟨d, u, v⟩, w⟩

/-- At a fixed space `d`, the real CSIDH eavesdropping experiment equals `gaDDHRealExperiment`. -/
theorem withSetup_realView_csidhExecution (adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey)
    (n : ℕ) (d : F.Desc) :
    Game.withSetup (realView (F.csidhExecution d)) (adversary n) =
      ProbComp.eval ((F.space d).gaDDHRealExperiment (F.csidhEavToGADDH adversary n d)) := by
  simp only [pmf_norm, Game.withSetup, realView, csidhExecution,
    HardHomogeneousSpace.eval_gaDDHRealExperiment, csidhEavToGADDH,
    HardHomogeneousSpace.add_act]

/-- At a fixed space `d`, the ideal CSIDH eavesdropping experiment equals
`gaDDHRandomExperiment`. -/
theorem withSetup_idealView_csidhExecution (adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey)
    (n : ℕ) (d : F.Desc) :
    Game.withSetup (idealView F.csidhIdealKey (F.csidhExecution d)) (adversary n) =
      ProbComp.eval ((F.space d).gaDDHRandomExperiment (F.csidhEavToGADDH adversary n d)) := by
  simp only [pmf_norm, Game.withSetup, idealView, csidhExecution, csidhIdealKey,
    HardHomogeneousSpace.eval_gaDDHRandomExperiment, csidhEavToGADDH]

/-- The real CSIDH eavesdropping game equals the real GA-DDH game for `csidhEavToGADDH`. -/
theorem realGame_csidhKeyExchange (setup : ℕ → PMF F.Desc)
    (adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey) (n : ℕ) :
    (F.csidhKeyExchange setup).realGame adversary n =
      F.gaDDHRealGame setup (F.csidhEavToGADDH adversary) n := by
  rw [gaDDHRealGame, Game.withSetup]
  simp only [KeyExchange.realGame, csidhKeyExchange, KeyExchange.withSetup_realView_bind,
    withSetup_realView_csidhExecution]

/-- The ideal CSIDH eavesdropping game equals the random GA-DDH game for `csidhEavToGADDH`. -/
theorem idealGame_csidhKeyExchange (setup : ℕ → PMF F.Desc)
    (adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey) (n : ℕ) :
    (F.csidhKeyExchange setup).idealGame (fun _ => F.csidhIdealKey) adversary n =
      F.gaDDHRandomGame setup (F.csidhEavToGADDH adversary) n := by
  rw [gaDDHRandomGame, Game.withSetup]
  simp only [KeyExchange.idealGame, csidhKeyExchange, KeyExchange.withSetup_idealView_bind,
    withSetup_idealView_csidhExecution]

open scoped KeyExchange in
/-- The CSIDH-to-GA-DDH distinguisher `csidhEavToGADDH` is uniform strict PPT whenever the
eavesdropper is. -/
theorem isPPT_csidhEavToGADDH {adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey}
    (hA : adversary.IsPPT F.encCSIDHTranscript F.encCSIDHKey) :
    (F.csidhEavToGADDH adversary).IsPPT :=
  IsPPTOn.preprocess hA (prepare := fun x : F.GADDHInput =>
    (x.secParam, (⟨⟨x.params, x.leftElem, x.rightElem⟩, x.candidate⟩ :
      View F.CSIDHTranscript F.CSIDHKey)))
    (by fun_prop)

/-- Ideal-sampling step toward `GADDH.csidhKeyExchangeProb_eavSecure`: if `F.GADDH setup` holds,
then the ideal-uniform protocol `F.csidhKeyExchange setup` satisfies
`KeyExchange.EavSecureForTarget`. Consumed by `GADDH.csidhKeyExchangeProb_eavSecure`, which
replaces exact uniform group sampling with the fair-coin strict-PPT sampler `F.sampleGroup`. -/
private theorem GADDH.csidhKeyExchange_eavSecure_ideal {F : GroupActionFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.GADDH setup) :
    (F.csidhKeyExchange setup).EavSecureForTarget F.encCSIDHTranscript F.encCSIDHKey
      fun _ => F.csidhIdealKey := by
  intro adversary hA
  simpa only [realGame_csidhKeyExchange, idealGame_csidhKeyExchange] using
    hDDH _ (F.isPPT_csidhEavToGADDH hA)

/-! ### Fair-coin strict-PPT CSIDH execution -/

/-- Fair-coin honest execution of CSIDH key exchange at security parameter `n` and public
parameters `d`: Alice and Bob each sample a secret using `F.sampleGroup n d`, exchange
`eA = a ★ x₀` and `eB = b ★ x₀`, and compute `a ★ eB` and `b ★ eA`. -/
@[expose] noncomputable def csidhExecutionProb (n : ℕ) (d : F.Desc) :
    ProbComp (KeyExchange.Outcome F.CSIDHTranscript F.CSIDHKey) := do
  let a ← F.sampleGroup n d
  let b ← F.sampleGroup n d
  let eA := F.act d a (F.base d)
  let eB := F.act d b (F.base d)
  return { transcript := ⟨d, eA, eB⟩, aliceKey := F.act d a eB, bobKey := F.act d b eA }

/-- Fair-coin CSIDH key-exchange protocol: draw parameters `d ← setup n`, then run
`csidhExecutionProb n d`. -/
@[expose] noncomputable def csidhKeyExchangeProb (setup : ℕ → PMF F.Desc) :
    KeyExchange F.CSIDHTranscript F.CSIDHKey where
  execute n := (setup n).bind fun d => ProbComp.eval (F.csidhExecutionProb n d)

open scoped KeyExchange GroupActionFamily in
/-- **PPT efficiency of fair-coin CSIDH**: `csidhExecutionProb` is uniform strict PPT whenever `n`
and `d` are computable in polynomial time. -/
theorem isPPTOn_csidhExecutionProb {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn (KeyExchange.encOutcome F.encCSIDHTranscript F.encCSIDHKey)
      (fun a => F.csidhExecutionProb (n a) (d a)) := by
  suffices hword : IsPPTOn encIn encBits (fun a => do
      let aWord ← F.encGroup (d a) <$> F.sampleGroup (n a) (d a)
      let bWord ← F.encGroup (d a) <$> F.sampleGroup (n a) (d a)
      let eAWord := F.evalActWord (d a, aWord, F.baseWord (d a))
      let eBWord := F.evalActWord (d a, bWord, F.baseWord (d a))
      let kAWord := F.evalActWord (d a, aWord, eBWord)
      let kBWord := F.evalActWord (d a, bWord, eAWord)
      let trWord := encProd F.encDesc (encProd encBits encBits) (d a, eAWord, eBWord)
      return encProd encBits (encProd encBits encBits) (trWord, kAWord, kBWord)) by
    refine hword.congr_enc id (fun _ => rfl) fun a => ?_
    simp only [csidhExecutionProb, KeyExchange.encOutcome_apply, encCSIDHKey_apply,
      F.baseWord_eq, F.evalActWord_encode, pmf_norm, encBits_apply]
    rfl
  realize_ppt

/-- **Correctness of fair-coin CSIDH**: Alice and Bob always output the same shared key. -/
theorem csidhKeyExchangeProb_correct (setup : ℕ → PMF F.Desc) :
    (F.csidhKeyExchangeProb setup).Correct := by
  intro n outcome h
  supp_cases h [csidhKeyExchangeProb, csidhExecutionProb] with ⟨d, -, a, -, b, -, rfl⟩
  exact (F.space d).act_comm a b (F.base d)

/-- Replacing fair-coin `csidhKeyExchangeProb` by exact-uniform `csidhKeyExchange` before any
Boolean continuation `k` changes `Game.advantage` by at most `2 * F.sampleErr n`. -/
theorem advantage_bind_csidhKeyExchangeProb_le (setup : ℕ → PMF F.Desc) (n : ℕ)
    (k : KeyExchange.Outcome F.CSIDHTranscript F.CSIDHKey → Game) :
    Game.advantage
      (((F.csidhKeyExchangeProb setup).execute n).bind k)
      (((F.csidhKeyExchange setup).execute n).bind k) ≤
      2 * F.sampleErr n := by
  simp only [csidhKeyExchangeProb, csidhKeyExchange, PMF.bind_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  simpa only [csidhExecutionProb, csidhExecution, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
    F.advantage_bind_sampleGroup_pair_le n d fun a b => k
      { transcript := ⟨d, F.act d a (F.base d), F.act d b (F.base d)⟩
        aliceKey := F.act d a (F.act d b (F.base d))
        bobKey := F.act d b (F.act d a (F.base d)) }

/-- Replacing fair-coin `csidhKeyExchangeProb` by ideal `csidhKeyExchange` in `realGame` changes
`Game.advantage` by at most `2 * F.sampleErr n`. -/
private theorem advantage_csidhRealGame_prob_ideal_le (setup : ℕ → PMF F.Desc)
    (adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey) (n : ℕ) :
    Game.advantage ((F.csidhKeyExchangeProb setup).realGame adversary n)
      ((F.csidhKeyExchange setup).realGame adversary n) ≤ 2 * F.sampleErr n := by
  simpa only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
    F.advantage_bind_csidhKeyExchangeProb_le setup n
      (fun outcome => ProbComp.eval (adversary n ⟨outcome.transcript, outcome.aliceKey⟩))

/-- Replacing fair-coin `csidhKeyExchangeProb` by ideal `csidhKeyExchange` in `idealGame` changes
`Game.advantage` by at most `2 * F.sampleErr n`. -/
private theorem advantage_csidhIdealGame_prob_ideal_le (setup : ℕ → PMF F.Desc)
    (adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey) (n : ℕ) :
    Game.advantage
      ((F.csidhKeyExchangeProb setup).idealGame (fun _ => F.csidhIdealKey) adversary n)
      ((F.csidhKeyExchange setup).idealGame (fun _ => F.csidhIdealKey) adversary n) ≤
      2 * F.sampleErr n := by
  simpa only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
    F.advantage_bind_csidhKeyExchangeProb_le setup n
      (fun outcome => (F.csidhIdealKey outcome.transcript).bind
        fun key => ProbComp.eval (adversary n ⟨outcome.transcript, key⟩))

/-- **Quantitative passive eavesdropping bound for fair-coin CSIDH**: any eavesdropper's advantage
between the real shared key and the uniform ideal key `csidhIdealKey` is at most the GA-DDH
advantage of `csidhEavToGADDH adversary` plus `4 * F.sampleErr n`. -/
theorem advantage_eavGame_csidhKeyExchangeProb_le (setup : ℕ → PMF F.Desc)
    (adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey) (n : ℕ) :
    Game.advantage
      ((F.csidhKeyExchangeProb setup).realGame adversary n)
      ((F.csidhKeyExchangeProb setup).idealGame (fun _ => F.csidhIdealKey) adversary n) ≤
      Game.advantage
        (F.gaDDHRealGame setup (F.csidhEavToGADDH adversary) n)
        (F.gaDDHRandomGame setup (F.csidhEavToGADDH adversary) n) +
      4 * F.sampleErr n := by
  rw [← F.realGame_csidhKeyExchange, ← F.idealGame_csidhKeyExchange]
  game_trans using [F.advantage_csidhRealGame_prob_ideal_le setup adversary n, le_rfl,
    F.advantage_csidhIdealGame_prob_ideal_le setup adversary n]

/-- Conversely, the ideal-uniform CSIDH eavesdropping advantage is at most the fair-coin CSIDH
advantage plus `4 * F.sampleErr n`. -/
theorem advantage_eavGame_csidhKeyExchange_le_prob (setup : ℕ → PMF F.Desc)
    (adversary : Eavesdropper F.CSIDHTranscript F.CSIDHKey) (n : ℕ) :
    Game.advantage ((F.csidhKeyExchange setup).realGame adversary n)
      ((F.csidhKeyExchange setup).idealGame (fun _ => F.csidhIdealKey) adversary n) ≤
      Game.advantage ((F.csidhKeyExchangeProb setup).realGame adversary n)
        ((F.csidhKeyExchangeProb setup).idealGame (fun _ => F.csidhIdealKey) adversary n) +
        4 * F.sampleErr n := by
  have hreal := Game.advantage_comm _ _ ▸ F.advantage_csidhRealGame_prob_ideal_le setup adversary n
  game_trans using [hreal, le_rfl, F.advantage_csidhIdealGame_prob_ideal_le setup adversary n]

/-- **Passive eavesdropper security of fair-coin CSIDH under GA-DDH**: if `F.GADDH setup` holds,
then `F.csidhKeyExchangeProb setup` satisfies `KeyExchange.EavSecureForTarget` against uniform
strict-PPT eavesdroppers with ideal key `csidhIdealKey`. -/
theorem GADDH.csidhKeyExchangeProb_eavSecure {F : GroupActionFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.GADDH setup) :
    (F.csidhKeyExchangeProb setup).EavSecureForTarget F.encCSIDHTranscript F.encCSIDHKey
      fun _ => F.csidhIdealKey := by
  intro adversary hA
  have hideal := hDDH.csidhKeyExchange_eavSecure_ideal adversary hA
  simp only [F.realGame_csidhKeyExchange, F.idealGame_csidhKeyExchange] at hideal
  have herr := F.negligible_sampleErr
  negligible using F.advantage_eavGame_csidhKeyExchangeProb_le setup adversary

/-! ### Active man-in-the-middle attack witness -/

/-- Outcome of an active man-in-the-middle attack on unauthenticated CSIDH key exchange
([Smith2018], Section 1, p. 3): Alice's view, Bob's view, and the two keys computed by the active
attacker for its sessions with Alice and Bob. -/
structure CSIDHMitmOutcome where
  /-- Alice's view `(⟨d, eA, eB'⟩, a ★ eB')` with the attacker's substituted share `eB'`. -/
  aliceView : View F.CSIDHTranscript F.CSIDHKey
  /-- Bob's view `(⟨d, eA', eB⟩, b ★ eA')` with the attacker's substituted share `eA'`. -/
  bobView : View F.CSIDHTranscript F.CSIDHKey
  /-- The key the attacker computes for its session with Alice (`b' ★ eA`). -/
  adversaryAliceKey : F.CSIDHKey aliceView.transcript
  /-- The key the attacker computes for its session with Bob (`a' ★ eB`). -/
  adversaryBobKey : F.CSIDHKey bobView.transcript

/-- Active man-in-the-middle execution on CSIDH in space `d`: the attacker samples independent
uniform secrets `a', b' ← F.Group d`, substitutes `eB' = b' ★ x₀` toward Alice and `eA' = a' ★ x₀`
toward Bob, and computes `b' ★ eA` and `a' ★ eB`. -/
noncomputable def csidhMitmExecution (d : F.Desc) : PMF F.CSIDHMitmOutcome := do
  let a ← PMF.uniformOfFintype (F.Group d)
  let b ← PMF.uniformOfFintype (F.Group d)
  let a' ← PMF.uniformOfFintype (F.Group d)
  let b' ← PMF.uniformOfFintype (F.Group d)
  let eA := F.act d a (F.base d)
  let eB := F.act d b (F.base d)
  let eA' := F.act d a' (F.base d)
  let eB' := F.act d b' (F.base d)
  return {
    aliceView := ⟨⟨d, eA, eB'⟩, F.act d a eB'⟩
    bobView := ⟨⟨d, eA', eB⟩, F.act d b eA'⟩
    adversaryAliceKey := F.act d b' eA
    adversaryBobKey := F.act d a' eB }

/-- In the active MITM attack, the attacker shares Alice's key with Alice and Bob's key with Bob on
every execution in support. -/
theorem csidhMitmExecution_keys (d : F.Desc) :
    ∀ outcome ∈ (F.csidhMitmExecution d).support,
      outcome.adversaryAliceKey = outcome.aliceView.key ∧
        outcome.adversaryBobKey = outcome.bobView.key := by
  intro outcome h
  supp_cases h [csidhMitmExecution]
  exact ⟨(F.space d).act_comm _ _ _, (F.space d).act_comm _ _ _⟩

/-- Alice's view under the active MITM attack has the exact law of an honest execution. -/
theorem map_aliceView_csidhMitmExecution (d : F.Desc) :
    (F.csidhMitmExecution d).map CSIDHMitmOutcome.aliceView = realView (F.csidhExecution d) := by
  simp only [pmf_norm, csidhMitmExecution, realView, csidhExecution, PMF.bind_const]

/-- Bob's view under the active MITM attack has the exact law of an honest execution. -/
theorem map_bobView_csidhMitmExecution (d : F.Desc) :
    (F.csidhMitmExecution d).map CSIDHMitmOutcome.bobView = realView (F.csidhExecution d) := by
  simp only [pmf_norm, csidhMitmExecution, realView, csidhExecution, PMF.bind_const]
  pmf_hoist (occ := 2) (PMF.uniformOfFintype (F.Group d))
  pmf_swap with a b
  dsimp only [act]
  rw [(F.space d).act_comm b a]

/-! ### Negative attack witnesses (leaking-secret CSIDH & dummy non-vacuity) -/

/-- Transcript of a broken CSIDH variant that leaks Alice's secret `a` alongside `(eA, eB)`. -/
structure LeakingCSIDHTranscript where
  /-- Public parameters. -/
  params : F.Desc
  /-- Alice's public share `a ★ x₀`. -/
  aliceShare : F.Elem params
  /-- Bob's public share `b ★ x₀`. -/
  bobShare : F.Elem params
  /-- Alice's leaked secret element `a`. -/
  leakedAliceSecret : F.Group params

/-- Encoding of a leaking CSIDH transcript (`encLeakingCSIDHTranscript_apply`). -/
enc_structure encLeakingCSIDHTranscript (F : GroupActionFamily) :
    LeakingCSIDHTranscript F where
  params : F.encDesc,
  aliceShare : (F.encElem params) using ((F.encElem params).injective),
  bobShare : (F.encElem params) using ((F.encElem params).injective),
  leakedAliceSecret : (F.encGroup params) using ((F.encGroup params).injective)

/-- Key type for the broken leaking-secret CSIDH variant. -/
abbrev LeakingCSIDHKey (t : F.LeakingCSIDHTranscript) : Type :=
  F.Elem t.params

/-- Key encoding for the broken leaking-secret CSIDH variant. -/
def encLeakingCSIDHKey (t : F.LeakingCSIDHTranscript) : F.LeakingCSIDHKey t ↪ List Bool :=
  F.encElem t.params

/-- Broken CSIDH execution that leaks Alice's secret `a` in the transcript. -/
noncomputable def leakingCSIDHExecution (d : F.Desc) :
    PMF (KeyExchange.Outcome F.LeakingCSIDHTranscript F.LeakingCSIDHKey) := do
  let a ← PMF.uniformOfFintype (F.Group d)
  let b ← PMF.uniformOfFintype (F.Group d)
  let eA := F.act d a (F.base d)
  let eB := F.act d b (F.base d)
  return { transcript := ⟨d, eA, eB, a⟩, aliceKey := F.act d a eB, bobKey := F.act d b eA }

/-- Broken leaking-secret CSIDH key-exchange protocol. -/
noncomputable def leakingCSIDHKeyExchange (setup : ℕ → PMF F.Desc) :
    KeyExchange F.LeakingCSIDHTranscript F.LeakingCSIDHKey where
  execute n := (setup n).bind F.leakingCSIDHExecution

/-- The broken leaking-secret CSIDH variant is still completely correct. -/
theorem leakingCSIDHKeyExchange_correct (setup : ℕ → PMF F.Desc) :
    (F.leakingCSIDHKeyExchange setup).Correct := by
  intro n outcome h
  supp_cases h [leakingCSIDHKeyExchange, leakingCSIDHExecution] with ⟨d, -, a, b, rfl⟩
  exact (F.space d).act_comm a b (F.base d)

/-- Ideal uniform key for the broken leaking-secret CSIDH variant. -/
noncomputable def leakingCSIDHIdealKey (t : F.LeakingCSIDHTranscript) :
    PMF (F.LeakingCSIDHKey t) :=
  (PMF.uniformOfFintype (F.Group t.params)).map fun c => F.act t.params c (F.base t.params)

/-- Explicit PPT eavesdropper against `leakingCSIDHKeyExchange`: recomputes `a ★ eB` from the
leaked secret `a` and checks equality with the candidate key. -/
def leakingCSIDHEavesdropper : Eavesdropper F.LeakingCSIDHTranscript F.LeakingCSIDHKey :=
  fun _ view => pure (decide (view.key =
    F.act view.transcript.params view.transcript.leakedAliceSecret view.transcript.bobShare))

open scoped KeyExchange GroupActionFamily in
/-- `leakingCSIDHEavesdropper` is uniform strict PPT. -/
theorem isPPT_leakingCSIDHEavesdropper :
    F.leakingCSIDHEavesdropper.IsPPT F.encLeakingCSIDHTranscript F.encLeakingCSIDHKey := by
  have hkey : ComputableInPolyTime
      (fun x : ℕ × View F.LeakingCSIDHTranscript F.LeakingCSIDHKey =>
        F.encElem x.2.transcript.params x.2.key)
      (KeyExchange.encEavInput F.encLeakingCSIDHTranscript F.encLeakingCSIDHKey) encBits :=
    KeyExchange.encView_key_polyTime F.encLeakingCSIDHTranscript F.encLeakingCSIDHKey
      (ComputableInPolyTime.snd _ _)
  suffices h : ComputableInPolyTime
      (fun x : ℕ × View F.LeakingCSIDHTranscript F.LeakingCSIDHKey =>
        decide (F.encElem x.2.transcript.params x.2.key =
          F.encElem x.2.transcript.params
            (F.act x.2.transcript.params x.2.transcript.leakedAliceSecret
              x.2.transcript.bobShare)))
      (KeyExchange.encEavInput F.encLeakingCSIDHTranscript F.encLeakingCSIDHKey) encBool by
    refine h.isPPTOn.congr fun x => ?_
    simp [leakingCSIDHEavesdropper, (F.encElem x.2.transcript.params).injective.eq_iff]
  realize_ppt

/-- On the real key, `leakingCSIDHEavesdropper` accepts with probability `1`. -/
theorem realGame_leakingCSIDHEavesdropper (setup : ℕ → PMF F.Desc) (n : ℕ) :
    (F.leakingCSIDHKeyExchange setup).realGame F.leakingCSIDHEavesdropper n = PMF.pure true := by
  simp only [KeyExchange.realGame, Game.withSetup, realView, leakingCSIDHKeyExchange,
    leakingCSIDHExecution, leakingCSIDHEavesdropper, pmf_norm, decide_true, PMF.bind_const]

/-- On a fixed space `d`, `leakingCSIDHEavesdropper` accepts an ideal key with exact probability
`1 / |G|`. -/
theorem succProbability_idealView_leakingCSIDH (d : F.Desc) (n : ℕ) :
    Game.succProbability (Game.withSetup (idealView F.leakingCSIDHIdealKey
      (F.leakingCSIDHExecution d)) (F.leakingCSIDHEavesdropper n)) =
      (Fintype.card (F.Group d) : ℝ≥0)⁻¹ := by
  have hinner (a b : F.Group d) :
      ((PMF.uniformOfFintype (F.Group d)).bind fun c =>
        PMF.pure (decide (F.act d c (F.base d) = F.act d a (F.act d b (F.base d))))) true =
      (Fintype.card (F.Group d) : ℝ≥0∞)⁻¹ := by
    simp only [← (F.space d).add_act, (F.space d).act_left_inj, PMF.bind_apply, PMF.pure_apply,
      eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero, tsum_ite_eq,
      PMF.uniformOfFintype_apply]
  simp only [Game.withSetup, idealView, leakingCSIDHExecution, leakingCSIDHIdealKey,
    leakingCSIDHEavesdropper, Game.succProbability, pmf_norm, PMF.bind_apply, hinner,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **Negative attack witness**: `leakingCSIDHKeyExchange` is not `EavSecureForTarget` whenever
every supported group has order at least `2` (the PPT eavesdropper achieves advantage `≥ 1 / 2`).
-/
theorem not_eavSecure_leakingCSIDHKeyExchange {setup : ℕ → PMF F.Desc}
    (hd : ∀ n, ∀ d ∈ (setup n).support, 2 ≤ Fintype.card (F.Group d)) :
    ¬ (F.leakingCSIDHKeyExchange setup).EavSecureForTarget F.encLeakingCSIDHTranscript
        F.encLeakingCSIDHKey fun _ => F.leakingCSIDHIdealKey := by
  intro h
  have hneg := h F.leakingCSIDHEavesdropper F.isPPT_leakingCSIDHEavesdropper
  have hhalf (n : ℕ) : (1 / 2 : ℝ≥0) ≤ Game.advantage
      ((F.leakingCSIDHKeyExchange setup).realGame F.leakingCSIDHEavesdropper n)
      ((F.leakingCSIDHKeyExchange setup).idealGame (fun _ => F.leakingCSIDHIdealKey)
        F.leakingCSIDHEavesdropper n) := by
    have hideal : Game.succProbability ((F.leakingCSIDHKeyExchange setup).idealGame
        (fun _ => F.leakingCSIDHIdealKey) F.leakingCSIDHEavesdropper n) ≤ 1 / 2 := by
      rw [KeyExchange.idealGame, leakingCSIDHKeyExchange, KeyExchange.withSetup_idealView_bind,
        Game.succProbability_le_iff_apply_true_le]
      refine PMF.bind_apply_le_on_support _ fun d hdmem => ?_
      rw [← Game.succProbability_le_iff_apply_true_le, F.succProbability_idealView_leakingCSIDH d n]
      simpa only [one_div] using inv_anti₀ (by norm_num) (by exact_mod_cast hd n d hdmem)
    rw [show (1 / 2 : ℝ≥0) = 1 - 1 / 2 from (tsub_eq_of_eq_add (by norm_num)).symm]
    exact Game.tsub_le_advantage_of_le
      (by simp [F.realGame_leakingCSIDHEavesdropper, Game.succProbability]) hideal
  exact not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) (negligible_of_le hneg hhalf)

/-- Dummy eavesdropper against CSIDH that always outputs `false` (non-vacuity witness with
advantage `0 < 1`). -/
def constFalseCSIDHEavesdropper : Eavesdropper F.CSIDHTranscript F.CSIDHKey :=
  fun _ _ => pure false

/-- `constFalseCSIDHEavesdropper` is uniform strict PPT. -/
theorem isPPT_constFalseCSIDHEavesdropper :
    F.constFalseCSIDHEavesdropper.IsPPT F.encCSIDHTranscript F.encCSIDHKey :=
  (ComputableInPolyTime.const false).isPPTOn

/-- **Non-vacuity (`< 1`) on fair-coin CSIDH**: the constant-false eavesdropper has advantage `0`
(strictly less than `1`) against `csidhKeyExchangeProb`. -/
theorem advantage_csidhProbEav_constFalse (setup : ℕ → PMF F.Desc) (n : ℕ) :
    Game.advantage
      ((F.csidhKeyExchangeProb setup).realGame F.constFalseCSIDHEavesdropper n)
      ((F.csidhKeyExchangeProb setup).idealGame (fun _ => F.csidhIdealKey)
        F.constFalseCSIDHEavesdropper n) = 0 := by
  simp only [KeyExchange.realGame, KeyExchange.idealGame, Game.withSetup, realView, idealView,
    constFalseCSIDHEavesdropper, pmf_norm, PMF.bind_const, Game.advantage_self]

end GroupActionFamily

/-! ### Explicit passive eavesdropping attack on trivial `zmodTranslationFamily` CSIDH -/

/-- Explicit PPT eavesdropper against CSIDH over `zmodTranslationFamily`: checks whether the
candidate key equals `aliceShare ★ bobShare`. -/
noncomputable def zmodCSIDHEavesdropper :
    KeyExchange.Eavesdropper zmodTranslationFamily.CSIDHTranscript
      zmodTranslationFamily.CSIDHKey :=
  fun _ view => pure (decide (view.key =
    zmodTranslationFamily.act view.transcript.params
      view.transcript.aliceShare view.transcript.bobShare))

open scoped KeyExchange GroupActionFamily in
/-- `zmodCSIDHEavesdropper` is uniform strict PPT. -/
theorem isPPT_zmodCSIDHEavesdropper :
    zmodCSIDHEavesdropper.IsPPT zmodTranslationFamily.encCSIDHTranscript
      zmodTranslationFamily.encCSIDHKey := by
  have hkey : ComputableInPolyTime
      (fun x : ℕ × KeyExchange.View zmodTranslationFamily.CSIDHTranscript
        zmodTranslationFamily.CSIDHKey =>
        zmodTranslationFamily.encElem x.2.transcript.params x.2.key)
      (KeyExchange.encEavInput zmodTranslationFamily.encCSIDHTranscript
        zmodTranslationFamily.encCSIDHKey) encBits :=
    KeyExchange.encView_key_polyTime zmodTranslationFamily.encCSIDHTranscript
      zmodTranslationFamily.encCSIDHKey (ComputableInPolyTime.snd _ _)
  have halice : ComputableInPolyTime
      (fun x : ℕ × KeyExchange.View zmodTranslationFamily.CSIDHTranscript
        zmodTranslationFamily.CSIDHKey =>
        zmodTranslationFamily.encGroup x.2.transcript.params x.2.transcript.aliceShare)
      (KeyExchange.encEavInput zmodTranslationFamily.encCSIDHTranscript
        zmodTranslationFamily.encCSIDHKey) encBits :=
    GroupActionFamily.encCSIDHTranscript_aliceShare_polyTime zmodTranslationFamily
      (KeyExchange.encView_transcript_polyTime _ _ (ComputableInPolyTime.snd _ _))
  suffices h : ComputableInPolyTime
      (fun x : ℕ × KeyExchange.View zmodTranslationFamily.CSIDHTranscript
        zmodTranslationFamily.CSIDHKey =>
        decide (zmodTranslationFamily.encElem x.2.transcript.params x.2.key =
          zmodTranslationFamily.encElem x.2.transcript.params
            (zmodTranslationFamily.act x.2.transcript.params
              x.2.transcript.aliceShare x.2.transcript.bobShare)))
      (KeyExchange.encEavInput zmodTranslationFamily.encCSIDHTranscript
        zmodTranslationFamily.encCSIDHKey) encBool by
    refine h.isPPTOn.congr fun x => ?_
    simp [zmodCSIDHEavesdropper,
      (zmodTranslationFamily.encElem x.2.transcript.params).injective.eq_iff]
  realize_ppt

/-- On `zmodTranslationFamily`, `zmodCSIDHEavesdropper` achieves exact advantage `1 - 1 / q` on a
fixed modulus `q`. -/
theorem advantage_zmodCSIDHEavesdropper_const (q : zmodTranslationFamily.Desc) (n : ℕ) :
    Game.advantage
      ((zmodTranslationFamily.csidhKeyExchange (fun _ => PMF.pure q)).realGame
        zmodCSIDHEavesdropper n)
      ((zmodTranslationFamily.csidhKeyExchange (fun _ => PMF.pure q)).idealGame
        (fun _ => zmodTranslationFamily.csidhIdealKey) zmodCSIDHEavesdropper n) =
      1 - (PNat.val q : ℝ≥0)⁻¹ := by
  rw [zmodTranslationFamily.realGame_csidhKeyExchange,
    zmodTranslationFamily.idealGame_csidhKeyExchange]
  exact advantage_gaDDH_zmodGADDHAttacker_const q n

/-- **Negative attack witness on trivial group-action CSIDH**: CSIDH over `zmodTranslationFamily`
is not `EavSecureForTarget` whenever every supported modulus satisfies `2 ≤ q`. -/
theorem not_eavSecure_zmodCSIDHKeyExchange {setup : ℕ → PMF zmodTranslationFamily.Desc}
    (hq : ∀ n, ∀ q ∈ (setup n).support, 2 ≤ PNat.val q) :
    ¬ (zmodTranslationFamily.csidhKeyExchange setup).EavSecureForTarget
        zmodTranslationFamily.encCSIDHTranscript zmodTranslationFamily.encCSIDHKey
        fun _ => zmodTranslationFamily.csidhIdealKey := by
  intro h
  have hneg := h zmodCSIDHEavesdropper isPPT_zmodCSIDHEavesdropper
  simp only [zmodTranslationFamily.realGame_csidhKeyExchange,
    zmodTranslationFamily.idealGame_csidhKeyExchange] at hneg
  exact not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_le hneg fun n => half_le_advantage_gaDDH_zmodGADDHAttacker (hq n))

/-- **Negative attack witness on fair-coin trivial group-action CSIDH**: the fair-coin protocol
`csidhKeyExchangeProb` over `zmodTranslationFamily` is not `EavSecureForTarget` whenever every
supported modulus satisfies `2 ≤ q`. -/
theorem not_eavSecure_zmodCSIDHKeyExchangeProb {setup : ℕ → PMF zmodTranslationFamily.Desc}
    (hq : ∀ n, ∀ q ∈ (setup n).support, 2 ≤ PNat.val q) :
    ¬ (zmodTranslationFamily.csidhKeyExchangeProb setup).EavSecureForTarget
        zmodTranslationFamily.encCSIDHTranscript zmodTranslationFamily.encCSIDHKey
        fun _ => zmodTranslationFamily.csidhIdealKey := by
  intro h
  have hprob := h zmodCSIDHEavesdropper isPPT_zmodCSIDHEavesdropper
  have herr := zmodTranslationFamily.negligible_sampleErr
  have hideal : Negligible fun n =>
      Game.advantage
        ((zmodTranslationFamily.csidhKeyExchange setup).realGame zmodCSIDHEavesdropper n)
        ((zmodTranslationFamily.csidhKeyExchange setup).idealGame
          (fun _ => zmodTranslationFamily.csidhIdealKey) zmodCSIDHEavesdropper n) := by
    negligible using
      zmodTranslationFamily.advantage_eavGame_csidhKeyExchange_le_prob setup zmodCSIDHEavesdropper
  simp only [zmodTranslationFamily.realGame_csidhKeyExchange,
    zmodTranslationFamily.idealGame_csidhKeyExchange] at hideal
  exact not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_le hideal fun n => half_le_advantage_gaDDH_zmodGADDHAttacker (hq n))

end Cslib.Crypto
