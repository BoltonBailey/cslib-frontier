/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.NybergRueppelSig
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.Lipschitz
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security bounds and attacks for Nyberg–Rueppel signatures

This module connects `Cslib.Crypto.Protocols.NybergRueppelSig` to
`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin`:

1. **Multi-query `r`-component message privacy (`nrPartRMultiGame_indistinguishableWithin`):**
   for prime `q`, `g ≠ 0`, and `f` injective on `Set.range (fun k : ZMod q => k • g)`, an oracle
   returning only `(sign g f sk m k).r` under
   fresh `δ₀`/`δ₁`-close nonces keeps any `Q`-query adaptive distinguisher (`Game.WithinQueries`)
   within advantage `(Q : ℝ≥0) * (δ₀ n + δ₁ n)` (`0` over arbitrary `Within` for exact uniform
   nonces, `nrPartRMultiGame_uniform_indistinguishableWithin`, and `Game.Indistinguishable` when
   `δ₀, δ₁` are negligible, `nrPartRMultiGame_indistinguishable`).
2. **Multi-query `s`-component nonce privacy under close-to-uniform messages
   (`nrPartSMultiGame_indistinguishableWithin`):** for prime `q` and `sk ≠ 0`, an oracle returning
   `(sign g f sk m k).s` under `δ₀`/`δ₁`-close message laws keeps `Q`-query nonce distinguishers
   within `(Q : ℝ≥0) * (δ₀ n + δ₁ n)`.
3. **Full-signature message recovery (`advantage_nrFullSigGame_recoverDistinguisher`):** in
   contrast to `r`-only privacy, observing the full pair `(r, s)` together with `pk = sk • g`
   allows `nrRecoverDistinguisher` to distinguish any `m₀ ≠ m₁` with `Game.advantage = 1` for
   every nonce distribution.
4. **Single-signature key-guessing (`1 / q`) vs. nonce-reuse key recovery (`1`):** when `sk` and
   `(m, k)` are uniform without `pk`, every adversary given one signature recovers `sk` with
   probability at most `(q : ℝ≥0)⁻¹` (`nrSingleSigKeyGame_succWithin`); conversely, two signatures
   with the same nonce on distinct messages `m₁ ≠ m₂` reveal `sk` with probability `1`
   (`nrNonceReuseKeyGame_extractSK_succ`).

## Main definitions

* `Cslib.Crypto.Protocols.NybergRueppelSig.NRComponentQuerySpec`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrPartROracle`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrPartRMultiGame`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrPartSOracle`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrPartSMultiGame`: single-component oracle query
  specification, reply laws, and multi-query privacy games.
* `Cslib.Crypto.Protocols.NybergRueppelSig.nrFullSigGame`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrRecoverDistinguisher`: full-signature recovery game
  and distinguisher.
* `Cslib.Crypto.Protocols.NybergRueppelSig.nrSingleSigKeyGame`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrNonceReuseKeyGame`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrNonceReuseKeyAttack`: single-signature key-guessing
  game and two-signature nonce-reuse key-recovery attack.

## Main results

* `Cslib.Crypto.Protocols.NybergRueppelSig.closeTo_nrPartR`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrPartRMultiGame_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrPartRMultiGame_uniform_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrPartRMultiGame_indistinguishable`: concrete and
  asymptotic `r`-component message privacy.
* `Cslib.Crypto.Protocols.NybergRueppelSig.nrPartSMultiGame_indistinguishableWithin`: concrete
  `Q`-query `s`-component nonce privacy under biased messages.
* `Cslib.Crypto.Protocols.NybergRueppelSig.advantage_nrFullSigGame_recoverDistinguisher`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrSingleSigKeyGame_apply_true`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrSingleSigKeyGame_succWithin`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.nrNonceReuseKeyGame_extractSK_succ`: exact recovery
  attacks and the `1 / q` key-guessing bound.
-/

public section

namespace Cslib.Crypto.Protocols.NybergRueppelSig

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section MultiQueryPrivacy

/-- Query signature `(x₀, x₁) ↦ ZMod q` for single-component Nyberg–Rueppel games. -/
abbrev NRComponentQuerySpec (q : ℕ) : OracleSpec (ZMod q × ZMod q) :=
  fun _ => ZMod q

section Closeness

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Single-query statistical closeness of `(sign g f sk m k).r` under `ν₀` and `ν₁`. -/
theorem closeTo_nrPartR [Fact q.Prime] {g : G} (hg : g ≠ 0) (f : G → ZMod q)
    (hf : Set.InjOn f (Set.range fun k : ZMod q => k • g)) (ν₀ ν₁ : PMF (ZMod q))
    (sk m₀ m₁ : ZMod q) {δ₀ δ₁ : ℝ≥0∞}
    (h₀ : CloseTo ν₀ (PMF.uniformOfFintype (ZMod q)) δ₀)
    (h₁ : CloseTo ν₁ (PMF.uniformOfFintype (ZMod q)) δ₁) :
    CloseTo (ν₀.map fun k => (sign g f sk m₀ k).r)
      (ν₁.map fun k => (sign g f sk m₁ k).r) (δ₀ + δ₁) := by
  have ha : CloseTo (ν₀.map fun k => (sign g f sk m₀ k).r)
      (PMF.uniformOfFintype (ZMod q)) δ₀ := by
    simpa only [map_sign_r_uniform hg f hf sk m₀] using h₀.map fun k => (sign g f sk m₀ k).r
  have hb : CloseTo (PMF.uniformOfFintype (ZMod q))
      (ν₁.map fun k => (sign g f sk m₁ k).r) δ₁ := by
    simpa only [map_sign_r_uniform hg f hf sk m₁] using
      (h₁.map fun k => (sign g f sk m₁ k).r).symm
  exact ha.trans hb

end Closeness

section Games

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Oracle reply law returning `(sign g f sk (if b then m₁ else m₀) k).r` with `k ← ν n`. -/
@[expose] noncomputable def nrPartROracle (ν : ℕ → PMF (ZMod q)) (g : G) (f : G → ZMod q)
    (sk : ZMod q) (b : Bool) (n : ℕ) : (ZMod q × ZMod q) → PMF (ZMod q) :=
  fun req => (ν n).map fun k => (sign g f sk (if b then req.snd else req.fst) k).r

/-- Adaptive multi-query `r`-component distinguishing game against `nrPartROracle`. -/
@[expose] noncomputable def nrPartRMultiGame (ν : ℕ → PMF (ZMod q)) (g : G) (f : G → ZMod q)
    (sk : ZMod q) (b : Bool)
    (adversary : ℕ → List Bool → ProbOracleComp (NRComponentQuerySpec q) Bool) (n : ℕ) : Game :=
  OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle (nrPartROracle ν g f sk b n)) (adversary n [])

/-- **Concrete `Q`-query `r`-component message privacy:** every `Q`-query adaptive distinguisher
(`Game.WithinQueries`) has advantage at most `(Q : ℝ≥0) * (δ₀ n + δ₁ n)`. -/
theorem nrPartRMultiGame_indistinguishableWithin [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (f : G → ZMod q) (hf : Set.InjOn f (Set.range fun k : ZMod q => k • g))
    (ν₀ ν₁ : ℕ → PMF (ZMod q)) (sk : ZMod q)
    (δ₀ δ₁ : ℕ → ℝ≥0)
    (h₀ : ∀ n, CloseTo (ν₀ n) (PMF.uniformOfFintype (ZMod q)) (δ₀ n : ℝ≥0∞))
    (h₁ : ∀ n, CloseTo (ν₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞)) :
    Game.IndistinguishableWithin (nrPartRMultiGame ν₀ g f sk false)
      (nrPartRMultiGame ν₁ g f sk true) Game.WithinQueries
      (fun n Q => (Q : ℝ≥0) * (δ₀ n + δ₁ n)) := by
  intro n Q adversary hQ
  refine Game.closeTo_iff_advantage_le.mp ?_
  simpa only [nrPartRMultiGame, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_add] using
    (ProbOracleComp.LipschitzAt.of_isQueryBounded hQ (nrPartROracle ν₀ g f sk false n))
      (nrPartROracle ν₁ g f sk true n) ((δ₀ n + δ₁ n : ℝ≥0) : ℝ≥0∞) fun req => by
        simpa only [nrPartROracle, Bool.false_eq_true, ↓reduceIte, ENNReal.coe_add] using
          closeTo_nrPartR hg f hf (ν₀ n) (ν₁ n) sk req.fst req.snd (h₀ n) (h₁ n)

/-- With exact uniform nonces, `nrPartROracle` outputs `PMF.uniformOfFintype (ZMod q)` on both
branches, giving zero distinguishing advantage over any predicate `Within`. -/
theorem nrPartRMultiGame_uniform_indistinguishableWithin [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (f : G → ZMod q) (hf : Set.InjOn f (Set.range fun k : ZMod q => k • g)) (sk : ZMod q)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (NRComponentQuerySpec q) Bool) → Prop) :
    Game.IndistinguishableWithin
      (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod q)) g f sk false)
      (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod q)) g f sk true)
      Within (fun _ _ => 0) := by
  intro n _ adv _
  have heq : nrPartROracle (fun _ => PMF.uniformOfFintype (ZMod q)) g f sk false n =
      nrPartROracle (fun _ => PMF.uniformOfFintype (ZMod q)) g f sk true n :=
    funext fun req => by simp [nrPartROracle, map_sign_r_uniform hg f hf sk]
  simp [nrPartRMultiGame, heq]

/-- **Asymptotic `r`-component privacy:** negligible nonce closeness gives `Game.Indistinguishable`
against all polynomially query-bounded `ProbOracleComp` distinguishers. -/
theorem nrPartRMultiGame_indistinguishable [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (f : G → ZMod q) (hf : Set.InjOn f (Set.range fun k : ZMod q => k • g))
    (ν₀ ν₁ : ℕ → PMF (ZMod q)) (sk : ZMod q)
    (δ₀ δ₁ : ℕ → ℝ≥0)
    (h₀ : ∀ n, CloseTo (ν₀ n) (PMF.uniformOfFintype (ZMod q)) (δ₀ n : ℝ≥0∞))
    (h₁ : ∀ n, CloseTo (ν₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞))
    (hneg₀ : Negligible δ₀) (hneg₁ : Negligible δ₁) :
    Game.Indistinguishable (nrPartRMultiGame ν₀ g f sk false)
      (nrPartRMultiGame ν₁ g f sk true)
      (fun adv => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, Game.WithinQueries n (Q n) adv) := by
  have hbase :=
    nrPartRMultiGame_indistinguishableWithin hg f hf ν₀ ν₁ sk δ₀ δ₁ h₀ h₁
  refine hbase.indistinguishable PolynomiallyBounded
    (fun _ ⟨Q, hQ, hw⟩ => ⟨Q, hQ, Filter.Eventually.of_forall hw⟩) fun Q hQ => by negligible

/-- Oracle reply law returning `(sign g f sk m (if b then k₁ else k₀)).s` with `m ← μ n`. -/
@[expose] noncomputable def nrPartSOracle (μ : ℕ → PMF (ZMod q)) (g : G) (f : G → ZMod q)
    (sk : ZMod q) (b : Bool) (n : ℕ) : (ZMod q × ZMod q) → PMF (ZMod q) :=
  fun req => (μ n).map fun m => (sign g f sk m (if b then req.snd else req.fst)).s

/-- Adaptive multi-query `s`-component nonce-privacy game against `nrPartSOracle`. -/
@[expose] noncomputable def nrPartSMultiGame (μ : ℕ → PMF (ZMod q)) (g : G) (f : G → ZMod q)
    (sk : ZMod q) (b : Bool)
    (adversary : ℕ → List Bool → ProbOracleComp (NRComponentQuerySpec q) Bool) (n : ℕ) : Game :=
  OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle (nrPartSOracle μ g f sk b n)) (adversary n [])

/-- **Concrete `Q`-query `s`-component nonce privacy under close-to-uniform messages:** for prime
`q` and `sk ≠ 0`, `s` hides the nonce `(k₀, k₁)` within `(Q : ℝ≥0) * (δ₀ n + δ₁ n)`. -/
theorem nrPartSMultiGame_indistinguishableWithin [Fact q.Prime] (g : G) (f : G → ZMod q)
    (μ₀ μ₁ : ℕ → PMF (ZMod q)) {sk : ZMod q} (hsk : sk ≠ 0) (δ₀ δ₁ : ℕ → ℝ≥0)
    (h₀ : ∀ n, CloseTo (μ₀ n) (PMF.uniformOfFintype (ZMod q)) (δ₀ n : ℝ≥0∞))
    (h₁ : ∀ n, CloseTo (μ₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞)) :
    Game.IndistinguishableWithin (nrPartSMultiGame μ₀ g f sk false)
      (nrPartSMultiGame μ₁ g f sk true) Game.WithinQueries
      (fun n Q => (Q : ℝ≥0) * (δ₀ n + δ₁ n)) := by
  intro n Q adversary hQ
  refine Game.closeTo_iff_advantage_le.mp ?_
  simpa only [nrPartSMultiGame, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_add] using
    (ProbOracleComp.LipschitzAt.of_isQueryBounded hQ (nrPartSOracle μ₀ g f sk false n))
      (nrPartSOracle μ₁ g f sk true n) ((δ₀ n + δ₁ n : ℝ≥0) : ℝ≥0∞) fun req => by
        simp only [nrPartSOracle, Bool.false_eq_true, ↓reduceIte, ENNReal.coe_add]
        have ha : CloseTo ((μ₀ n).map fun m => (sign g f sk m req.fst).s)
            (PMF.uniformOfFintype (ZMod q)) (δ₀ n : ℝ≥0∞) := by
          simpa only [map_sign_s_of_msg_uniform g f hsk req.fst] using
            (h₀ n).map fun m => (sign g f sk m req.fst).s
        have hb : CloseTo (PMF.uniformOfFintype (ZMod q))
            ((μ₁ n).map fun m => (sign g f sk m req.snd).s) (δ₁ n : ℝ≥0∞) := by
          simpa only [map_sign_s_of_msg_uniform g f hsk req.snd] using
            ((h₁ n).map fun m => (sign g f sk m req.snd).s).symm
        exact ha.trans hb

end Games

end MultiQueryPrivacy

section HonestAttacksAndBounds

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Single-signature experiment giving the adversary a full signature `sign g f sk m k` under
nonce law `ν n`. -/
@[expose] noncomputable def nrFullSigGame (g : G) (f : G → ZMod q) (ν : ℕ → PMF (ZMod q))
    (sk m : ZMod q) (adv : Signature q → PMF Bool) (n : ℕ) : Game :=
  (ν n).bind fun k => adv (sign g f sk m k)

/-- Message-recovery distinguisher running `recover g f pk` and checking equality with `m₀`. -/
@[expose] noncomputable def nrRecoverDistinguisher (g : G) (f : G → ZMod q) (pk : G)
    (m₀ : ZMod q) : Signature q → PMF Bool :=
  fun sig => PMF.pure (decide (recover g f pk sig = m₀))

/-- Evaluating `nrFullSigGame` with `nrRecoverDistinguisher` recovers `decide (m = m₀)` for every
nonce distribution `ν`. -/
private theorem nrFullSigGame_recoverDistinguisher_eq (g : G) (f : G → ZMod q)
    (ν : ℕ → PMF (ZMod q)) (sk m m₀ : ZMod q) (n : ℕ) :
    nrFullSigGame g f ν sk m (nrRecoverDistinguisher g f (sk • g) m₀) n =
      PMF.pure (decide (m = m₀)) := by
  simp [nrFullSigGame, nrRecoverDistinguisher, recover_sign, PMF.bind_const]

/-- **Message-recovery attack on full `(r, s)` signatures (`advantage = 1`):** unlike `r`-only
signatures, full signatures under public key `sk • g` distinguish any `m₀ ≠ m₁` with advantage `1`
regardless of the nonce distribution `ν`. -/
theorem advantage_nrFullSigGame_recoverDistinguisher (g : G) (f : G → ZMod q)
    (ν : ℕ → PMF (ZMod q)) (sk : ZMod q) {m₀ m₁ : ZMod q} (hne : m₀ ≠ m₁) (n : ℕ) :
    Game.advantage (nrFullSigGame g f ν sk m₀ (nrRecoverDistinguisher g f (sk • g) m₀) n)
      (nrFullSigGame g f ν sk m₁ (nrRecoverDistinguisher g f (sk • g) m₀) n) = 1 := by
  rw [nrFullSigGame_recoverDistinguisher_eq, nrFullSigGame_recoverDistinguisher_eq,
    decide_eq_true rfl, decide_eq_false hne.symm, Game.advantage_pure_of_ne Bool.false_ne_true.symm]

/-- Single-signature secret-key guessing game with uniform key `sk` and uniform `(m, k)` (without
publishing `pk`). -/
@[expose] noncomputable def nrSingleSigKeyGame [NeZero q] (g : G) (f : G → ZMod q)
    (adv : Signature q → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun sk =>
    (PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun mk =>
      (adv (sign g f sk mk.fst mk.snd)).map fun sk' => decide (sk' = sk)

/-- Exact key-guessing probability `1 / q` for every adversary given one uniform-`(m, k)`
signature without `pk`. -/
theorem nrSingleSigKeyGame_apply_true [NeZero q] (g : G) (f : G → ZMod q)
    (adv : Signature q → PMF (ZMod q)) :
    nrSingleSigKeyGame g f adv true = (q : ℝ≥0∞)⁻¹ := by
  have hgame : nrSingleSigKeyGame g f adv =
      (PMF.uniformOfFintype (Signature q)).bind fun sig =>
        (adv sig).bind fun sk' =>
          (PMF.uniformOfFintype (ZMod q)).bind fun sk => PMF.pure (decide (sk' = sk)) := by
    calc nrSingleSigKeyGame g f adv
        = (PMF.uniformOfFintype (ZMod q)).bind fun sk =>
            (PMF.uniformOfFintype (Signature q)).bind fun sig =>
              (adv sig).bind fun sk' => PMF.pure (decide (sk' = sk)) := by
            refine congrArg (PMF.uniformOfFintype (ZMod q)).bind (funext fun sk => ?_)
            rw [show (fun mk : ZMod q × ZMod q =>
                (adv (sign g f sk mk.fst mk.snd)).map fun sk' => decide (sk' = sk)) =
                (fun sig => (adv sig).bind fun sk' => PMF.pure (decide (sk' = sk))) ∘
                  Function.uncurry (sign g f sk) from rfl,
              ← PMF.bind_map, map_sign_eq_uniform]
      _ = (PMF.uniformOfFintype (Signature q)).bind fun sig =>
            (PMF.uniformOfFintype (ZMod q)).bind fun sk =>
              (adv sig).bind fun sk' => PMF.pure (decide (sk' = sk)) := PMF.bind_comm _ _ _
      _ = _ := by
            refine congrArg (PMF.uniformOfFintype (Signature q)).bind
              (funext fun sig => PMF.bind_comm _ _ _)
  rw [hgame]
  refine PMF.bind_apply_of_forall _ fun sig => PMF.bind_apply_of_forall _ fun sk' => ?_
  rw [PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]

/-- **Concrete `1 / q` key-guessing security for a single uniform-`(m, k)` signature:** every
computationally unbounded adversary `adv : ℕ → Signature q → PMF (ZMod q)` has `Game.SuccWithin`
bound `(q : ℝ≥0)⁻¹` over arbitrary `Within`. -/
theorem nrSingleSigKeyGame_succWithin [NeZero q] (g : G) (f : G → ZMod q) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → Signature q → PMF (ZMod q)) → Prop) :
    Game.SuccWithin (fun (adv : ℕ → Signature q → PMF (ZMod q)) n =>
      nrSingleSigKeyGame g f (adv n)) Within (fun _ _ => (q : ℝ≥0)⁻¹) := by
  intro n _ adv _
  rw [Game.succProbability, nrSingleSigKeyGame_apply_true]
  simp

/-- Two-signature nonce-reuse experiment feeding `(sign g f sk m₁ k, sign g f sk m₂ k)` under
arbitrary key distribution `κ` and nonce distribution `ν`, checking whether the adversary returns
`sk`. -/
@[expose] noncomputable def nrNonceReuseKeyGame (g : G) (f : G → ZMod q)
    (κ ν : ℕ → PMF (ZMod q)) (m₁ m₂ : ZMod q)
    (adv : (Signature q × Signature q) → PMF (ZMod q)) (n : ℕ) : Game :=
  (κ n).bind fun sk =>
    (ν n).bind fun k =>
      (adv (sign g f sk m₁ k, sign g f sk m₂ k)).map fun sk' => decide (sk' = sk)

/-- Explicit algebraic key-recovery attacker computing `extractSK sig₁ sig₂`. -/
@[expose] noncomputable def nrNonceReuseKeyAttack :
    (Signature q × Signature q) → PMF (ZMod q) :=
  fun pair => PMF.pure (extractSK pair.fst pair.snd)

/-- **Exact nonce-reuse key-recovery attack (`succProbability = 1`):** for prime `q` and `m₁ ≠ m₂`,
`nrNonceReuseKeyAttack` recovers `sk` with probability `1` for every `κ` and `ν`. -/
theorem nrNonceReuseKeyGame_extractSK_succ [Fact q.Prime] (g : G) (f : G → ZMod q)
    (κ ν : ℕ → PMF (ZMod q)) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂) (n : ℕ) :
    Game.succProbability
      (nrNonceReuseKeyGame g f κ ν m₁ m₂ nrNonceReuseKeyAttack n) = 1 :=
  Game.succProbability_eq_one_iff.mpr <| by
    simp [nrNonceReuseKeyGame, nrNonceReuseKeyAttack, extractSK_of_nonce_reuse, hm, PMF.bind_const]

end HonestAttacksAndBounds

end Cslib.Crypto.Protocols.NybergRueppelSig
