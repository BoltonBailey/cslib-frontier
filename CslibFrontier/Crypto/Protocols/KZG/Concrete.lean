/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Computational.KZG.Security
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.KZG
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete and Uniform Security for Single-Point KZG Commitments under `QSDHHard`

This module lifts the algebraic single-point extraction theorem of
`CslibFrontier.Crypto.Protocols.KZG` (`extractTrapdoor_of_equivocation`) into pointwise and
uniform strict-PPT `Cslib.Crypto.Game.Indistinguishable` reductions from single-point KZG
evaluation binding directly to the existing unilateral `q`-SDH assumption
`Cslib.Crypto.BonehBoyenSig.QSDHHard` (marked `novel` in
`manual/programs-crypto-and-probability/assumptions.md`) over any `PairingGroupFamily` `P`:

1. **Unilateral single-point KZG evaluation-binding game (`KzgBindAdversary`,
   `isEvalEquivocation`, `kzgEvalBindingGame`):** reuses `BonehBoyenSig.QSDHInput` and
   `PairingGroupFamily.EvalEquivocation` / `EvalEquivocationWord` so adversaries receive only the
   single-point KZG parameters `(g₀, τ • g₀, ..., τ ^ (d n) • g₀)` in `G₀` and `[τ]₁` in `G₁`
   (without bilateral higher `G₁` powers `g1Pow`) for ideal uniform `τ : ZMod (P.G₀.order desc)`
   (including `0`), output raw `PairingGroupFamily.EvalEquivocationWord` candidates without
   requiring a group-membership test on malformed inputs, and win when the output is the canonical
   encoding of a valid `PairingGroupFamily.EvalEquivocation` with two accepting openings of
   distinct values at the same `(commitment, point)`.
2. **Certified uniform-PPT reduction & asymptotic step (`kzgBindToQsdhAdversary`,
   `isPPT_kzgBindToQsdhAdversary`, `succProbability_kzgEvalBindingGame_le`,
   `kzgEvalBinding_indistinguishable_of_qsdhHard`):** negates the evaluation point modulo `q` via
   `PrimeOrderGroupFamily.negModNat` and computes `kzgExtractTrapdoor` via
   `PrimeOrderGroupFamily.extractNatOrZero` and `PrimeOrderGroupFamily.wordSub`, proving uniform
   strict-PPT preservation, pointwise advantage dominance against `BonehBoyenSig.qsdhGame`, and
   uniform strict-PPT indistinguishability under `BonehBoyenSig.QSDHHard` for any
   `PolynomiallyBounded` degree schedule `d`.
3. **Non-vacuity refutations (`kzgZeroTauAttacker`, `succProbability_kzgZeroTauAttacker_ge`,
   `not_kzgEvalBinding_const_group`):** exhibits a uniform strict-PPT attacker winning
   `kzgEvalBindingGame` with probability at least `1 / P.G₀.order desc` on any fixed group
   parameter `desc`.

## Main definitions

* `Cslib.Crypto.Protocols.KZG.KzgBindAdversary`,
  `Cslib.Crypto.Protocols.KZG.KzgBindAdversary.IsPPT`,
  `Cslib.Crypto.Protocols.KZG.isEvalEquivocation`,
  `Cslib.Crypto.Protocols.KZG.kzgEvalBindingGame`:
  unilateral single-point KZG evaluation-binding adversary interface and experiment (reusing
  `Cslib.Crypto.PairingGroupFamily.EvalEquivocation` and `EvalEquivocationWord`).
* `Cslib.Crypto.Protocols.KZG.kzgBindToQsdhAdversary`: trapdoor-extractor reduction from
  single-point KZG evaluation binding to `BonehBoyenSig.qsdhGame`.

## Main results

* `Cslib.Crypto.Protocols.KZG.isPPT_kzgBindToQsdhAdversary`: uniform strict-PPT certificate for
  `kzgBindToQsdhAdversary`.
* `Cslib.Crypto.Protocols.KZG.succProbability_kzgEvalBindingGame_le`: pointwise success-probability
  dominance against `BonehBoyenSig.qsdhGame`.
* `Cslib.Crypto.Protocols.KZG.kzgEvalBinding_indistinguishable_of_qsdhHard`: uniform strict-PPT
  reduction step from single-point KZG evaluation binding to `BonehBoyenSig.QSDHHard`.
* `Cslib.Crypto.Protocols.KZG.not_kzgEvalBinding_const_group`: non-vacuity refutation on any fixed
  group parameter.

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010].
-/

public section

namespace Cslib.Crypto.Protocols.KZG

open Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability
open Turing Turing.MultiTapeTM
open scoped NNReal ENNReal

section Games

/-- Type of unilateral single-point KZG evaluation-binding adversaries receiving a
`BonehBoyenSig.QSDHInput P` (`[τ ^ i]₀` in `G₀` and `[τ]₁` in `G₁`, with no higher `G₁` powers)
and outputting raw `PairingGroupFamily.EvalEquivocationWord` candidates. -/
abbrev KzgBindAdversary (P : PairingGroupFamily) : Type :=
  ℕ → QSDHInput P → ProbComp PairingGroupFamily.EvalEquivocationWord

/-- A KZG evaluation-binding adversary is strict PPT when one uniform machine maps
`(1^n, QSDHInput P)` to `PairingGroupFamily.encEvalEquivocationWord`. -/
@[expose] def KzgBindAdversary.IsPPT {P : PairingGroupFamily}
    (adversary : KzgBindAdversary P) : Prop :=
  IsPPTOn (encProd encUnary (encQSDHInput P)) PairingGroupFamily.encEvalEquivocationWord
    fun x => adversary x.1 x.2

/-- Winning predicate for single-point KZG evaluation binding against trapdoor `τ`: two accepting
single-point openings of distinct values (`value₁ ≠ value₂`) for the same `(commitment, point)`.
-/
@[expose] def isEvalEquivocation (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (τ : ZMod (P.G₀.order desc)) (b : P.EvalEquivocation desc) : Bool :=
  let srs := KZGSRS.setup P desc d τ
  decide (b.value₁ ≠ b.value₂) &&
    kzgVerifySingle srs b.commitment b.point b.value₁ b.proof₁ &&
    kzgVerifySingle srs b.commitment b.point b.value₂ b.proof₂

/-- The concrete unilateral single-point KZG evaluation-binding experiment: the adversary receives
only the `QSDHInput` `(desc, [g₀, …, τ ^ (d n) • g₀], τ • g₁)` without higher `G₁` powers, and
wins when its raw `EvalEquivocationWord` output is the canonical encoding of a valid
`PairingGroupFamily.EvalEquivocation` passing `isEvalEquivocation`. -/
@[expose] noncomputable def kzgEvalBindingGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) (adversary : KzgBindAdversary P) (n : ℕ) :
    Game := do
  let desc ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let inp : QSDHInput P :=
    ⟨desc, P.G₀.powerTable desc (d n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
  let out ← ProbComp.eval (adversary n inp)
  return @decide
    (∃ b : P.EvalEquivocation desc,
      PairingGroupFamily.EvalEquivocation.encode desc b = out ∧
        isEvalEquivocation P desc (d n) τ b = true)
    (Classical.propDecidable _)

end Games

section Reduction

/-- Word-level `q`-SDH extraction transform on a single KZG equivocation candidate: negates `point`
modulo `q` via `negModNat` and computes `(value₂ - value₁)⁻¹ • (proof₁ - proof₂)` via
`extractNatOrZero` and `wordSub`. -/
private def kzgExtractQsdhWord (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (w : PairingGroupFamily.EvalEquivocationWord) : ℕ × List Bool :=
  let q := P.G₀.order desc
  let c := PrimeOrderGroupFamily.negModNat q w.point
  let invDiff := PrimeOrderGroupFamily.extractNatOrZero q w.value₂ 1 w.value₁ 0
  (c, P.G₀.smul (desc, invDiff, P.G₀.wordSub desc w.proof₁ w.proof₂))

/-- Concrete KZG-to-`q`-SDH adversary reduction mapping `KzgBindAdversary P` to
`BonehBoyenSig.QSDHAdversary P`. -/
def kzgBindToQsdhAdversary {P : PairingGroupFamily}
    (adversary : KzgBindAdversary P) : QSDHAdversary P :=
  fun n inp => kzgExtractQsdhWord P inp.desc <$> adversary n inp

open PairingGroupFamily in
private theorem computableInPolyTime_kzgExtractQsdhWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : (ℕ × QSDHInput P) × EvalEquivocationWord =>
        kzgExtractQsdhWord P p.1.2.desc p.2)
      (encProd (encProd encUnary (encQSDHInput P)) encEvalEquivocationWord)
      (encProd encNat encBits) := by
  have hc : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × EvalEquivocationWord =>
        PrimeOrderGroupFamily.negModNat (P.G₀.order p.1.2.desc) p.2.point)
      (encProd (encProd encUnary (encQSDHInput P)) encEvalEquivocationWord)
      encNat := by
    unfold PrimeOrderGroupFamily.negModNat
    realize_ppt
  have hw : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × EvalEquivocationWord =>
        P.G₀.smul (p.1.2.desc,
          PrimeOrderGroupFamily.extractNatOrZero (P.G₀.order p.1.2.desc)
            p.2.value₂ 1 p.2.value₁ 0,
          P.G₀.wordSub p.1.2.desc p.2.proof₁ p.2.proof₂))
      (encProd (encProd encUnary (encQSDHInput P)) encEvalEquivocationWord)
      encBits := by polytime
  have hpair : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × EvalEquivocationWord =>
        (PrimeOrderGroupFamily.negModNat (P.G₀.order p.1.2.desc) p.2.point,
          P.G₀.smul (p.1.2.desc,
            PrimeOrderGroupFamily.extractNatOrZero (P.G₀.order p.1.2.desc)
              p.2.value₂ 1 p.2.value₁ 0,
            P.G₀.wordSub p.1.2.desc p.2.proof₁ p.2.proof₂)))
      (encProd (encProd encUnary (encQSDHInput P)) encEvalEquivocationWord)
      (encProd encNat encBits) := by fun_prop
  exact hpair

/-- Strict-PPT preservation for `kzgBindToQsdhAdversary`: mapping any uniform strict-PPT
KZG evaluation-binding adversary produces a uniform strict-PPT `QSDHAdversary`. -/
theorem isPPT_kzgBindToQsdhAdversary {P : PairingGroupFamily}
    {adversary : KzgBindAdversary P} (hA : adversary.IsPPT) :
    (kzgBindToQsdhAdversary adversary).IsPPT := by
  unfold QSDHAdversary.IsPPT kzgBindToQsdhAdversary
  exact hA.map_with (computableInPolyTime_kzgExtractQsdhWord P)

private theorem isQsdhSolution_of_equivocation {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {d : ℕ} {τ : ZMod (P.G₀.order desc)} (b : P.EvalEquivocation desc)
    (heq : isEvalEquivocation P desc d τ b = true) :
    let res := kzgExtractQsdhWord P desc (PairingGroupFamily.EvalEquivocation.encode desc b)
    τ + (res.1 : ZMod (P.G₀.order desc)) ≠ 0 ∧
      res.2 = P.G₀.encode desc
        ((τ + (res.1 : ZMod (P.G₀.order desc)))⁻¹ • P.G₀.generator desc) := by
  have hprime := P.G₀.prime_order desc
  have : Fact (Nat.Prime (P.G₀.order desc)) := ⟨hprime⟩
  have : NeZero (P.G₀.order desc) := ⟨hprime.ne_zero⟩
  simp only [isEvalEquivocation, Bool.and_eq_true, decide_eq_true_eq] at heq
  rcases heq with ⟨⟨hne, hv₁⟩, hv₂⟩
  obtain ⟨hτ, hw, _⟩ := extractTrapdoor_of_equivocation τ b.commitment b.point b.value₁ b.proof₁
    b.value₂ b.proof₂ hne hv₁ hv₂
  have hc_cast : ((PrimeOrderGroupFamily.negModNat (P.G₀.order desc) b.point.val : ℕ) :
      ZMod (P.G₀.order desc)) = -b.point := by
    rw [PrimeOrderGroupFamily.negModNat_natCast, ZMod.natCast_zmod_val]
  have hinv : (PrimeOrderGroupFamily.extractNatOrZero (P.G₀.order desc) b.value₂.val 1
      b.value₁.val 0 : ZMod (P.G₀.order desc)) = (b.value₂ - b.value₁)⁻¹ := by
    simp [PrimeOrderGroupFamily.extractNatOrZero_cast]
  simp only [kzgExtractQsdhWord, PairingGroupFamily.EvalEquivocation.encode, hc_cast,
    ← sub_eq_add_neg]
  refine ⟨sub_ne_zero.mpr hτ, ?_⟩
  rw [P.G₀.wordSub_encode, P.G₀.smul_encode, hinv]
  exact congrArg (P.G₀.encode desc) hw

/-- Every unilateral single-point KZG evaluation-binding adversary is bounded in success probability
by `kzgBindToQsdhAdversary adversary` in `BonehBoyenSig.qsdhGame`. -/
theorem succProbability_kzgEvalBindingGame_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) (adversary : KzgBindAdversary P) (n : ℕ) :
    Game.succProbability (kzgEvalBindingGame P setup d adversary n) ≤
      Game.succProbability (qsdhGame P d setup (kzgBindToQsdhAdversary adversary) n) := by
  let μ : PMF (Σ desc : P.G₀.Desc, ZMod (P.G₀.order desc)) :=
    (setup n).bind fun desc =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map fun τ => ⟨desc, τ⟩
  let run : (x : Σ desc : P.G₀.Desc, ZMod (P.G₀.order desc)) →
      PMF PairingGroupFamily.EvalEquivocationWord :=
    fun x => ProbComp.eval (adversary n
      ⟨x.1, P.G₀.powerTable x.1 (d n) x.2, P.G₁.encode x.1 (x.2 • P.G₁.generator x.1)⟩)
  let p : (x : Σ desc : P.G₀.Desc, ZMod (P.G₀.order desc)) →
      PairingGroupFamily.EvalEquivocationWord → Prop :=
    fun x out => ∃ b : P.EvalEquivocation x.1,
      PairingGroupFamily.EvalEquivocation.encode x.1 b = out ∧
        isEvalEquivocation P x.1 (d n) x.2 b = true
  let q : (x : Σ desc : P.G₀.Desc, ZMod (P.G₀.order desc)) →
      PairingGroupFamily.EvalEquivocationWord → Prop :=
    fun x out =>
      let res := kzgExtractQsdhWord P x.1 out
      x.2 + (res.1 : ZMod (P.G₀.order x.1)) ≠ 0 ∧
        res.2 = P.G₀.encode x.1
          ((x.2 + (res.1 : ZMod (P.G₀.order x.1)))⁻¹ • P.G₀.generator x.1)
  have h1 : kzgEvalBindingGame P setup d adversary n =
      μ.bind fun x => (run x).map fun out => @decide (p x out) (Classical.propDecidable _) := by
    simp only [kzgEvalBindingGame, μ, run, p, pmf_norm, ← PMF.bind_pure_comp]
  have h2 : qsdhGame P d setup (kzgBindToQsdhAdversary adversary) n =
      μ.bind fun x => (run x).map fun out => @decide (q x out) (Classical.propDecidable _) := by
    simp only [qsdhGame, kzgBindToQsdhAdversary, μ, run, q, pmf_norm, ← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl))))
  rw [h1, h2]
  refine Game.succProbability_bind_le_of_imp μ run p q ?_
  rintro ⟨desc, τ⟩ _ _ _ ⟨b, rfl, hb⟩
  exact isQsdhSolution_of_equivocation b hb

/-- Uniform strict-PPT reduction step from unilateral single-point KZG evaluation binding to the
novel unilateral `q`-SDH assumption `BonehBoyenSig.QSDHHard` (with ideal uniform
`τ : ZMod (P.G₀.order desc)` including `0` and raw `EvalEquivocationWord` adversary outputs,
checked for canonical `EvalEquivocation` encoding membership inside `kzgEvalBindingGame`) for any
`PolynomiallyBounded` degree schedule `d`. -/
theorem kzgEvalBinding_indistinguishable_of_qsdhHard (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) (hd : PolynomiallyBounded d)
    (hQsdh : QSDHHard P setup) :
    Game.Indistinguishable (kzgEvalBindingGame P setup d) (fun _ _ => PMF.pure false)
      KzgBindAdversary.IsPPT := by
  intro adversary hA
  exact negligible_of_le
    (hQsdh d hd (kzgBindToQsdhAdversary adversary) (isPPT_kzgBindToQsdhAdversary hA))
    fun n => by
      simpa only [Game.advantage_pure_false] using
        succProbability_kzgEvalBindingGame_le P setup d adversary n

end Reduction

section NonVacuity

/-- Constant-output poly-time attacker breaking single-point KZG evaluation binding whenever
`τ = 0` (`commitment = 0`, `point = 1`, `(0, 0)` and `(1, g₀)`). -/
@[expose] def kzgZeroTauAttacker (P : PairingGroupFamily) : KzgBindAdversary P :=
  fun _ inp =>
    let g0 := P.G₀.encode inp.desc (P.G₀.generator inp.desc)
    let zero := P.G₀.smul (inp.desc, 0, g0)
    pure ⟨zero, 1, 0, zero, 1, g0⟩

/-- `kzgZeroTauAttacker` runs in uniform strict polynomial time. -/
theorem isPPT_kzgZeroTauAttacker (P : PairingGroupFamily) :
    (kzgZeroTauAttacker P).IsPPT := by
  have hg : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P => P.G₀.encode x.2.desc (P.G₀.generator x.2.desc))
      (encProd encUnary (encQSDHInput P)) encBits := by fun_prop
  have h0 : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P =>
        P.G₀.smul (x.2.desc, 0, P.G₀.encode x.2.desc (P.G₀.generator x.2.desc)))
      (encProd encUnary (encQSDHInput P)) encBits := by polytime
  exact (PairingGroupFamily.encEvalEquivocationWord_mk_polyTime h0
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0) h0
    (ComputableInPolyTime.const 1) hg).isPPTOn

private theorem isEvalEquivocation_zeroTau (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    isEvalEquivocation P desc d 0 ⟨0, 1, 0, 0, 1, P.G₀.generator desc⟩ = true := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  have : Nontrivial (ZMod (P.G₀.order desc)) :=
    ZMod.nontrivial_iff.mpr (P.G₀.prime_order desc).ne_one
  simp only [isEvalEquivocation, Bool.and_eq_true, decide_eq_true_eq,
    kzgVerifySingle_eq_true_iff, KZGSRS.setup,
    zero_smul, zero_sub, sub_zero, map_zero, LinearMap.zero_apply, one_smul,
    map_neg, LinearMap.neg_apply, neg_zero]
  exact ⟨⟨zero_ne_one, trivial⟩, trivial⟩

private theorem succProbability_kzgEvalBindingGame_pure_zeroTau_ge {P : PairingGroupFamily}
    (desc : P.G₀.Desc) (d : ℕ → ℕ) (n : ℕ) (adversary : KzgBindAdversary P)
    (hout : adversary n ⟨desc, P.G₀.powerTable desc (d n) 0,
        P.G₁.encode desc ((0 : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩ =
      pure (PairingGroupFamily.EvalEquivocation.encode desc
        ⟨0, 1, 0, 0, 1, P.G₀.generator desc⟩)) :
    (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0) ≤
      Game.succProbability (kzgEvalBindingGame P (fun _ => PMF.pure desc) d adversary n) := by
  have hge : ((P.G₀.order desc : ℝ≥0∞)⁻¹) ≤
      (kzgEvalBindingGame P (fun _ => PMF.pure desc) d adversary n) true := by
    simp only [kzgEvalBindingGame, Bind.bind, PMF.bind_apply,
      show (pure : Bool → PMF Bool) = PMF.pure from rfl, PMF.pure_apply,
      PMF.uniformOfFintype_apply, ZMod.card, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (P.G₀.order desc)))
    rw [hout, ProbComp.eval_pure]
    simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    have hdec : @decide (∃ b : P.EvalEquivocation desc,
        PairingGroupFamily.EvalEquivocation.encode desc b =
          PairingGroupFamily.EvalEquivocation.encode desc ⟨0, 1, 0, 0, 1, P.G₀.generator desc⟩ ∧
          isEvalEquivocation P desc (d n) 0 b = true) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _)
        ⟨⟨0, 1, 0, 0, 1, P.G₀.generator desc⟩, rfl, isEvalEquivocation_zeroTau P desc (d n)⟩
    simp [hdec]
  rw [Game.succProbability, one_div]
  ennreal_to_nnreal at hge
  exact hge

/-- **Non-vacuity concrete lower bound:** on any fixed group parameter `desc`, `kzgZeroTauAttacker`
wins `kzgEvalBindingGame` with probability at least `1 / P.G₀.order desc`. -/
theorem succProbability_kzgZeroTauAttacker_ge (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (d : ℕ → ℕ) (n : ℕ) :
    (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0) ≤
      Game.succProbability (kzgEvalBindingGame P (fun _ => PMF.pure desc) d
        (kzgZeroTauAttacker P) n) := by
  refine succProbability_kzgEvalBindingGame_pure_zeroTau_ge desc d n (kzgZeroTauAttacker P) ?_
  have : Fact (1 < P.G₀.order desc) := ⟨(P.G₀.prime_order desc).one_lt⟩
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  simp only [kzgZeroTauAttacker, PairingGroupFamily.EvalEquivocation.encode, P.G₀.smul_encode,
    Nat.cast_zero, zero_smul, ZMod.val_one, ZMod.val_zero]

/-- **Asymptotic non-vacuity refutation:** KZG evaluation binding fails for every fixed group
parameter `desc`. -/
theorem not_kzgEvalBinding_const_group (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ → ℕ) :
    ¬ Game.Indistinguishable (kzgEvalBindingGame P (fun _ => PMF.pure desc) d)
        (fun _ _ => PMF.pure false) KzgBindAdversary.IsPPT := by
  intro h
  have hneg := h (kzgZeroTauAttacker P) (isPPT_kzgZeroTauAttacker P)
  have hpos : (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0) ≠ 0 := by
    simp [(P.G₀.prime_order desc).ne_zero]
  exact not_negligible_const hpos (negligible_of_le hneg fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_kzgZeroTauAttacker_ge P desc d n)

/-- Positive witness: a `P`-polymorphic SRS-reading adversary forwarding raw words
`inp.powers.getD 1 []` and `inp.powers.getD 0 []` is uniform strict PPT without requiring a
group-membership test or decoder on `P.G₀`, transfers through `kzgBindToQsdhAdversary`, and wins
`kzgEvalBindingGame` at `τ = 0` with probability at least `1 / P.G₀.order desc` whenever
`1 ≤ d n`. -/
private example (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ → ℕ) (n : ℕ) (hd : 1 ≤ d n) :
    let adv : KzgBindAdversary P := fun _ inp =>
      let c := inp.powers.getD 1 []
      pure ⟨c, 1, 0, c, 1, inp.powers.getD 0 []⟩
    adv.IsPPT ∧ (kzgBindToQsdhAdversary adv).IsPPT ∧
      (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0) ≤
        Game.succProbability (kzgEvalBindingGame P (fun _ => PMF.pure desc) d adv n) := by
  intro adv
  have hA : adv.IsPPT := by
    have hpow : ComputableInPolyTime (fun x : ℕ × QSDHInput P => x.2.powers)
        (encProd encUnary (encQSDHInput P)) (encList encBits) := by fun_prop
    have hc := ComputableInPolyTime.listGetDWithInput hpow (ComputableInPolyTime.const 1) []
    have hg := ComputableInPolyTime.listGetDWithInput hpow (ComputableInPolyTime.const 0) []
    exact (PairingGroupFamily.encEvalEquivocationWord_mk_polyTime hc
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0) hc
      (ComputableInPolyTime.const 1) hg).isPPTOn
  refine ⟨hA, isPPT_kzgBindToQsdhAdversary hA,
    succProbability_kzgEvalBindingGame_pure_zeroTau_ge desc d n adv ?_⟩
  have h0 : (P.G₀.powerTable desc (d n) 0).getD 0 [] = P.G₀.encode desc (P.G₀.generator desc) := by
    simp [PrimeOrderGroupFamily.powerTable]
  have h1 : (P.G₀.powerTable desc (d n) 0).getD 1 [] = P.G₀.encode desc 0 := by
    have hlt : 1 < (P.G₀.powerTable desc (d n) 0).length := by
      simp only [PrimeOrderGroupFamily.length_powerTable]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      PrimeOrderGroupFamily.getElem_powerTable, pow_one, zero_smul]
  have : Fact (1 < P.G₀.order desc) := ⟨(P.G₀.prime_order desc).one_lt⟩
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  simp only [adv, PairingGroupFamily.EvalEquivocation.encode, h0, h1, ZMod.val_one, ZMod.val_zero]

/-- Negative boundary witness: for every pairing group family `P` and descriptor `desc`, there
exists an off-range word `bad ∉ Set.range (P.G₀.encode desc)`, and the strict-PPT adversary
outputting `bad` as `commitment` (with valid `kzgZeroTauAttacker` values elsewhere) is rejected by
`kzgEvalBindingGame` with success probability `0`. -/
private example (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ → ℕ) (n : ℕ) :
    ∃ bad : List Bool, bad ∉ Set.range (P.G₀.encode desc) ∧
      let adv : KzgBindAdversary P := fun _ inp =>
        let g0 := P.G₀.encode inp.desc (P.G₀.generator inp.desc)
        let zero := P.G₀.smul (inp.desc, 0, g0)
        pure ⟨bad, 1, 0, zero, 1, g0⟩
      adv.IsPPT ∧
        Game.succProbability (kzgEvalBindingGame P (fun _ => PMF.pure desc) d adv n) = 0 := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  have : Finite (P.G₀.Carrier desc) :=
    Finite.of_surjective _ (P.G₀.smul_generator_surjective desc)
  obtain ⟨bad, _, hbad⟩ := (Set.infinite_univ.sdiff (Set.finite_range (P.G₀.encode desc))).nonempty
  refine ⟨bad, hbad, ?_, ?_⟩
  · have hg : ComputableInPolyTime
        (fun x : ℕ × QSDHInput P => P.G₀.encode x.2.desc (P.G₀.generator x.2.desc))
        (encProd encUnary (encQSDHInput P)) encBits := by fun_prop
    have h0 : ComputableInPolyTime
        (fun x : ℕ × QSDHInput P =>
          P.G₀.smul (x.2.desc, 0, P.G₀.encode x.2.desc (P.G₀.generator x.2.desc)))
        (encProd encUnary (encQSDHInput P)) encBits := by polytime
    exact (PairingGroupFamily.encEvalEquivocationWord_mk_polyTime
      (ComputableInPolyTime.const (encOut := encBits) bad)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0) h0
      (ComputableInPolyTime.const 1) hg).isPPTOn
  · have hzero : (kzgEvalBindingGame P (fun _ => PMF.pure desc) d
        (fun _ inp =>
          let g0 := P.G₀.encode inp.desc (P.G₀.generator inp.desc)
          let zero := P.G₀.smul (inp.desc, 0, g0)
          pure ⟨bad, 1, 0, zero, 1, g0⟩) n) true = 0 := by
      simp only [kzgEvalBindingGame, Bind.bind, PMF.bind_apply, ProbComp.eval_pure,
        show (pure : Bool → PMF Bool) = PMF.pure from rfl, PMF.pure_apply,
        ite_mul, one_mul, zero_mul, tsum_ite_eq]
      rw [tsum_eq_zero_iff]
      intro τ
      have hno : ¬ ∃ b : P.EvalEquivocation desc,
          PairingGroupFamily.EvalEquivocation.encode desc b =
            ⟨bad, 1, 0, P.G₀.smul (desc, 0, P.G₀.encode desc (P.G₀.generator desc)), 1,
              P.G₀.encode desc (P.G₀.generator desc)⟩ ∧
            isEvalEquivocation P desc (d n) τ b = true := by
        rintro ⟨b, henc, _⟩
        exact hbad ⟨b.commitment, congrArg PairingGroupFamily.EvalEquivocationWord.commitment henc⟩
      have hdec : @decide (∃ b : P.EvalEquivocation desc,
          PairingGroupFamily.EvalEquivocation.encode desc b =
            ⟨bad, 1, 0, P.G₀.smul (desc, 0, P.G₀.encode desc (P.G₀.generator desc)), 1,
              P.G₀.encode desc (P.G₀.generator desc)⟩ ∧
            isEvalEquivocation P desc (d n) τ b = true) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hno
      simp [hdec]
    simp [Game.succProbability, hzero]

end NonVacuity

end Cslib.Crypto.Protocols.KZG
