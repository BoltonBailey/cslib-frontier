/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Positivity

/-!
# World-Parametric Black-Box Reduction Taxonomy (after `ReingoldTrevisanVadhan2004`)

This module provides a world-parametric over-approximation of the Reingold-Trevisan-Vadhan
(`[ReingoldTrevisanVadhan2004]`) hierarchy of black-box reductions, designed for **oracle
separation and impossibility proofs** rather than positive computational reduction certificates:

* Concrete and asymptotic oracle-relativized cryptographic primitives (`OraclePrimitive`,
  `AsymptoticOraclePrimitive`), their one-sided constructors (`oneSided`), slice-locality
  (`AsymptoticOraclePrimitive.SliceLocal`), and oracle-distribution averages (`avg`).
* Concrete and asymptotic world-parametric fully black-box (`FullyBlackBoxReduction`,
  `AsymptoticFullyBlackBoxReduction`), semi-black-box (`SemiBlackBoxReduction`,
  `AsymptoticSemiBlackBoxReduction`), and relativizing reductions (`RelativizingReduction`,
  `AsymptoticRelativizingReduction`), together with the forward inclusion hierarchy
  `FBB → SBB → REL` and single-oracle-to-distribution lifting (`toAvgOfOneSided`).
* Master oracle-separation refutation theorems (`not_relativizingReduction_of_separating_oracle`,
  `not_asymptoticRelativizingReduction_of_separating_oracle`,
  `not_asymptoticFullyBlackBoxReduction_of_separating_distribution`).

## Scope and relationship to `[ReingoldTrevisanVadhan2004]`

Because `Impl` and `Adv` are arbitrary Lean types rather than a fixed oracle-machine model, the
reduction structures in this file deliberately **over-approximate** the textbook RTV04 classes
(making every `¬` impossibility theorem strictly stronger, while positive inhabitants do **not**
certify computable or oracle-machine reductions):

1. `construct : P.Impl → Q.Impl` and `reduce : P.Impl → Q.Adv → P.Adv` (or `c`-indexed
   `reduce : P.Impl → Q.Adv → ℕ → P.Adv` in `AsymptoticFullyBlackBoxReduction`, capturing
   `poly(n, 1/ε)`-budget reductions whose resource budget scales with the inverse-polynomial
   advantage exponent `c`) are arbitrary (possibly noncomputable, non-black-box) Lean functions
   constrained only to be independent of the oracle world `w`.
2. `SemiBlackBoxReduction` and `AsymptoticSemiBlackBoxReduction` transfer security only against
   `Q.Admissible` adversaries (weakly black-box / WBB shape), matching RTV04 semi-black-box
   reductions only when `World` itself supplies arbitrary breaking oracles hidden from `Q.Impl`.
   Similarly, `RelativizingReduction` and `AsymptoticRelativizingReduction` match RTV04 `REL` only
   when `Q.Impl` accesses the full oracle carried by `World` (withholding part of the oracle from
   `Q.Impl` yields only a restricted-implementation separation) and `P.Admissible`/`Q.Admissible`
   match the intended computational resource model.
3. Concrete `RelativizingReduction.exists_secure` places `∃ g` inside `∀ w b ε`, allowing `g` to
   depend on `(b, ε)` as well as `w`.
4. `AsymptoticOraclePrimitive.avg` samples only slice `O ← μ n` at parameter `n` (since `PMF` is
   countably supported and cannot represent an uncountable infinite product `∏ k, μ k`), so it
   requires `P.SliceLocal`, making the result independent of off-slice coordinates `k ≠ n` filled
   by `patchOracle`.
5. `AsymptoticFullyBlackBoxReduction` indexes `reduce` by the advantage exponent `c : ℕ` and
   deduces `∀ᶠ n, adv_Q < 1 / (n + 1) ^ c` from `Negligible (adv_P (reduce f A c))` per world
   `w`, capturing arbitrary polynomial-degree advantage loss (`adv_Q ^ k`), `poly(n, 1/ε)`-budget
   reductions (such as Goldreich-Levin-style reductions whose budget scales with `c`),
   world-dependent losses, and arbitrary cross-slice reindexing (`m(n) ≠ n`) on general
   primitives. However, `AsymptoticFullyBlackBoxReduction.toAvgOfOneSided` and
   `not_asymptoticFullyBlackBoxReduction_of_separating_distribution` require `P.SliceLocal` and
   `Q.SliceLocal`, restricting experiments at parameter `n` to slice `w n` alone (ruling out
   `Q_shift`-style cross-slice `f_{m(n)}` or multi-length queries and leaving only index-shifting
   inside `Negligible → Negligible` across independent slices). Concrete
   `FullyBlackBoxReduction.toAvgOfOneSided` remains restricted to affine loss curves
   `fun b x => c b * x + err b`.

## Main definitions

* `Cslib.Crypto.BlackBoxSeparation.OraclePrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.OraclePrimitive.oneSided`,
  `Cslib.Crypto.BlackBoxSeparation.OraclePrimitive.avg`: concrete oracle-relativized primitives and
  their oracle-distribution average.
* `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.SemiBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.RelativizingReduction`: concrete world-parametric RTV-style
  reduction over-approximations.
* `Cslib.Crypto.BlackBoxSeparation.AsymptoticOraclePrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticOraclePrimitive.SliceLocal`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticOraclePrimitive.avg`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticFullyBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticSemiBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticRelativizingReduction`: asymptotic (`Negligible`)
  world-parametric RTV-style reduction over-approximations.

## Main results

* `Cslib.Crypto.BlackBoxSeparation.AsymptoticOraclePrimitive.avg_game1_eq`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticOraclePrimitive.avg_game2_eq`: off-slice
  independence of `AsymptoticOraclePrimitive.avg` for slice-local primitives.
* `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction.toSemiBlackBox`,
  `Cslib.Crypto.BlackBoxSeparation.SemiBlackBoxReduction.toRelativizing`,
  `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction.toRelativizing`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticFullyBlackBoxReduction.toSemiBlackBox`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticSemiBlackBoxReduction.toRelativizing`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticFullyBlackBoxReduction.toRelativizing`: concrete and
  asymptotic hierarchy inclusions.
* `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction.toAvgOfOneSided`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticFullyBlackBoxReduction.toAvgOfOneSided`:
  single-oracle-to-distribution lifting theorems.
* `Cslib.Crypto.BlackBoxSeparation.not_relativizingReduction_of_separating_oracle`,
  `Cslib.Crypto.BlackBoxSeparation.not_asymptoticRelativizingReduction_of_separating_oracle`,
  `Cslib.Crypto.BlackBoxSeparation.not_asymptoticFullyBlackBoxReduction_of_separating_distribution`:
  master oracle-separation refutation theorems.

## References

Citations use bibliographic metadata only (`references.bib`); paywalled proceedings text was not
locally inspected and no paper-internal numbering is claimed:

* [O. Reingold, L. Trevisan, S. Vadhan, *Notions of Reducibility between Cryptographic
  Primitives*][ReingoldTrevisanVadhan2004], TCC 2004, LNCS 2951, 1-20.
-/

public section

namespace Cslib.Crypto.BlackBoxSeparation

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Concrete RTV Black-Box Reduction Taxonomy -/

/-- A concrete oracle-relativized cryptographic primitive over a universe `World` of oracles (or
oracle environments). An implementation `f : Impl` is syntactically/functionally valid relative to
`w : World` when `Valid w f` holds, and security against adversaries of resource budget `b : Budget`
is measured by `Game.advantage (game1 w f A) (game2 w f A) : ℝ≥0`. -/
structure OraclePrimitive (World : Type*) where
  /-- Type of candidate implementations (oracle-aided constructions). -/
  Impl : Type*
  /-- Type of adversaries attacking implementations of this primitive. -/
  Adv : Type*
  /-- Resource or query budget index for adversaries. -/
  Budget : Type*
  /-- Functional validity / correctness of implementation `f` relative to oracle world `w`. -/
  Valid : World → Impl → Prop
  /-- Resource admissibility of adversary `A` at budget `b`. -/
  Admissible : Budget → Adv → Prop
  /-- Left security experiment for implementation `f` and adversary `A` relative to `w`. -/
  game1 : World → Impl → Adv → Game
  /-- Right security experiment (`PMF.pure false` for one-sided games). -/
  game2 : World → Impl → Adv → Game

namespace OraclePrimitive

/-- Distinguishing advantage of adversary `A` against implementation `f` in oracle world `w`. -/
@[expose] noncomputable def advantage {World : Type*} (P : OraclePrimitive World)
    (w : World) (f : P.Impl) (A : P.Adv) : ℝ≥0 :=
  Game.advantage (P.game1 w f A) (P.game2 w f A)

/-- Construct a one-sided search, inversion, collision, or key-recovery oracle primitive whose right
experiment is certain failure `PMF.pure false`. -/
@[expose] noncomputable def oneSided {World : Type*} (Impl Adv Budget : Type*)
    (Valid : World → Impl → Prop) (Admissible : Budget → Adv → Prop)
    (game : World → Impl → Adv → Game) : OraclePrimitive World where
  Impl := Impl
  Adv := Adv
  Budget := Budget
  Valid := Valid
  Admissible := Admissible
  game1 := game
  game2 := fun _ _ _ => PMF.pure false

/-- For a one-sided oracle primitive, `advantage` equals `Game.succProbability`. -/
@[simp, scoped grind =]
theorem oneSided_advantage {World : Type*} {Impl Adv Budget : Type*}
    {Valid : World → Impl → Prop} {Admissible : Budget → Adv → Prop}
    {game : World → Impl → Adv → Game} (w : World) (f : Impl) (A : Adv) :
    (oneSided Impl Adv Budget Valid Admissible game).advantage w f A =
      Game.succProbability (game w f A) := by
  simp [oneSided, advantage]

/-- Implementation `f` of `P` is `(b, ε)`-secure in oracle world `w` when every `b`-admissible
adversary achieves advantage at most `ε`. -/
@[expose] def SecureAt {World : Type*} (P : OraclePrimitive World)
    (w : World) (f : P.Impl) (b : P.Budget) (ε : ℝ≥0) : Prop :=
  ∀ A, P.Admissible b A → P.advantage w f A ≤ ε

/-- Implementation `f` of `P` is `(b, δ)`-broken in oracle world `w` when some `b`-admissible
adversary achieves advantage at least `δ`. -/
@[expose] def BrokenAt {World : Type*} (P : OraclePrimitive World)
    (w : World) (f : P.Impl) (b : P.Budget) (δ : ℝ≥0) : Prop :=
  ∃ A, P.Admissible b A ∧ δ ≤ P.advantage w f A

/-- A `(b, δ)`-break with `ε < δ` refutes `(b, ε)`-security. -/
theorem not_secureAt_of_brokenAt {World : Type*} {P : OraclePrimitive World}
    {w : World} {f : P.Impl} {b : P.Budget} {ε δ : ℝ≥0}
    (hbreak : P.BrokenAt w f b δ) (hlt : ε < δ) : ¬ P.SecureAt w f b ε := by
  rintro hsec
  obtain ⟨A, hA, hδ⟩ := hbreak
  exact not_le_of_gt hlt (hδ.trans (hsec A hA))

/-- Average an oracle primitive over distributions `μ : PMF Oracle`: validity holds across
`μ.support` and experiments sample `O ← μ` before running `game1` / `game2`. -/
noncomputable abbrev avg {Oracle : Type*} (P : OraclePrimitive Oracle) :
    OraclePrimitive (PMF Oracle) where
  Impl := P.Impl
  Adv := P.Adv
  Budget := P.Budget
  Valid μ f := ∀ O ∈ μ.support, P.Valid O f
  Admissible := P.Admissible
  game1 μ f A := μ.bind fun O => P.game1 O f A
  game2 μ f A := μ.bind fun O => P.game2 O f A

/-- Averaging a one-sided primitive keeps `game2 = PMF.pure false`, so its advantage is the averaged
success probability. -/
@[simp, scoped grind =]
theorem avg_oneSided_advantage {Oracle : Type*} {Impl Adv Budget : Type*}
    {Valid : Oracle → Impl → Prop} {Admissible : Budget → Adv → Prop}
    {game : Oracle → Impl → Adv → Game} (μ : PMF Oracle) (f : Impl) (A : Adv) :
    (oneSided Impl Adv Budget Valid Admissible game).avg.advantage μ f A =
      Game.succProbability (μ.bind fun O => game O f A) := by
  simp [oneSided, advantage, PMF.bind_const]

end OraclePrimitive

/-- A concrete **world-parametric fully black-box (FBB) reduction** over-approximation from `P` to
`Q` (after `[ReingoldTrevisanVadhan2004]`), intended for negative separation proofs rather than
positive computational certificates.

Unlike textbook RTV04 oracle-machine FBB reductions, `construct : P.Impl → Q.Impl` and
`reduce : P.Impl → Q.Adv → P.Adv` are arbitrary (possibly noncomputable, non-black-box) Lean
functions constrained only to be independent of the oracle world `w : World`. Every impossibility
result `¬ Nonempty (FullyBlackBoxReduction ...)` is therefore strictly stronger than ruling out
oracle-machine FBB reductions alone. -/
structure FullyBlackBoxReduction {World : Type*} (P Q : OraclePrimitive World)
    (mapBudget : Q.Budget → P.Budget) (loss : Q.Budget → ℝ≥0 → ℝ≥0) where
  /-- World-independent construction turning any valid `P`-implementation into a
  `Q`-implementation (arbitrary Lean function, with no oracle-machine constraint). -/
  construct : P.Impl → Q.Impl
  /-- World-independent reduction turning any `Q`-adversary into a `P`-adversary (arbitrary Lean
  function, with no oracle-machine or computability constraint). -/
  reduce : P.Impl → Q.Adv → P.Adv
  /-- Construction preserves validity relative to every oracle world. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Reduction maps `b`-admissible `Q`-adversaries to `mapBudget b`-admissible `P`-adversaries. -/
  admissible : ∀ f b A, Q.Admissible b A → P.Admissible (mapBudget b) (reduce f A)
  /-- The advantage-loss curve is monotone in the source advantage. -/
  loss_mono : ∀ b, Monotone (loss b)
  /-- Concrete security reduction bound holding uniformly across all oracle worlds `w`. -/
  advantage_le : ∀ w f b A, P.Valid w f → Q.Admissible b A →
    Q.advantage w (construct f) A ≤ loss b (P.advantage w f (reduce f A))

/-- A concrete **world-parametric semi-black-box (SBB) reduction** over-approximation from `P` to
`Q` (after `[ReingoldTrevisanVadhan2004]`), intended for separation proofs.

Here `construct : P.Impl → Q.Impl` is an arbitrary world-independent Lean function and `security`
quantifies only over `Q.Admissible` adversaries (weakly black-box / WBB shape), matching RTV04 SBB
only when `World` itself carries arbitrary breaking oracles hidden from `Q.Impl`. -/
structure SemiBlackBoxReduction {World : Type*} (P Q : OraclePrimitive World)
    (mapBudget : Q.Budget → P.Budget) (loss : Q.Budget → ℝ≥0 → ℝ≥0) where
  /-- World-independent construction turning any valid `P`-implementation into a
  `Q`-implementation (arbitrary Lean function, with no oracle-machine constraint). -/
  construct : P.Impl → Q.Impl
  /-- Construction preserves validity relative to every oracle world. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Security of `f` relative to `w` implies security of `construct f` relative to `w` against
  `Q.Admissible` adversaries. -/
  security : ∀ w f b ε, P.Valid w f →
    P.SecureAt w f (mapBudget b) ε → Q.SecureAt w (construct f) b (loss b ε)

/-- A concrete **world-parametric relativizing (REL) reduction** over-approximation from `P` to `Q`
(after `[ReingoldTrevisanVadhan2004]`), intended for separation proofs.

Note that `exists_secure` places `∃ g` inside `∀ w b ε`, so `g` may depend on the budget `b` and
security bound `ε` as well as the oracle world `w`. This makes negative separations
`¬ RelativizingReduction ...` strictly stronger than refuting per-`w` profile-uniform reductions,
while positive inhabitants do not certify a single `(b, ε)`-independent implementation `g`. Note
also that `RelativizingReduction` matches RTV04 `REL` only when `Q.Impl` accesses the full oracle
carried by `World` and `P.Admissible` / `Q.Admissible` match the intended resource model. -/
structure RelativizingReduction {World : Type*} (P Q : OraclePrimitive World)
    (mapBudget : Q.Budget → P.Budget) (loss : Q.Budget → ℝ≥0 → ℝ≥0) : Prop where
  /-- Relative to every oracle world `w` and concrete parameters `(b, ε)`, a secure `P` yields a
  (possibly `(w, b, ε)`-dependent) secure `Q`. -/
  exists_secure : ∀ w b ε,
    (∃ f, P.Valid w f ∧ P.SecureAt w f (mapBudget b) ε) →
      ∃ g, Q.Valid w g ∧ Q.SecureAt w g b (loss b ε)

/-- Every fully black-box reduction induces a semi-black-box reduction. -/
@[expose] def FullyBlackBoxReduction.toSemiBlackBox {World : Type*} {P Q : OraclePrimitive World}
    {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (R : FullyBlackBoxReduction P Q mapBudget loss) :
    SemiBlackBoxReduction P Q mapBudget loss where
  construct := R.construct
  valid := R.valid
  security w f b _ hf hsec A hA :=
    (R.advantage_le w f b A hf hA).trans
      (R.loss_mono b (hsec (R.reduce f A) (R.admissible f b A hA)))

/-- Every semi-black-box reduction induces a relativizing reduction. -/
theorem SemiBlackBoxReduction.toRelativizing {World : Type*} {P Q : OraclePrimitive World}
    {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (R : SemiBlackBoxReduction P Q mapBudget loss) :
    RelativizingReduction P Q mapBudget loss :=
  ⟨fun w b ε ⟨f, hf, hsec⟩ => ⟨R.construct f, R.valid w f hf, R.security w f b ε hf hsec⟩⟩

/-- Every fully black-box reduction induces a relativizing reduction. -/
theorem FullyBlackBoxReduction.toRelativizing {World : Type*} {P Q : OraclePrimitive World}
    {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (R : FullyBlackBoxReduction P Q mapBudget loss) :
    RelativizingReduction P Q mapBudget loss :=
  R.toSemiBlackBox.toRelativizing

/-- **Master Oracle Separation Refutation Theorem (Relativizing)**: if relative to a separating
oracle world `w`, there exists a valid `(mapBudget b, ε)`-secure implementation of `P` while every
valid implementation `g` of `Q` is `(b, δ)`-broken with `loss b ε < δ`, then no relativizing
reduction from `P` to `Q` with profile `(mapBudget, loss)` exists. -/
theorem not_relativizingReduction_of_separating_oracle {World : Type*}
    {P Q : OraclePrimitive World} {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (w : World) (b : Q.Budget) (ε δ : ℝ≥0) (f : P.Impl)
    (hf : P.Valid w f) (hsec : P.SecureAt w f (mapBudget b) ε)
    (hbreak : ∀ g, Q.Valid w g → Q.BrokenAt w g b δ) (hlt : loss b ε < δ) :
    ¬ RelativizingReduction P Q mapBudget loss := by
  intro R
  obtain ⟨g, hg, hgsec⟩ := R.exists_secure w b ε ⟨f, hf, hsec⟩
  exact OraclePrimitive.not_secureAt_of_brokenAt (hbreak g hg) hlt hgsec

/-- Averaging a pointwise affine success-probability bound over an arbitrary distribution `μ`. -/
private theorem succProbability_bind_le_mul_add {Oracle : Type*} (μ : PMF Oracle)
    (g h : Oracle → Game) (c err : ℝ≥0)
    (hle : ∀ O ∈ μ.support, Game.succProbability (g O) ≤ c * Game.succProbability (h O) + err) :
    Game.succProbability (μ.bind g) ≤ c * Game.succProbability (μ.bind h) + err := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal, PMF.bind_apply, PMF.bind_apply]
  have hpt : ∀ O ∈ μ.support, g O true ≤ (c : ℝ≥0∞) * h O true + (err : ℝ≥0∞) := fun O hO => by
    have := ENNReal.coe_le_coe.mpr (hle O hO)
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, Game.coe_succProbability_ennreal] using this
  calc
    ∑' O, μ O * g O true
      ≤ ∑' O, μ O * ((c : ℝ≥0∞) * h O true + (err : ℝ≥0∞)) :=
        Probability.PMF.tsum_mul_mono_support μ hpt
    _ = (c : ℝ≥0∞) * (∑' O, μ O * h O true) + (err : ℝ≥0∞) := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
          ← ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun O => by ring

/-- Lifting a single-oracle affine fully black-box reduction between one-sided primitives to their
oracle-distribution averages `P.avg` and `Q.avg`. -/
@[expose] def FullyBlackBoxReduction.toAvgOfOneSided {Oracle : Type*} {P Q : OraclePrimitive Oracle}
    {mapBudget : Q.Budget → P.Budget} {c err : Q.Budget → ℝ≥0}
    (hP2 : ∀ O f B, P.game2 O f B = PMF.pure false)
    (hQ2 : ∀ O g A, Q.game2 O g A = PMF.pure false)
    (R : FullyBlackBoxReduction P Q mapBudget (fun b x => c b * x + err b)) :
    FullyBlackBoxReduction P.avg Q.avg mapBudget (fun b x => c b * x + err b) where
  construct := R.construct
  reduce := R.reduce
  valid μ f hf O hO := R.valid O f (hf O hO)
  admissible := R.admissible
  loss_mono := R.loss_mono
  advantage_le μ f b A hf hA := by
    have hq : Q.avg.advantage μ (R.construct f) A =
        Game.succProbability (μ.bind fun O => Q.game1 O (R.construct f) A) := by
      change Game.advantage (μ.bind fun O => Q.game1 O (R.construct f) A)
          (μ.bind fun O => Q.game2 O (R.construct f) A) = _
      have h2 : (fun O => Q.game2 O (R.construct f) A) = fun _ => PMF.pure false :=
        funext fun O => hQ2 O (R.construct f) A
      rw [h2, PMF.bind_const, Game.advantage_pure_false]
    have hp : P.avg.advantage μ f (R.reduce f A) =
        Game.succProbability (μ.bind fun O => P.game1 O f (R.reduce f A)) := by
      change Game.advantage (μ.bind fun O => P.game1 O f (R.reduce f A))
          (μ.bind fun O => P.game2 O f (R.reduce f A)) = _
      have h2 : (fun O => P.game2 O f (R.reduce f A)) = fun _ => PMF.pure false :=
        funext fun O => hP2 O f (R.reduce f A)
      rw [h2, PMF.bind_const, Game.advantage_pure_false]
    rw [hq, hp]
    refine succProbability_bind_le_mul_add μ _ _ (c b) (err b) fun O hO => ?_
    have hOadv := R.advantage_le O f b A (hf O hO) hA
    change Game.advantage (Q.game1 O (R.construct f) A) (Q.game2 O (R.construct f) A) ≤
      c b * Game.advantage (P.game1 O f (R.reduce f A)) (P.game2 O f (R.reduce f A)) + err b
      at hOadv
    rw [hQ2, hP2, Game.advantage_pure_false, Game.advantage_pure_false] at hOadv
    exact hOadv

/-! ### Asymptotic (`Negligible`) RTV Reduction Taxonomy -/

/-- An asymptotic (`ℕ`-indexed) oracle-relativized cryptographic primitive over a family of oracle
worlds `World : ℕ → Type*`. Security is `Game.Indistinguishable` (negligible advantage for every
admissible adversary family). -/
structure AsymptoticOraclePrimitive (World : ℕ → Type*) where
  /-- Type of candidate implementation families. -/
  Impl : Type*
  /-- Type of adversary families. -/
  Adv : Type*
  /-- Functional validity of implementation `f` relative to oracle family `w`. -/
  Valid : ((n : ℕ) → World n) → Impl → Prop
  /-- Admissibility of adversary family `A` (e.g., polynomially bounded queries). -/
  Admissible : Adv → Prop
  /-- Left security game family. -/
  game1 : ((n : ℕ) → World n) → Impl → Adv → ℕ → Game
  /-- Right security game family (`PMF.pure false` for one-sided games). -/
  game2 : ((n : ℕ) → World n) → Impl → Adv → ℕ → Game

namespace AsymptoticOraclePrimitive

/-- Construct a one-sided asymptotic oracle primitive whose right game is `PMF.pure false`. -/
@[expose] noncomputable def oneSided {World : ℕ → Type*} (Impl Adv : Type*)
    (Valid : ((n : ℕ) → World n) → Impl → Prop) (Admissible : Adv → Prop)
    (game : ((n : ℕ) → World n) → Impl → Adv → ℕ → Game) :
    AsymptoticOraclePrimitive World where
  Impl := Impl
  Adv := Adv
  Valid := Valid
  Admissible := Admissible
  game1 := game
  game2 := fun _ _ _ _ => PMF.pure false

/-- Implementation `f` of `P` is asymptotically secure relative to oracle family `w` when every
admissible adversary has negligible advantage. -/
@[expose] def Secure {World : ℕ → Type*} (P : AsymptoticOraclePrimitive World)
    (w : (n : ℕ) → World n) (f : P.Impl) : Prop :=
  Game.Indistinguishable (P.game1 w f) (P.game2 w f) P.Admissible

/-- Implementation `f` of `P` is asymptotically broken relative to `w` when some admissible
adversary has non-negligible advantage. -/
@[expose] def Broken {World : ℕ → Type*} (P : AsymptoticOraclePrimitive World)
    (w : (n : ℕ) → World n) (f : P.Impl) : Prop :=
  ∃ A, P.Admissible A ∧ ¬ Negligible (fun n => Game.advantage (P.game1 w f A n) (P.game2 w f A n))

/-- An admissible adversary achieving constant advantage `c ≠ 0` at every parameter breaks `f`. -/
theorem broken_of_const_le {World : ℕ → Type*} {P : AsymptoticOraclePrimitive World}
    {w : (n : ℕ) → World n} {f : P.Impl} {c : ℝ≥0} (hc : c ≠ 0)
    (A : P.Adv) (hA : P.Admissible A)
    (hle : ∀ n, c ≤ Game.advantage (P.game1 w f A n) (P.game2 w f A n)) :
    P.Broken w f :=
  ⟨A, hA, fun hneg => not_negligible_const hc (negligible_of_le hneg hle)⟩

/-- An asymptotic oracle primitive `P` is **slice-local** when its security experiments at security
parameter `n` depend only on the `n`-th oracle slice `w n` (not on coordinates `w k` for `k ≠ n`).
Single-slice distribution averaging (`avg`) requires `SliceLocal` because `PMF` is countably
supported and cannot represent an uncountable infinite product `∏ k, μ k`. -/
@[expose] def SliceLocal {World : ℕ → Type*} (P : AsymptoticOraclePrimitive World) : Prop :=
  ∀ w w' f A n, w n = w' n →
    P.game1 w f A n = P.game1 w' f A n ∧ P.game2 w f A n = P.game2 w' f A n

/-- Patch a family of supported oracles from `μ` with a given realization `O` at index `n`,
filling every other index `k ≠ n` with the fixed witness `Classical.choose (μ k).support_nonempty`.
For a `SliceLocal` primitive `P`, the choice at `k ≠ n` does not affect `P.game1` or `P.game2` at
parameter `n` (see `avg_game1_eq` and `avg_game2_eq`). -/
noncomputable def patchOracle {Oracle : ℕ → Type*} (μ : (n : ℕ) → PMF (Oracle n))
    (n : ℕ) (O : Oracle n) (k : ℕ) : Oracle k :=
  if h : k = n then h ▸ O else Classical.choose (μ k).support_nonempty

/-- Evaluating `patchOracle μ n O` at index `n` recovers `O`. -/
@[simp, scoped grind =]
theorem patchOracle_self {Oracle : ℕ → Type*} (μ : (n : ℕ) → PMF (Oracle n))
    (n : ℕ) (O : Oracle n) : patchOracle μ n O n = O := by
  simp [patchOracle]

/-- At indices `k ≠ n`, `patchOracle μ n O k` evaluates to the fixed support witness
`Classical.choose (μ k).support_nonempty`. -/
theorem patchOracle_of_ne {Oracle : ℕ → Type*} (μ : (n : ℕ) → PMF (Oracle n))
    (n : ℕ) (O : Oracle n) {k : ℕ} (hk : k ≠ n) :
    patchOracle μ n O k = Classical.choose (μ k).support_nonempty := by
  simp [patchOracle, hk]

/-- Average a **slice-local** asymptotic oracle primitive `P` over a family of single-slice oracle
distributions `μ : (n : ℕ) → PMF (Oracle n)`.

At each security parameter `n`, only slice `O ← μ n` is sampled (since `PMF` is countably supported
and cannot hold an uncountable product `∏ k, μ k`). Requiring `_hloc : P.SliceLocal` ensures that
the off-slice coordinates filled by `patchOracle` are irrelevant (see `avg_game1_eq` and
`avg_game2_eq`). -/
noncomputable abbrev avg {Oracle : ℕ → Type*} (P : AsymptoticOraclePrimitive Oracle)
    (_hloc : P.SliceLocal) :
    AsymptoticOraclePrimitive (fun n => PMF (Oracle n)) where
  Impl := P.Impl
  Adv := P.Adv
  Valid μ f := ∀ O : (n : ℕ) → Oracle n, (∀ n, O n ∈ (μ n).support) → P.Valid O f
  Admissible := P.Admissible
  game1 μ f A n := (μ n).bind fun O => P.game1 (patchOracle μ n O) f A n
  game2 μ f A n := (μ n).bind fun O => P.game2 (patchOracle μ n O) f A n

/-- For a slice-local primitive `P`, `(P.avg hloc).game1 μ f A n` agrees with binding `O ← μ n`
into `P.game1 (ext O) f A n` for any extension `ext` satisfying `ext O n = O`, proving independence
from the `Classical.choose` off-slice filler in `patchOracle`. -/
theorem avg_game1_eq {Oracle : ℕ → Type*} (P : AsymptoticOraclePrimitive Oracle)
    (hloc : P.SliceLocal) (μ : (n : ℕ) → PMF (Oracle n)) (f : P.Impl) (A : P.Adv) (n : ℕ)
    (ext : Oracle n → (k : ℕ) → Oracle k) (hext : ∀ O, ext O n = O) :
    (P.avg hloc).game1 μ f A n = (μ n).bind fun O => P.game1 (ext O) f A n := by
  change (μ n).bind (fun O => P.game1 (patchOracle μ n O) f A n) = _
  congr 1
  funext O
  exact (hloc _ _ f A n (by rw [patchOracle_self, hext O])).1

/-- For a slice-local primitive `P`, `(P.avg hloc).game2 μ f A n` agrees with binding `O ← μ n`
into `P.game2 (ext O) f A n` for any extension `ext` satisfying `ext O n = O`, proving independence
from the `Classical.choose` off-slice filler in `patchOracle`. -/
theorem avg_game2_eq {Oracle : ℕ → Type*} (P : AsymptoticOraclePrimitive Oracle)
    (hloc : P.SliceLocal) (μ : (n : ℕ) → PMF (Oracle n)) (f : P.Impl) (A : P.Adv) (n : ℕ)
    (ext : Oracle n → (k : ℕ) → Oracle k) (hext : ∀ O, ext O n = O) :
    (P.avg hloc).game2 μ f A n = (μ n).bind fun O => P.game2 (ext O) f A n := by
  change (μ n).bind (fun O => P.game2 (patchOracle μ n O) f A n) = _
  congr 1
  funext O
  exact (hloc _ _ f A n (by rw [patchOracle_self, hext O])).2

end AsymptoticOraclePrimitive

/-- An asymptotic **world-parametric fully black-box (FBB) reduction** over-approximation from `P`
to `Q` (after `[ReingoldTrevisanVadhan2004]`), intended for negative separation proofs rather than
positive computational certificates.

The reduction `reduce : P.Impl → Q.Adv → ℕ → P.Adv` is indexed by the inverse-polynomial advantage
exponent `c : ℕ`: whenever `adv_P w f (reduce f A c)` is negligible, `adv_Q w (construct f) A n`
is eventually strictly below `1 / (n + 1) ^ c`. This captures both fixed-budget reductions and
`poly(n, 1/ε)`-budget reductions (e.g., Goldreich-Levin-style reductions whose budget scales with
`A`'s inverse advantage even when the advantage exponent depends on `w`), alongside arbitrary
polynomial-degree advantage loss (`adv_Q ^ k`), world-dependent losses, and cross-slice
security-parameter reindexing when `P` and `Q` are not slice-local. As in the concrete notion,
`construct` and `reduce` are arbitrary (possibly noncomputable, non-black-box) world-independent
Lean functions, so impossibility results `¬ Nonempty (AsymptoticFullyBlackBoxReduction P Q)` are
strictly stronger than ruling out oracle-machine FBB reductions alone. -/
structure AsymptoticFullyBlackBoxReduction {World : ℕ → Type*}
    (P Q : AsymptoticOraclePrimitive World) where
  /-- World-independent construction turning any valid `P`-implementation into a
  `Q`-implementation (arbitrary Lean function, with no oracle-machine constraint). -/
  construct : P.Impl → Q.Impl
  /-- World-independent security reduction turning any `Q`-adversary and inverse-polynomial
  advantage exponent `c : ℕ` into a `P`-adversary (arbitrary Lean function, with no
  oracle-machine or computability constraint). -/
  reduce : P.Impl → Q.Adv → ℕ → P.Adv
  /-- Construction preserves validity relative to every oracle family. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Reduction preserves admissibility for every advantage exponent `c`. -/
  admissible : ∀ f A c, Q.Admissible A → P.Admissible (reduce f A c)
  /-- Per-exponent security transfer relative to every oracle family `w`: if `reduce f A c` has
  negligible `P`-advantage, then `A`'s `Q`-advantage is eventually strictly below
  `1 / (n + 1) ^ c`. -/
  security : ∀ w f A c, P.Valid w f → Q.Admissible A →
    Negligible (fun n =>
      Game.advantage (P.game1 w f (reduce f A c) n) (P.game2 w f (reduce f A c) n)) →
    ∀ᶠ n in Filter.atTop,
      Game.advantage (Q.game1 w (construct f) A n) (Q.game2 w (construct f) A n) <
        1 / ((n + 1 : ℕ) : ℝ≥0) ^ c

/-- An asymptotic **world-parametric semi-black-box (SBB) reduction** over-approximation from `P`
to `Q` (after `[ReingoldTrevisanVadhan2004]`), intended for separation proofs.

Here `construct : P.Impl → Q.Impl` is an arbitrary world-independent Lean function and `security`
quantifies only over `Q.Admissible` adversaries (weakly black-box / WBB shape), matching RTV04 SBB
only when `World` itself supplies arbitrary breaking oracles hidden from `Q.Impl`. -/
structure AsymptoticSemiBlackBoxReduction {World : ℕ → Type*}
    (P Q : AsymptoticOraclePrimitive World) where
  /-- World-independent construction turning any valid `P`-implementation into a
  `Q`-implementation (arbitrary Lean function, with no oracle-machine constraint). -/
  construct : P.Impl → Q.Impl
  /-- Construction preserves validity relative to every oracle family. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Security of `f` relative to `w` implies security of `construct f` relative to `w` against
  `Q.Admissible` adversaries. -/
  security : ∀ w f, P.Valid w f → P.Secure w f → Q.Secure w (construct f)

/-- An asymptotic **world-parametric relativizing (REL) reduction** over-approximation from `P` to
`Q` (after `[ReingoldTrevisanVadhan2004]`): relative to every oracle family `w`, existence of a
valid secure `P` implies existence of a valid secure `Q` (both construction and security proof may
depend arbitrarily on `w`). Matches RTV04 `REL` only when `Q.Impl` accesses the full oracle in
`World` and `P.Admissible` / `Q.Admissible` match the intended resource model. -/
structure AsymptoticRelativizingReduction {World : ℕ → Type*}
    (P Q : AsymptoticOraclePrimitive World) : Prop where
  /-- Relative to every oracle family `w`, a secure `P` yields a secure `Q`. -/
  exists_secure : ∀ w, (∃ f, P.Valid w f ∧ P.Secure w f) → ∃ g, Q.Valid w g ∧ Q.Secure w g

/-- Every asymptotic fully black-box reduction induces an asymptotic semi-black-box reduction. -/
@[expose] def AsymptoticFullyBlackBoxReduction.toSemiBlackBox {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World}
    (R : AsymptoticFullyBlackBoxReduction P Q) : AsymptoticSemiBlackBoxReduction P Q where
  construct := R.construct
  valid := R.valid
  security w f hf hsec A hA := by
    refine negligible_iff_eventually_lt_inv_pow.mpr fun k => ?_
    filter_upwards [R.security w f A k hf hA (hsec (R.reduce f A k) (R.admissible f A k hA)),
      Filter.eventually_ge_atTop 1] with n hn hn1
    exact hn.trans_le (one_div_le_one_div_of_le (pow_pos (by exact_mod_cast hn1) k)
      (pow_le_pow_left (Nat.cast_le.mpr (Nat.le_succ n)) k))

/-- Every asymptotic semi-black-box reduction induces an asymptotic relativizing reduction. -/
theorem AsymptoticSemiBlackBoxReduction.toRelativizing {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World}
    (R : AsymptoticSemiBlackBoxReduction P Q) : AsymptoticRelativizingReduction P Q :=
  ⟨fun w ⟨f, hf, hsec⟩ => ⟨R.construct f, R.valid w f hf, R.security w f hf hsec⟩⟩

/-- Every asymptotic fully black-box reduction induces an asymptotic relativizing reduction. -/
theorem AsymptoticFullyBlackBoxReduction.toRelativizing {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World}
    (R : AsymptoticFullyBlackBoxReduction P Q) : AsymptoticRelativizingReduction P Q :=
  R.toSemiBlackBox.toRelativizing

/-- **Master Asymptotic Oracle Separation Refutation Theorem (Relativizing)**: a separating oracle
family `w` where `P` has a valid secure implementation while every valid `Q`-implementation is
broken refutes every asymptotic relativizing reduction from `P` to `Q`. -/
theorem not_asymptoticRelativizingReduction_of_separating_oracle {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World} (w : (n : ℕ) → World n) (f : P.Impl)
    (hf : P.Valid w f) (hsec : P.Secure w f) (hbreak : ∀ g, Q.Valid w g → Q.Broken w g) :
    ¬ AsymptoticRelativizingReduction P Q := by
  intro R
  obtain ⟨g, hg, hgsec⟩ := R.exists_secure w ⟨f, hf, hsec⟩
  obtain ⟨A, hA, hnot⟩ := hbreak g hg
  exact hnot (hgsec A hA)

/-- Reverse-Markov support witness: whenever an event `S` has probability strictly exceeding `c > 0`
under `ν`, some supported realization `x ∈ ν.support ∩ S` keeps the success probability of `gb x`
within `(1 / c)` times the `ν`-averaged success probability of `gb`. -/
private theorem exists_support_le_div_of_lt_measure {α : Type*} (ν : PMF α) (S : Set α)
    (gb : α → Game) {c : ℝ≥0} (hc : 0 < c) (hS : (c : ℝ≥0∞) < ν.toOuterMeasure S) :
    ∃ x ∈ ν.support, x ∈ S ∧
      Game.succProbability (gb x) ≤ (1 / c) * Game.succProbability (ν.bind gb) := by
  set E : ℝ≥0 := Game.succProbability (ν.bind gb)
  have hS_supp : ν.toOuterMeasure S = ν.toOuterMeasure (ν.support ∩ S) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ ν.support
    · by_cases hxS : x ∈ S <;> simp [hx, hxS]
    · simp [(PMF.apply_eq_zero_iff ν x).mpr hx]
  rcases eq_or_ne E 0 with hE0 | hE0
  · have hne : (ν.support ∩ S).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact not_lt_of_ge (by simp [hS_supp, h] : ν.toOuterMeasure S ≤ c) hS
    obtain ⟨x, hx_supp, hxS⟩ := hne
    have hzero : (ν.bind gb) true = 0 := by
      rw [← Game.coe_succProbability_ennreal]
      exact congrArg _ hE0
    rw [PMF.bind_apply, tsum_eq_zero_iff] at hzero
    have hgx : gb x true = 0 :=
      (mul_eq_zero.mp (hzero x)).resolve_left ((PMF.mem_support_iff _ _).mp hx_supp)
    exact ⟨x, hx_supp, hxS, by simp [Game.succProbability, hgx]⟩
  · let T : Set α := {x | (((1 / c) * E : ℝ≥0) : ℝ≥0∞) ≤ gb x true}
    have hmarkov := Probability.PMF.mul_toOuterMeasure_le_tsum ν (fun x => gb x true)
      (((1 / c) * E : ℝ≥0) : ℝ≥0∞)
    rw [← PMF.bind_apply, ← Game.coe_succProbability_ennreal] at hmarkov
    have hmul : (E : ℝ≥0∞) * ν.toOuterMeasure T ≤ (E : ℝ≥0∞) * (c : ℝ≥0∞) := by
      have hcancel : (c : ℝ≥0∞) * (((1 / c) * E : ℝ≥0) : ℝ≥0∞) = (E : ℝ≥0∞) := by
        rw [← ENNReal.coe_mul, ← mul_assoc, mul_one_div_cancel hc.ne', one_mul]
      calc (E : ℝ≥0∞) * ν.toOuterMeasure T
          = (c : ℝ≥0∞) * ((((1 / c) * E : ℝ≥0) : ℝ≥0∞) * ν.toOuterMeasure T) := by
              rw [← mul_assoc, hcancel]
        _ ≤ (c : ℝ≥0∞) * (E : ℝ≥0∞) := mul_le_mul_right hmarkov _
        _ = (E : ℝ≥0∞) * (c : ℝ≥0∞) := mul_comm _ _
    have hT_le : ν.toOuterMeasure T ≤ (c : ℝ≥0∞) :=
      (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hE0) ENNReal.coe_ne_top).mp hmul
    have hnot_sub : ¬ (ν.support ∩ S ⊆ T) := fun hsub =>
      not_lt_of_ge ((hS_supp.trans_le (ν.toOuterMeasure.mono hsub)).trans hT_le) hS
    obtain ⟨x, ⟨hx_supp, hxS⟩, hxT⟩ := Set.not_subset.mp hnot_sub
    have hlt : gb x true < (((1 / c) * E : ℝ≥0) : ℝ≥0∞) := lt_of_not_ge hxT
    rw [← Game.coe_succProbability_ennreal, ENNReal.coe_lt_coe] at hlt
    exact ⟨x, hx_supp, hxS, hlt.le⟩

/-- Reverse Markov lower bound for `[0, 1]`-bounded games: if `t ≤ E[ga]`, then the event
`{x | t / 2 ≤ succProbability (ga x)}` has probability at least `t / 2`. -/
private theorem half_le_toOuterMeasure_ge_half {α : Type*} (ν : PMF α) (ga : α → Game) {t : ℝ≥0}
    (hta : t ≤ Game.succProbability (ν.bind ga)) :
    ((t / 2 : ℝ≥0) : ℝ≥0∞) ≤ ν.toOuterMeasure {x | t / 2 ≤ Game.succProbability (ga x)} := by
  refine (ENNReal.add_le_add_iff_left (a := ((t / 2 : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top).mp ?_
  have hle : (ν.bind ga) true ≤
      ((t / 2 : ℝ≥0) : ℝ≥0∞) + ν.toOuterMeasure {x | t / 2 ≤ Game.succProbability (ga x)} := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply,
      ← Probability.PMF.tsum_mul_const ν ((t / 2 : ℝ≥0) : ℝ≥0∞), ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : t / 2 ≤ Game.succProbability (ga x)
    · rw [Set.indicator_of_mem hx]
      exact (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)).trans le_add_self
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact mul_le_mul_right ((Game.coe_succProbability_ennreal _).symm ▸
        ENNReal.coe_le_coe.mpr (le_of_not_ge hx)) _
  exact ((ENNReal.coe_add _ _).symm.trans (congrArg _ (add_halves t))).trans_le
    (((Game.coe_succProbability_ennreal _).symm ▸ ENNReal.coe_le_coe.mpr hta).trans hle)

/-- Advantage of an averaged one-sided asymptotic primitive equals `Game.succProbability` of
`game1`. -/
private theorem avg_advantage_of_game2 {Oracle : ℕ → Type*} (P : AsymptoticOraclePrimitive Oracle)
    (hloc : P.SliceLocal) (hP2 : ∀ w f B n, P.game2 w f B n = PMF.pure false)
    (μ : (n : ℕ) → PMF (Oracle n)) (f : P.Impl) (A : P.Adv) (n : ℕ) :
    Game.advantage ((P.avg hloc).game1 μ f A n) ((P.avg hloc).game2 μ f A n) =
      Game.succProbability ((P.avg hloc).game1 μ f A n) := by
  change Game.advantage _
    ((μ n).bind fun O => P.game2 (AsymptoticOraclePrimitive.patchOracle μ n O) f A n) = _
  have h2 : (fun O => P.game2 (AsymptoticOraclePrimitive.patchOracle μ n O) f A n) =
      fun _ => PMF.pure false := funext fun _ => hP2 _ f A n
  rw [h2, PMF.bind_const, Game.advantage_pure_false]

open AsymptoticOraclePrimitive in
/-- Security transfer proof for `AsymptoticFullyBlackBoxReduction.toAvgOfOneSided`. -/
private theorem toAvgOfOneSided_security {Oracle : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive Oracle} (hP_loc : P.SliceLocal) (hQ_loc : Q.SliceLocal)
    (hP2 : ∀ w f B n, P.game2 w f B n = PMF.pure false)
    (hQ2 : ∀ w g A n, Q.game2 w g A n = PMF.pure false)
    (R : AsymptoticFullyBlackBoxReduction P Q) (μ : (n : ℕ) → PMF (Oracle n)) (f : P.Impl)
    (A : Q.Adv) (c : ℕ) (hf : (P.avg hP_loc).Valid μ f) (hA : Q.Admissible A)
    (hPneg : Negligible (fun n => Game.advantage ((P.avg hP_loc).game1 μ f (R.reduce f A (c + 1)) n)
      ((P.avg hP_loc).game2 μ f (R.reduce f A (c + 1)) n))) :
    ∀ᶠ n in Filter.atTop,
      Game.advantage ((Q.avg hQ_loc).game1 μ (R.construct f) A n)
        ((Q.avg hQ_loc).game2 μ (R.construct f) A n) < 1 / ((n + 1 : ℕ) : ℝ≥0) ^ c := by
  by_contra hQnot
  let g := R.construct f
  let B := R.reduce f A (c + 1)
  let q n := Game.succProbability ((Q.avg hQ_loc).game1 μ g A n)
  let t : ℕ → ℝ≥0 := fun n => 1 / ((n + 1 : ℕ) : ℝ≥0) ^ c
  have ht (n : ℕ) : 0 < t n := div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) c)
  have hp_neg : Negligible (fun n => Game.succProbability ((P.avg hP_loc).game1 μ f B n)) :=
    hPneg.congr fun n => avg_advantage_of_game2 P hP_loc hP2 μ f B n
  have hinf : ∀ m, ∃ n ≥ m, t n ≤ q n := by
    simp only [Filter.eventually_atTop, not_exists, not_forall, not_lt] at hQnot
    intro m
    obtain ⟨n, hn, hle⟩ := hQnot m
    exact ⟨n, hn, by rwa [avg_advantage_of_game2 Q hQ_loc hQ2 μ g A n] at hle⟩
  have hex (n : ℕ) : ∃ O ∈ (μ n).support,
      (t n ≤ q n → t n / 2 ≤ Game.succProbability (Q.game1 (patchOracle μ n O) g A n)) ∧
      Game.succProbability (P.game1 (patchOracle μ n O) f B n) ≤
        (4 / t n) * Game.succProbability ((P.avg hP_loc).game1 μ f B n) := by
    by_cases h : t n ≤ q n
    · obtain ⟨O, hO, hOS, hp⟩ := exists_support_le_div_of_lt_measure (μ n) _ _
        (div_pos (ht n) (by norm_num))
        ((ENNReal.coe_lt_coe.mpr (div_lt_div_of_pos_left (ht n) (by norm_num)
          (by norm_num : (2 : ℝ≥0) < 4))).trans_le (half_le_toOuterMeasure_ge_half (μ n) _ h))
      exact ⟨O, hO, fun _ => hOS, one_div_div (t n) 4 ▸ hp⟩
    · obtain ⟨O, hO, _, hp⟩ := exists_support_le_div_of_lt_measure (c := t n / 4) (μ n) Set.univ _
        (div_pos (ht n) (by norm_num)) (by
          rw [PMF.toOuterMeasure_apply, Set.indicator_univ, (μ n).tsum_coe, ENNReal.coe_lt_one_iff]
          exact (div_le_div_of_nonneg_right (div_le_one_of_le₀
            (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.succ_pos n))) zero_le) (by norm_num)).trans_lt
            (by norm_num))
      exact ⟨O, hO, fun h' => absurd h' h, one_div_div (t n) 4 ▸ hp⟩
  let w : (n : ℕ) → Oracle n := fun n => Classical.choose (hex n)
  have hw_spec (n : ℕ) := Classical.choose_spec (hex n)
  have hpoly : PolynomiallyBounded (fun n => 4 * (n + 1) ^ c) :=
    (PolynomiallyBounded.const 4).mul ((PolynomiallyBounded.id.add (.const 1)).pow c)
  have hP_w : Negligible (fun n => Game.advantage (P.game1 w f B n) (P.game2 w f B n)) := by
    refine negligible_of_le (hp_neg.polynomiallyBounded_mul hpoly) fun n => ?_
    rw [hP2, Game.advantage_pure_false,
      (hP_loc w (patchOracle μ n (w n)) f B n (by rw [patchOracle_self])).1]
    refine (hw_spec n).2.2.trans_eq ?_
    simp only [t, div_div_eq_mul_div, div_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (R.security w f A (c + 1) (hf w fun n => (hw_spec n).1) hA hP_w)
  obtain ⟨n, hn, htn_le⟩ := hinf (max m 1)
  have hq_lo : t n / 2 ≤ Game.advantage (Q.game1 w g A n) (Q.game2 w g A n) := by
    rw [hQ2, Game.advantage_pure_false,
      (hQ_loc w (patchOracle μ n (w n)) g A n (by rw [patchOracle_self])).1]
    exact (hw_spec n).2.1 htn_le
  have h2le : (2 : ℝ≥0) ≤ ((n + 1 : ℕ) : ℝ≥0) := by
    have hn1 : 1 ≤ n := (le_max_right m 1).trans hn
    exact_mod_cast Nat.succ_le_succ hn1
  have hstep : 1 / ((n + 1 : ℕ) : ℝ≥0) ^ (c + 1) ≤ t n / 2 := by
    simp only [t, div_div, pow_succ]
    rw [mul_comm (((n + 1 : ℕ) : ℝ≥0) ^ c) 2, mul_comm (((n + 1 : ℕ) : ℝ≥0) ^ c)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_right h2le zero_le)
  exact not_lt_of_ge (hstep.trans hq_lo) (hm n ((le_max_left m 1).trans hn))

/-- Lifting any single-oracle asymptotic fully black-box reduction between slice-local one-sided
primitives to their single-slice oracle-distribution averages `P.avg hP_loc` and `Q.avg hQ_loc`
via a per-parameter Markov coupling (mapping advantage exponent `c` to `c + 1`). -/
@[expose] def AsymptoticFullyBlackBoxReduction.toAvgOfOneSided {Oracle : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive Oracle}
    (hP_loc : P.SliceLocal) (hQ_loc : Q.SliceLocal)
    (hP2 : ∀ w f B n, P.game2 w f B n = PMF.pure false)
    (hQ2 : ∀ w g A n, Q.game2 w g A n = PMF.pure false)
    (R : AsymptoticFullyBlackBoxReduction P Q) :
    AsymptoticFullyBlackBoxReduction (P.avg hP_loc) (Q.avg hQ_loc) where
  construct := R.construct
  reduce f A c := R.reduce f A (c + 1)
  valid μ f hf O hO := R.valid O f (hf O hO)
  admissible f A c hA := R.admissible f A (c + 1) hA
  security μ f A c hf hA hPneg := by
    exact toAvgOfOneSided_security hP_loc hQ_loc hP2 hQ2 R μ f A c hf hA hPneg

/-- **Master Asymptotic Oracle-Distribution Refutation Theorem (Single-Slice Single-Oracle FBB)**:
an oracle distribution family `μ` relative to which slice-local one-sided `P.avg hP_loc` has a
valid secure implementation while every valid `(Q.avg hQ_loc)`-implementation is broken refutes
every single-oracle world-parametric asymptotic fully black-box reduction from `P` to `Q`
(including reductions with arbitrary polynomial-degree advantage loss, `c`-indexed
`poly(n, 1/ε)`-budget reductions, and world-dependent losses). Because `P.SliceLocal` and
`Q.SliceLocal` require experiments at parameter `n` to read only slice `w n`, cross-slice
`f_{m(n)}` or multi-length oracle access (such as `Q_shift` below) is excluded; only index-shifting
inside `Negligible → Negligible` across independent slices is permitted. -/
theorem not_asymptoticFullyBlackBoxReduction_of_separating_distribution {Oracle : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive Oracle}
    (hP_loc : P.SliceLocal) (hQ_loc : Q.SliceLocal)
    (hP2 : ∀ w f B n, P.game2 w f B n = PMF.pure false)
    (hQ2 : ∀ w g A n, Q.game2 w g A n = PMF.pure false)
    (μ : (n : ℕ) → PMF (Oracle n)) (f : P.Impl)
    (hf : (P.avg hP_loc).Valid μ f) (hsec : (P.avg hP_loc).Secure μ f)
    (hbreak : ∀ g, (Q.avg hQ_loc).Valid μ g → (Q.avg hQ_loc).Broken μ g) :
    ¬ Nonempty (AsymptoticFullyBlackBoxReduction P Q) :=
  fun ⟨R⟩ => not_asymptoticRelativizingReduction_of_separating_oracle
    (World := fun n => PMF (Oracle n)) (P := P.avg hP_loc) (Q := Q.avg hQ_loc)
    μ f hf hsec hbreak (R.toAvgOfOneSided hP_loc hQ_loc hP2 hQ2).toRelativizing

/-! ### Private Checked Positive, Negative, and Boundary Witnesses -/

/-- **Positive Slice-Local `avg` Witness**: for a slice-local `Bool` primitive, `avg` under
`PMF.uniformOfFintype Bool` yields success probability `1 / 2` independently of off-slice values
via `avg_game1_eq` and `avg_game2_eq`. -/
private example (n : ℕ) :
    let P : AsymptoticOraclePrimitive (fun _ => Bool) :=
      AsymptoticOraclePrimitive.oneSided Unit Unit (fun _ _ => True) (fun _ => True)
        (fun w _ _ k => PMF.pure (w k))
    have hloc : P.SliceLocal := fun _ _ _ _ _ h =>
      ⟨by simp [P, AsymptoticOraclePrimitive.oneSided, h], rfl⟩
    let μ : (k : ℕ) → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    Game.advantage ((P.avg hloc).game1 μ () () n) ((P.avg hloc).game2 μ () () n) = 1 / 2 := by
  intro P hloc μ
  have h1 := P.avg_game1_eq hloc μ () () n (fun b _ => b) (fun _ => rfl)
  have h2 := P.avg_game2_eq hloc μ () () n (fun b _ => b) (fun _ => rfl)
  rw [h1, h2]
  change Game.advantage ((PMF.uniformOfFintype Bool).bind PMF.pure)
      ((PMF.uniformOfFintype Bool).bind fun _ => PMF.pure false) = 1 / 2
  rw [PMF.bind_pure, PMF.bind_const, Game.advantage_pure_false, Game.succProbability]
  simp [PMF.uniformOfFintype_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

/-- **Negative `SliceLocal` Witness (Shifted Oracle)**: a primitive reading `w (n + 1)` fails
`SliceLocal` (so `avg` cannot be applied), and patching via `patchOracle` ignores the weights of
`μ (n + 1)` and collapses the success probability to `0` or `1` rather than `1 / 2`. -/
private example (n : ℕ) :
    let P : AsymptoticOraclePrimitive (fun _ => Bool) :=
      AsymptoticOraclePrimitive.oneSided Unit Unit (fun _ _ => True) (fun _ => True)
        (fun w _ _ k => PMF.pure (w (k + 1)))
    let μ : (k : ℕ) → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    ¬ P.SliceLocal ∧
    Game.succProbability ((μ n).bind fun O =>
      P.game1 (AsymptoticOraclePrimitive.patchOracle μ n O) () () n) ≠ 1 / 2 := by
  intro P μ
  refine ⟨fun hloc => ?_, ?_⟩
  · have heq := (hloc (fun _ => false) (fun k => decide (k = 1)) () () 0 rfl).1
    have htrue := congrArg (fun g : Game => g true) heq
    simp [P, AsymptoticOraclePrimitive.oneSided] at htrue
  · have hpatch : (fun O : Bool =>
        P.game1 (AsymptoticOraclePrimitive.patchOracle μ n O) () () n) =
        fun _ => PMF.pure (Classical.choose (μ (n + 1)).support_nonempty) := by
      funext O
      change PMF.pure (AsymptoticOraclePrimitive.patchOracle μ n O (n + 1)) = _
      rw [AsymptoticOraclePrimitive.patchOracle_of_ne μ n O (Nat.succ_ne_self n)]
    rw [hpatch, PMF.bind_const, Game.succProbability]
    cases Classical.choose (μ (n + 1)).support_nonempty <;> simp

/-- Every negligible sequence eventually lies strictly below `1 / (n + 1) ^ c` for any `c : ℕ`. -/
private theorem negligible_eventually_lt_inv_succ_pow {ε : ℕ → ℝ≥0} (hε : Negligible ε) (c : ℕ) :
    ∀ᶠ n in Filter.atTop, ε n < 1 / ((n + 1 : ℕ) : ℝ≥0) ^ c := by
  have hpoly : PolynomiallyBounded (fun n => (n + 1) ^ c) :=
    (PolynomiallyBounded.id.add (.const 1)).pow c
  filter_upwards [((hε.polynomiallyBounded_mul hpoly) 0).eventually_lt_const zero_lt_one] with n hn
  simp only [pow_zero, one_mul, Nat.cast_pow] at hn
  exact (lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) c)).mpr (by rwa [mul_comm])

/-- **Positive Non-Affine / Reindexed FBB Witnesses**: `AsymptoticFullyBlackBoxReduction` admits
both 1-bit security-parameter shifting (`m(n) = n + 1`, though `Q_shift` fails `SliceLocal` above)
and quadratic advantage loss (`adv_P = adv_Q ^ 2`). -/
private example :
    let P_shift : AsymptoticOraclePrimitive (fun _ => Bool) :=
      AsymptoticOraclePrimitive.oneSided Unit Unit (fun _ _ => True) (fun _ => True)
        (fun w _ _ n => PMF.pure (w n))
    let Q_shift : AsymptoticOraclePrimitive (fun _ => Bool) :=
      AsymptoticOraclePrimitive.oneSided Unit Unit (fun _ _ => True) (fun _ => True)
        (fun w _ _ n => PMF.pure (w (n + 1)))
    let P_quad : AsymptoticOraclePrimitive (fun _ => Game) :=
      AsymptoticOraclePrimitive.oneSided Unit Unit (fun _ _ => True) (fun _ => True)
        (fun w _ _ n => (w n).bind fun b₁ => (w n).map fun b₂ => b₁ && b₂)
    let Q_quad : AsymptoticOraclePrimitive (fun _ => Game) :=
      AsymptoticOraclePrimitive.oneSided Unit Unit (fun _ _ => True) (fun _ => True)
        (fun w _ _ n => w n)
    Nonempty (AsymptoticFullyBlackBoxReduction P_shift Q_shift) ∧
    Nonempty (AsymptoticFullyBlackBoxReduction P_quad Q_quad) := by
  intro P_shift Q_shift P_quad Q_quad
  refine ⟨⟨⟨id, fun _ _ _ => (), fun _ _ _ => trivial, fun _ _ _ _ => trivial,
      fun _ _ _ c _ _ h => negligible_eventually_lt_inv_succ_pow (h.shift 1) c⟩⟩,
    ⟨⟨id, fun _ _ _ => (), fun _ _ _ => trivial, fun _ _ _ _ => trivial,
      fun w _ _ c _ _ h => negligible_eventually_lt_inv_succ_pow ((h.sqrt).congr fun n => ?_) c⟩⟩⟩
  have hsq : Game.advantage (P_quad.game1 w () () n) (P_quad.game2 w () () n) =
      (Game.advantage (Q_quad.game1 w () () n) (Q_quad.game2 w () () n)) ^ 2 := by
    change Game.advantage ((w n).bind fun b₁ => (w n).map fun b₂ => b₁ && b₂) (PMF.pure false) =
      (Game.advantage (w n) (PMF.pure false)) ^ 2
    rw [Game.advantage_pure_false, Game.advantage_pure_false, ← ENNReal.coe_inj,
      ENNReal.coe_pow, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
      PMF.bind_apply, tsum_bool, sq]
    simp [PMF.map_apply]
  change NNReal.sqrt (Game.advantage (P_quad.game1 w () () n) (P_quad.game2 w () () n)) =
    Game.advantage (Q_quad.game1 w () () n) (Q_quad.game2 w () () n)
  rw [hsq, NNReal.sqrt_sq]

/-- **Negative Affine-Bound Witness**: the quadratic-loss pair `(P_quad, Q_quad)`
(`adv_P = adv_Q ^ 2`) admits no world-uniform affine advantage bound `loss n * adv_P + err n` with
polynomially bounded `loss` and negligible `err`, witnessing that `AsymptoticFullyBlackBoxReduction`
strictly extends the affine same-parameter class. -/
private example :
    let P_quad : AsymptoticOraclePrimitive (fun _ => Game) :=
      AsymptoticOraclePrimitive.oneSided Unit Unit (fun _ _ => True) (fun _ => True)
        (fun w _ _ n => (w n).bind fun b₁ => (w n).map fun b₂ => b₁ && b₂)
    let Q_quad : AsymptoticOraclePrimitive (fun _ => Game) :=
      AsymptoticOraclePrimitive.oneSided Unit Unit (fun _ _ => True) (fun _ => True)
        (fun w _ _ n => w n)
    ¬ ∃ (loss : ℕ → ℕ) (err : ℕ → ℝ≥0), PolynomiallyBounded loss ∧ Negligible err ∧
      ∀ w n, Game.advantage (Q_quad.game1 w () () n) (Q_quad.game2 w () () n) ≤
        loss n * Game.advantage (P_quad.game1 w () () n) (P_quad.game2 w () () n) + err n := by
  intro P_quad Q_quad
  rintro ⟨loss, err, ⟨d, hd⟩, herr, hle⟩
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp hd
  obtain ⟨m₂, hm₂⟩ := (negligible_iff _).mp herr (d + 1) (1 / 4) (by norm_num)
  let n := max (max m₁ m₂) 1
  have hn1 : (1 : ℝ≥0) ≤ (n : ℝ≥0) := Nat.one_le_cast.mpr (le_max_right _ _)
  have hn_pos : (0 : ℝ≥0) < (n : ℝ≥0) := lt_of_lt_of_le zero_lt_one hn1
  let q : ℝ≥0 := 1 / (2 * (n : ℝ≥0) ^ (d + 1))
  have hq_le : q ≤ 1 := div_le_one_of_le₀
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_pow₀ hn1) (by norm_num))) zero_le
  let coin : Game := PMF.ofFintype (fun b : Bool => if b then (q : ℝ≥0∞) else 1 - (q : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr hq_le))
  have hcoin : Game.succProbability coin = q := by simp [coin, Game.succProbability]
  have hbound := hle (fun _ => coin) n
  have hP : Game.advantage (P_quad.game1 (fun _ => coin) () () n)
      (P_quad.game2 (fun _ => coin) () () n) = q ^ 2 := by
    change Game.advantage (coin.bind fun b₁ => coin.map fun b₂ => b₁ && b₂) (PMF.pure false) = _
    rw [Game.advantage_pure_false, ← ENNReal.coe_inj, ENNReal.coe_pow,
      Game.coe_succProbability_ennreal, PMF.bind_apply, tsum_bool, sq, ← hcoin,
      Game.coe_succProbability_ennreal]
    simp [PMF.map_apply]
  have hQ : Game.advantage (Q_quad.game1 (fun _ => coin) () () n)
      (Q_quad.game2 (fun _ => coin) () () n) = q := by
    change Game.advantage coin (PMF.pure false) = q
    rw [Game.advantage_pure_false, hcoin]
  rw [hP, hQ] at hbound
  have hloss : (loss n : ℝ≥0) ≤ (n : ℝ≥0) ^ (d + 1) :=
    (Nat.cast_le.mpr (hm₁ n ((le_max_left _ _).trans (le_max_left _ _)))).trans
      (by simpa only [Nat.cast_pow] using pow_le_pow_right₀ hn1 (Nat.le_succ d))
  have hterm1 : (loss n : ℝ≥0) * q ^ 2 ≤ q / 2 := by
    have hmul : (loss n : ℝ≥0) * q ≤ 1 / 2 := by
      rw [show q = 1 / (2 * (n : ℝ≥0) ^ (d + 1)) from rfl, mul_one_div,
        div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ≥0) < 2)]
      calc (loss n : ℝ≥0) * 2 ≤ (n : ℝ≥0) ^ (d + 1) * 2 :=
            mul_le_mul_of_nonneg_right hloss zero_le
        _ = 1 * (2 * (n : ℝ≥0) ^ (d + 1)) := by ring
    calc (loss n : ℝ≥0) * q ^ 2 = ((loss n : ℝ≥0) * q) * q := by ring
      _ ≤ (1 / 2) * q := mul_le_mul_of_nonneg_right hmul zero_le
      _ = q / 2 := by ring
  have hterm2 : err n < q / 2 := by
    have herrn : (n : ℝ≥0) ^ (d + 1) * err n < 1 / 4 :=
      hm₂ n ((le_max_right _ _).trans (le_max_left _ _))
    rw [show q / 2 = 1 / (4 * (n : ℝ≥0) ^ (d + 1)) by
        dsimp only [q]
        ring,
      lt_div_iff₀ (by positivity)]
    calc err n * (4 * (n : ℝ≥0) ^ (d + 1)) = 4 * ((n : ℝ≥0) ^ (d + 1) * err n) := by ring
      _ < 4 * (1 / 4) := mul_lt_mul_of_pos_left herrn (by norm_num)
      _ = 1 := by norm_num
  have hlt : (loss n : ℝ≥0) * q ^ 2 + err n < q :=
    (add_lt_add_of_le_of_lt hterm1 hterm2).trans_eq (add_halves q)
  exact not_lt_of_ge hbound hlt

/-- **Boundary Witness (Concrete `RelativizingReduction` `(b, ε)`-Dependence & Noncomputable
`reduce`)**: (1) `RelativizingReduction` holds with a budget-dependent implementation `g = b + 1`
even when no single `g` is `(b, 0)`-secure for all `b`; (2) `FullyBlackBoxReduction` accepts an
arbitrary noncomputable classical Lean function `reduce`. -/
private example :
    let P_rel : OraclePrimitive Unit :=
      OraclePrimitive.oneSided Unit Unit ℕ (fun _ _ => True) (fun _ _ => True)
        (fun _ _ _ => PMF.pure false)
    let Q_rel : OraclePrimitive Unit :=
      OraclePrimitive.oneSided ℕ ℕ ℕ (fun _ _ => True) (fun b a => a ≤ b)
        (fun _ g a => PMF.pure (decide (g ≤ a)))
    let P_nc : OraclePrimitive Bool :=
      OraclePrimitive.oneSided Unit Bool Unit (fun _ _ => True) (fun _ _ => True)
        (fun w _ b => PMF.pure (w == b))
    let Q_nc : OraclePrimitive Bool :=
      OraclePrimitive.oneSided Unit (ℕ → Bool) Unit (fun _ _ => True) (fun _ _ => True)
        (fun w _ f => PMF.pure (w == @decide (∃ k, f k = true) (Classical.propDecidable _)))
    RelativizingReduction P_rel Q_rel id (fun _ x => x) ∧
    (¬ ∃ g : Q_rel.Impl, ∀ b, Q_rel.SecureAt () g b 0) ∧
    Nonempty (FullyBlackBoxReduction P_nc Q_nc id (fun _ x => x)) := by
  intro P_rel Q_rel P_nc Q_nc
  refine ⟨⟨fun _ (b : ℕ) _ _ => ⟨(b + 1 : ℕ), trivial, fun (a : ℕ) (ha : a ≤ b) => ?_⟩⟩, ?_,
    ⟨⟨id, fun _ f => @decide (∃ k, f k = true) (Classical.propDecidable _),
      fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ h => h,
      fun _ _ _ _ _ _ => le_rfl⟩⟩⟩
  · have hnot : ¬ b + 1 ≤ a := by omega
    change Game.advantage (PMF.pure (decide (b + 1 ≤ a))) (PMF.pure false) ≤ _
    simp [hnot]
  · rintro ⟨(g : ℕ), hg⟩
    have hle := hg g g le_rfl
    change Game.advantage (PMF.pure (decide (g ≤ g))) (PMF.pure false) ≤ 0 at hle
    simp [Game.succProbability] at hle

/-- **Positive `c`-Indexed vs. Negative Unindexed (`c`-Independent) FBB Witness**: on the
slice-local one-sided pair `(P, Q)` where `P` checks `n ^ w n ≤ B n` (for polynomially bounded
`B`) and `Q` succeeds with probability `1 / (n + 1) ^ w n`, a `c`-indexed
`AsymptoticFullyBlackBoxReduction` exists via `reduce _ _ c n := (n + 1) ^ c` (capturing
`poly(n, 1/ε)`-budget reductions), whereas no single `c`-independent `B` preserves negligibility
across all worlds `w`. -/
private example :
    let coin (n k : ℕ) : Game :=
      let p : ℝ≥0 := 1 / ((n + 1 : ℕ) : ℝ≥0) ^ k
      PMF.ofFintype (fun b : Bool => if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        exact add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr
          (div_le_one_of_le₀ (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.succ_pos n))) zero_le)))
    let P : AsymptoticOraclePrimitive (fun _ => ℕ) :=
      AsymptoticOraclePrimitive.oneSided Unit (ℕ → ℕ) (fun _ _ => True) PolynomiallyBounded
        (fun w _ B n => PMF.pure (decide (n ^ w n ≤ B n)))
    let Q : AsymptoticOraclePrimitive (fun _ => ℕ) :=
      AsymptoticOraclePrimitive.oneSided Unit Unit (fun _ _ => True) (fun _ => True)
        (fun w _ _ n => coin n (w n))
    P.SliceLocal ∧ Q.SliceLocal ∧ Nonempty (AsymptoticFullyBlackBoxReduction P Q) ∧
    ¬ ∃ B : P.Adv, P.Admissible B ∧ ∀ w : (n : ℕ) → ℕ,
      Negligible (fun n => Game.advantage (P.game1 w () B n) (P.game2 w () B n)) →
      Negligible (fun n => Game.advantage (Q.game1 w () () n) (Q.game2 w () () n)) := by
  intro coin P Q
  have hQadv (w : (n : ℕ) → ℕ) (n : ℕ) :
      Game.advantage (Q.game1 w () () n) (Q.game2 w () () n) =
        1 / ((n + 1 : ℕ) : ℝ≥0) ^ w n := by
    change Game.advantage (coin n (w n)) (PMF.pure false) = _
    simp only [coin, Game.advantage_pure_false, Game.succProbability, PMF.ofFintype_apply,
      ↓reduceIte, ENNReal.toNNReal_coe]
  refine ⟨fun _ _ _ _ _ h => ⟨by simp [P, AsymptoticOraclePrimitive.oneSided, h], rfl⟩,
    fun _ _ _ _ _ h => ⟨by simp [Q, AsymptoticOraclePrimitive.oneSided, h], rfl⟩,
    ⟨⟨fun _ => (), fun _ _ c n => (n + 1) ^ c, fun _ _ _ => trivial,
      fun _ _ c _ => (PolynomiallyBounded.id.add (.const 1)).pow c,
      fun w () () c _ _ hPneg => ?_⟩⟩,
    ?_⟩
  · obtain ⟨m, hm⟩ := (negligible_iff _).mp hPneg 0 1 zero_lt_one
    refine Filter.eventually_atTop.mpr ⟨max m 1, fun n hn => ?_⟩
    have hlt := hm n ((le_max_left m 1).trans hn)
    have hnot : ¬ n ^ w n ≤ (n + 1) ^ c := fun hle => by
      have : Game.advantage (P.game1 w () (fun n => (n + 1) ^ c) n)
          (P.game2 w () (fun n => (n + 1) ^ c) n) = 1 := by
        change Game.advantage (PMF.pure (decide (n ^ w n ≤ (n + 1) ^ c))) (PMF.pure false) = 1
        simp [hle, Game.succProbability]
      simp only [pow_zero, one_mul, this] at hlt
      exact lt_irrefl _ hlt
    have hgt : c < w n := by
      by_contra hle
      exact hnot ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_not_lt hle)))
    have h1 : (1 : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by
      have hn1 : 1 ≤ n := (le_max_right m 1).trans hn
      exact_mod_cast Nat.succ_lt_succ (Nat.pos_of_ne_zero (by omega))
    rw [hQadv]
    exact one_div_lt_one_div_of_lt (pow_pos (zero_lt_one.trans h1) c) (pow_lt_pow_right₀ h1 hgt)
  · rintro ⟨B, ⟨d, hd⟩, hsec⟩
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hd
    have hPneg : Negligible (fun n => Game.advantage (P.game1 (fun _ => d + 1) () B n)
        (P.game2 (fun _ => d + 1) () B n)) :=
      (negligible_iff _).mpr fun k ε hε => ⟨max m 2, fun n hn => by
        have hBn : B n ≤ n ^ d := hm n ((le_max_left m 2).trans hn)
        have hn2 : 2 ≤ n := (le_max_right m 2).trans hn
        have hnot : ¬ n ^ (d + 1) ≤ B n := by
          have : n ^ d < n ^ (d + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self d)
          omega
        change (n : ℝ≥0) ^ k * Game.advantage (PMF.pure (decide (n ^ (d + 1) ≤ B n)))
          (PMF.pure false) < ε
        simp [hnot, hε]⟩
    exact Cslib.PolynomiallyBounded.not_negligible_inv
      ((PolynomiallyBounded.id.add (.const 1)).pow (d + 1))
      (Filter.Eventually.of_forall fun n => Nat.pow_pos (Nat.succ_pos n)).frequently
      ((hsec (fun _ => d + 1) hPneg).congr fun n => by
        rw [hQadv, one_div, Nat.cast_pow])

end Cslib.Crypto.BlackBoxSeparation
