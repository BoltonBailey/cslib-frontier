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
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Black-Box Reduction Taxonomy (`ReingoldTrevisanVadhan2004`)

This module provides the Reingold–Trevisan–Vadhan (`[ReingoldTrevisanVadhan2004]`) taxonomy of
black-box reductions:

* Concrete and asymptotic oracle-relativized cryptographic primitives (`OraclePrimitive`,
  `AsymptoticOraclePrimitive`), their one-sided constructors (`oneSided`), and their
  oracle-distribution averages (`avg`).
* Concrete and asymptotic fully black-box (`FullyBlackBoxReduction`,
  `AsymptoticFullyBlackBoxReduction`), semi-black-box (`SemiBlackBoxReduction`,
  `AsymptoticSemiBlackBoxReduction`), and relativizing reductions (`RelativizingReduction`,
  `AsymptoticRelativizingReduction`), together with the forward inclusion hierarchy
  `FBB → SBB → REL` and single-oracle-to-distribution lifting (`toAvgOfOneSided`).
* Master oracle-separation refutation theorems (`not_relativizingReduction_of_separating_oracle`,
  `not_asymptoticRelativizingReduction_of_separating_oracle`,
  `not_asymptoticFullyBlackBoxReduction_of_separating_distribution`).

## Main definitions

* `Cslib.Crypto.BlackBoxSeparation.OraclePrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.OraclePrimitive.oneSided`,
  `Cslib.Crypto.BlackBoxSeparation.OraclePrimitive.avg`: concrete oracle-relativized primitives and
  their oracle-distribution average.
* `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.SemiBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.RelativizingReduction`: concrete RTV reduction hierarchy.
* `Cslib.Crypto.BlackBoxSeparation.AsymptoticOraclePrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticFullyBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticSemiBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticRelativizingReduction`: asymptotic (`Negligible`) RTV
  reduction hierarchy.

## Main results

* `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction.toSemiBlackBox`,
  `Cslib.Crypto.BlackBoxSeparation.SemiBlackBoxReduction.toRelativizing`,
  `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction.toRelativizing`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticFullyBlackBoxReduction.toSemiBlackBox`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticSemiBlackBoxReduction.toRelativizing`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticFullyBlackBoxReduction.toRelativizing`: concrete and
  asymptotic RTV hierarchy inclusions.
* `Cslib.Crypto.BlackBoxSeparation.not_relativizingReduction_of_separating_oracle`,
  `Cslib.Crypto.BlackBoxSeparation.not_asymptoticRelativizingReduction_of_separating_oracle`,
  `Cslib.Crypto.BlackBoxSeparation.not_asymptoticFullyBlackBoxReduction_of_separating_distribution`:
  master oracle-separation refutation theorems.

## References

Citations use bibliographic metadata only (`references.bib`); paywalled proceedings text was not
locally inspected and no paper-internal numbering is claimed:

* [O. Reingold, L. Trevisan, S. Vadhan, *Notions of Reducibility between Cryptographic
  Primitives*][ReingoldTrevisanVadhan2004], TCC 2004, LNCS 2951, 1–20.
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

/-- A concrete **fully black-box (FBB) reduction** constructing primitive `Q` from primitive `P`
([ReingoldTrevisanVadhan2004]): a single oracle construction `construct : P.Impl → Q.Impl` and a
single black-box security reduction `reduce : P.Impl → Q.Adv → P.Adv` transferring advantage through
`loss` and resource budgets through `mapBudget` uniformly over all oracle worlds `w : World`. -/
structure FullyBlackBoxReduction {World : Type*} (P Q : OraclePrimitive World)
    (mapBudget : Q.Budget → P.Budget) (loss : Q.Budget → ℝ≥0 → ℝ≥0) where
  /-- Uniform oracle construction turning any valid `P`-implementation into a `Q`-implementation. -/
  construct : P.Impl → Q.Impl
  /-- Uniform black-box reduction turning any `Q`-adversary into a `P`-adversary. -/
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

/-- A concrete **semi-black-box (SBB) reduction** constructing `Q` from `P`
([ReingoldTrevisanVadhan2004]): a uniform black-box construction `construct : P.Impl → Q.Impl` whose
security transfer may depend non-black-box on the oracle world `w` and the breaking adversary. -/
structure SemiBlackBoxReduction {World : Type*} (P Q : OraclePrimitive World)
    (mapBudget : Q.Budget → P.Budget) (loss : Q.Budget → ℝ≥0 → ℝ≥0) where
  /-- Uniform oracle construction turning any valid `P`-implementation into a `Q`-implementation. -/
  construct : P.Impl → Q.Impl
  /-- Construction preserves validity relative to every oracle world. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Security of `f` relative to `w` implies security of `construct f` relative to `w`. -/
  security : ∀ w f b ε, P.Valid w f →
    P.SecureAt w f (mapBudget b) ε → Q.SecureAt w (construct f) b (loss b ε)

/-- A concrete **relativizing (REL) reduction** from `P` to `Q` ([ReingoldTrevisanVadhan2004]): in
every oracle world `w`, the existence of a valid secure implementation of `P` implies the existence
of a valid secure implementation of `Q` (both construction and security proof may depend on `w`). -/
structure RelativizingReduction {World : Type*} (P Q : OraclePrimitive World)
    (mapBudget : Q.Budget → P.Budget) (loss : Q.Budget → ℝ≥0 → ℝ≥0) : Prop where
  /-- Relative to every oracle world `w`, a secure `P` yields a secure `Q`. -/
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

/-- Patch a family of supported oracles from `μ` with a given realization `O` at index `n`. -/
noncomputable def patchOracle {Oracle : ℕ → Type*} (μ : (n : ℕ) → PMF (Oracle n))
    (n : ℕ) (O : Oracle n) (k : ℕ) : Oracle k :=
  if h : k = n then h ▸ O else Classical.choose (μ k).support_nonempty

/-- Evaluating `patchOracle μ n O` at index `n` recovers `O`. -/
@[simp, scoped grind =]
theorem patchOracle_self {Oracle : ℕ → Type*} (μ : (n : ℕ) → PMF (Oracle n))
    (n : ℕ) (O : Oracle n) : patchOracle μ n O n = O := by
  simp [patchOracle]

/-- Every coordinate of `patchOracle μ n O` lies in the support of `μ` when `O ∈ (μ n).support`. -/
private theorem patchOracle_mem_support {Oracle : ℕ → Type*} (μ : (n : ℕ) → PMF (Oracle n))
    (n : ℕ) {O : Oracle n} (hO : O ∈ (μ n).support) (k : ℕ) :
    patchOracle μ n O k ∈ (μ k).support := by
  unfold patchOracle
  split_ifs with hk
  · subst hk
    exact hO
  · exact Classical.choose_spec (μ k).support_nonempty

/-- Average an asymptotic oracle primitive over a family of oracle distributions
`μ n : PMF (Oracle n)`. -/
noncomputable abbrev avg {Oracle : ℕ → Type*} (P : AsymptoticOraclePrimitive Oracle) :
    AsymptoticOraclePrimitive (fun n => PMF (Oracle n)) where
  Impl := P.Impl
  Adv := P.Adv
  Valid μ f := ∀ O : (n : ℕ) → Oracle n, (∀ n, O n ∈ (μ n).support) → P.Valid O f
  Admissible := P.Admissible
  game1 μ f A n := (μ n).bind fun O => P.game1 (patchOracle μ n O) f A n
  game2 μ f A n := (μ n).bind fun O => P.game2 (patchOracle μ n O) f A n

end AsymptoticOraclePrimitive

/-- An asymptotic **fully black-box reduction** from `P` to `Q` with polynomially bounded
multiplicative loss and negligible additive error (matching
`Game.Indistinguishable.of_reduction`). -/
structure AsymptoticFullyBlackBoxReduction {World : ℕ → Type*}
    (P Q : AsymptoticOraclePrimitive World) where
  /-- Uniform oracle construction. -/
  construct : P.Impl → Q.Impl
  /-- Uniform black-box security reduction. -/
  reduce : P.Impl → Q.Adv → P.Adv
  /-- Construction preserves validity relative to every oracle family. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Reduction preserves admissibility. -/
  admissible : ∀ f A, Q.Admissible A → P.Admissible (reduce f A)
  /-- Uniform polynomial-loss, negligible-error advantage bound for every admissible adversary. -/
  advantage_le : ∀ f A, Q.Admissible A →
    ∃ (loss : ℕ → ℕ) (err : ℕ → ℝ≥0), PolynomiallyBounded loss ∧ Negligible err ∧
      ∀ w, P.Valid w f → ∀ n,
        Game.advantage (Q.game1 w (construct f) A n) (Q.game2 w (construct f) A n) ≤
          loss n * Game.advantage (P.game1 w f (reduce f A) n) (P.game2 w f (reduce f A) n) + err n

/-- An asymptotic **semi-black-box reduction** from `P` to `Q`: uniform black-box construction
`construct`, with non-black-box security transfer relative to every oracle family `w`. -/
structure AsymptoticSemiBlackBoxReduction {World : ℕ → Type*}
    (P Q : AsymptoticOraclePrimitive World) where
  /-- Uniform oracle construction. -/
  construct : P.Impl → Q.Impl
  /-- Construction preserves validity relative to every oracle family. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Security of `f` relative to `w` implies security of `construct f` relative to `w`. -/
  security : ∀ w f, P.Valid w f → P.Secure w f → Q.Secure w (construct f)

/-- An asymptotic **relativizing reduction** from `P` to `Q`: relative to every oracle family `w`,
existence of a valid secure `P` implies existence of a valid secure `Q`. -/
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
  security w f hf hsec :=
    Game.Indistinguishable.of_reduction hsec (R.reduce f) (R.admissible f) fun A hA =>
      let ⟨loss, err, hloss, herr, hle⟩ := R.advantage_le f A hA
      ⟨loss, err, hloss, herr, hle w hf⟩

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

/-- Lifting a single-oracle asymptotic fully black-box reduction between one-sided primitives to
their oracle-distribution averages `P.avg` and `Q.avg`. -/
@[expose] def AsymptoticFullyBlackBoxReduction.toAvgOfOneSided {Oracle : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive Oracle}
    (hP2 : ∀ w f B n, P.game2 w f B n = PMF.pure false)
    (hQ2 : ∀ w g A n, Q.game2 w g A n = PMF.pure false)
    (R : AsymptoticFullyBlackBoxReduction P Q) :
    AsymptoticFullyBlackBoxReduction P.avg Q.avg where
  construct := R.construct
  reduce := R.reduce
  valid μ f hf O hO := R.valid O f (hf O hO)
  admissible := R.admissible
  advantage_le f A hA := by
    obtain ⟨loss, err, hloss, herr, hle⟩ := R.advantage_le f A hA
    refine ⟨loss, err, hloss, herr, fun μ hf n => ?_⟩
    have hq : Game.advantage (Q.avg.game1 μ (R.construct f) A n)
        (Q.avg.game2 μ (R.construct f) A n) =
        Game.succProbability (Q.avg.game1 μ (R.construct f) A n) := by
      change Game.advantage (Q.avg.game1 μ (R.construct f) A n)
          ((μ n).bind fun O => Q.game2 (AsymptoticOraclePrimitive.patchOracle μ n O)
            (R.construct f) A n) = _
      have h2 : (fun O => Q.game2 (AsymptoticOraclePrimitive.patchOracle μ n O)
          (R.construct f) A n) = fun _ => PMF.pure false :=
        funext fun O => hQ2 _ (R.construct f) A n
      rw [h2, PMF.bind_const, Game.advantage_pure_false]
    have hp : Game.advantage (P.avg.game1 μ f (R.reduce f A) n)
        (P.avg.game2 μ f (R.reduce f A) n) =
        Game.succProbability (P.avg.game1 μ f (R.reduce f A) n) := by
      change Game.advantage (P.avg.game1 μ f (R.reduce f A) n)
          ((μ n).bind fun O => P.game2 (AsymptoticOraclePrimitive.patchOracle μ n O) f
            (R.reduce f A) n) = _
      have h2 : (fun O => P.game2 (AsymptoticOraclePrimitive.patchOracle μ n O) f
          (R.reduce f A) n) = fun _ => PMF.pure false :=
        funext fun O => hP2 _ f (R.reduce f A) n
      rw [h2, PMF.bind_const, Game.advantage_pure_false]
    rw [hq, hp]
    refine succProbability_bind_le_mul_add (μ n) _ _ (loss n) (err n) fun O hO => ?_
    have hbound := hle (AsymptoticOraclePrimitive.patchOracle μ n O)
      (hf _ (AsymptoticOraclePrimitive.patchOracle_mem_support μ n hO)) n
    rw [hQ2, hP2, Game.advantage_pure_false, Game.advantage_pure_false] at hbound
    exact hbound

/-- **Master Asymptotic Oracle-Distribution Refutation Theorem (Single-Oracle FBB)**: an oracle
distribution family `μ` relative to which one-sided `P.avg` has a valid secure implementation while
every valid `Q.avg`-implementation is broken refutes every single-oracle asymptotic fully black-box
reduction from `P` to `Q`. -/
theorem not_asymptoticFullyBlackBoxReduction_of_separating_distribution {Oracle : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive Oracle}
    (hP2 : ∀ w f B n, P.game2 w f B n = PMF.pure false)
    (hQ2 : ∀ w g A n, Q.game2 w g A n = PMF.pure false)
    (μ : (n : ℕ) → PMF (Oracle n)) (f : P.Impl)
    (hf : P.avg.Valid μ f) (hsec : P.avg.Secure μ f)
    (hbreak : ∀ g, Q.avg.Valid μ g → Q.avg.Broken μ g) :
    ¬ Nonempty (AsymptoticFullyBlackBoxReduction P Q) :=
  fun ⟨R⟩ => not_asymptoticRelativizingReduction_of_separating_oracle
    (World := fun n => PMF (Oracle n)) (P := P.avg) (Q := Q.avg) μ f hf hsec hbreak
    (R.toAvgOfOneSided hP2 hQ2).toRelativizing

end Cslib.Crypto.BlackBoxSeparation
