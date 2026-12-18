/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.CDS
public import CslibFrontier.Crypto.Protocols.MPC.PSM.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.StatisticalDistance.Zero
import CslibFrontier.Tactic.GameHop

/-!
# Statistical Security, Concrete Games, `AccessScheme` Transfers, and Sharpness for `MPC.CDS`

This module develops statistical relaxations, resource-indexed concrete games, bidirectional
`AccessScheme` security transfers, and sharpness separations for Conditional Disclosure of Secrets
(`CDSScheme` in `CslibFrontier/Crypto/Protocols/MPC/CDS.lean`):

1. **Statistical `(δ, ε)` CDS and randomness perturbation (`CloseTo`):**
   * `CDSScheme.IsApproxCorrect` and `CDSScheme.IsStatisticallyPrivate`: `CloseTo` decoding error
     (`δ`) on authorized inputs and pairwise secret-hiding distance (`ε`) on unauthorized inputs,
     recovering `CDSScheme.IsCorrect` and `CDSScheme.IsPrivate` at `(0, 0)`.
   * `CDSScheme.withRandDist`: replacing shared randomness by a `ρ`-close distribution `Q`
     preserves approximate correctness within `δ + ρ` and statistical privacy within `ε + 2 * ρ`.
   * `cds_of_psm_statistical` and `cds_of_psm_bool_statistical`: lift the statistical GIKM
     `PSMScheme → CDSScheme` bounds of `CslibFrontier/Crypto/Protocols/MPC/PSM/Concrete.lean`
     into `(δ, 2 * ε)` CDS predicates.
2. **Concrete security games (`Game.SuccWithin`, `Game.IndistinguishableWithin`):**
   * `cdsCorrectErrorGame`: adaptive decoding-error game bounded by `δ n`
     (`cdsCorrectError_succWithin`).
   * `cdsMsgGame`: Boolean secret-distinguishing game characterized by pointwise `CloseTo`
     (`cdsMsg_indistinguishableWithin_iff_closeTo`), bounded by `ε n` under `IsStatisticallyPrivate`
     (`cdsMsg_indistinguishableWithin_of_isStatisticallyPrivate`), and separated by `1 - 2 * δ n`
     (`= 1` when `δ = 0`) on authorized inputs via `cdsDecodeDistinguisher`.
   * `cdsPredictGame`: uniform-secret guessing game bounded by `|S n|⁻¹ + ε n` on unauthorized
     inputs (`cdsPredict_succWithin`) and achieving at least `1 - δ n` (`= 1` when `δ = 0`) on
     authorized inputs.
3. **Bidirectional concrete transfers (`cdsOfAccessScheme` ↔ `accessSchemeOfCDS`):**
   * `cdsOfAccessScheme_isCorrect` (unconditional on `μ`) and
     `cdsOfAccessScheme_isStatisticallyPrivate_of_closeTo` (`2 * ε` privacy when `μ` is `ε`-close
     to an allowed source).
   * Exact game commutations (`cdsMsgGame_cdsOfAccessScheme_eq`,
     `cdsPredictGame_cdsOfAccessScheme_eq`)
     and concrete transfers reusing `AccessStructure.Concrete`
     (`cdsOfAccessScheme_indistinguishableWithin`, `cdsOfAccessScheme_predict_succWithin`).
   * Reverse commutations (`shareViewGame_cds_eq`, `accessSchemeViewGame_accessSchemeOfCDS_eq`,
     `accessSchemePredictGame_accessSchemeOfCDS_eq`), `Game.IndistinguishableWithin.of_reduction`
     and `Game.SuccWithin.of_reduction` transfers, and unbundled `statisticallyPrivate_of_cds`
     connecting `CDSScheme.IsStatisticallyPrivate` to `SecretSharing.StatisticallyPrivate` without
     requiring silence or exact correctness.
4. **Sharpness separations:**
   * `exists_nonSilent_cds_no_share_reconstruct`: exhibits a correct and private `CDSScheme` for a
     monotone access structure whose `enc · false` uses shared randomness, showing that dropping
     the `hsilent` hypothesis of `accessSchemeOfCDS` breaks authorized share reconstruction (`= 0`
     coalition distinguishing advantage).
   * `exists_cdsOfAccessScheme_advantage_one_of_notMem_sources`: exhibits an `AccessScheme` and a
     key distribution outside `sources` where `cdsOfAccessScheme` remains correct yet suffers exact
     advantage `1` on an unauthorized input.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CDSScheme.withRandDist`,
  `Cslib.Crypto.Protocols.MPC.CDSScheme.IsApproxCorrect`,
  `Cslib.Crypto.Protocols.MPC.CDSScheme.IsStatisticallyPrivate`: statistical relaxation and
  shared-randomness perturbation for `CDSScheme`.
* `Cslib.Crypto.Protocols.MPC.cdsCorrectErrorGame`,
  `Cslib.Crypto.Protocols.MPC.cdsMsgGame`,
  `Cslib.Crypto.Protocols.MPC.cdsPredictGame`: concrete decoding-error, secret-distinguishing,
  and uniform-secret prediction games.
* `Cslib.Crypto.Protocols.MPC.cdsDecodeDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.cdsLiftView`: computable referee distinguisher and coalition-view
  embedding into `Option (Share i)` message tuples.

## Main results

* `Cslib.Crypto.Protocols.MPC.CDSScheme.isCorrect_iff_isApproxCorrect_zero`,
  `Cslib.Crypto.Protocols.MPC.CDSScheme.isPrivate_iff_isStatisticallyPrivate_zero`,
  `Cslib.Crypto.Protocols.MPC.CDSScheme.isApproxCorrect_withRandDist`,
  `Cslib.Crypto.Protocols.MPC.CDSScheme.isStatisticallyPrivate_withRandDist`: `(0, 0)` recovery
  and `CloseTo` randomness-perturbation stability.
* `Cslib.Crypto.Protocols.MPC.cds_of_psm_statistical`,
  `Cslib.Crypto.Protocols.MPC.cds_of_psm_bool_statistical`: `(δ, 2 * ε)` GIKM PSM → CDS lifts.
* `Cslib.Crypto.Protocols.MPC.cdsCorrectError_succWithin`,
  `Cslib.Crypto.Protocols.MPC.cdsMsg_indistinguishableWithin_iff_closeTo`,
  `Cslib.Crypto.Protocols.MPC.cdsMsg_indistinguishableWithin_of_isStatisticallyPrivate`,
  `Cslib.Crypto.Protocols.MPC.cdsPredict_succWithin`,
  `Cslib.Crypto.Protocols.MPC.advantage_cdsMsgGame_authorized_ge`,
  `Cslib.Crypto.Protocols.MPC.succProbability_cdsPredictGame_authorized_ge`: concrete `SuccWithin`
  and `IndistinguishableWithin` bounds and authorized-input separations.
* `Cslib.Crypto.Protocols.MPC.cdsOfAccessScheme_isCorrect`,
  `Cslib.Crypto.Protocols.MPC.cdsOfAccessScheme_isStatisticallyPrivate_of_closeTo`,
  `Cslib.Crypto.Protocols.MPC.cdsOfAccessScheme_indistinguishableWithin_of_view`,
  `Cslib.Crypto.Protocols.MPC.cdsOfAccessScheme_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.cdsOfAccessScheme_predict_succWithin`,
  `Cslib.Crypto.Protocols.MPC.shareViewGame_cds_eq`,
  `Cslib.Crypto.Protocols.MPC.accessSchemeViewGame_accessSchemeOfCDS_eq`,
  `Cslib.Crypto.Protocols.MPC.accessSchemePredictGame_accessSchemeOfCDS_eq`,
  `Cslib.Crypto.Protocols.MPC.accessSchemeView_indistinguishableWithin_of_cdsMsg`,
  `Cslib.Crypto.Protocols.MPC.accessSchemePredict_succWithin_of_cdsPredict`,
  `Cslib.Crypto.Protocols.MPC.statisticallyPrivate_of_cds`: bidirectional `AccessScheme` ↔
  `CDSScheme` concrete transfers.
* `Cslib.Crypto.Protocols.MPC.exists_nonSilent_cds_no_share_reconstruct`,
  `Cslib.Crypto.Protocols.MPC.exists_cdsOfAccessScheme_advantage_one_of_notMem_sources`:
  non-silent and out-of-`sources` sharpness separations.

## Scope

* Positive and negative concrete game bounds are information-theoretic and quantify over arbitrary
  `{Resource}` and `Within` without encoded multi-tape Turing-machine or Word-RAM runtime or
  description-size certificates (matching `CslibFrontier/Crypto/Protocols/MPC/PSM/Concrete.lean`
  and `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Concrete.lean`). Negative
  separations using `Game.IndistinguishableWithin.not_of_lt` or `Game.SuccWithin.not_of_lt` on the
  authorized-input theorems require the caller to supply a `Within` admissibility witness for the
  explicit decoder/distinguisher; `exists_cdsOfAccessScheme_advantage_one_of_notMem_sources`
  quantifies its distinguisher `D` existentially (yielding `Within`-refutations when `Within`
  admits arbitrary distinguishers).
* The statistical `(δ, ε)` CDS definitions, `withRandDist` perturbation bounds, concrete game
  transfers, and sharpness separations in this module are original library developments built atop
  the CDS abstraction of [GertnerIshaiKushilevitzMalkin1998] and
  [GertnerIshaiKushilevitzMalkin2000] (whose primary PDFs were not inspected locally; no internal
  theorem or page locators are claimed).

## References

* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting data privacy in private information
  retrieval schemes*][GertnerIshaiKushilevitzMalkin1998], STOC 1998, pp. 151–160.
* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting Data Privacy in Private
  Information Retrieval Schemes*][GertnerIshaiKushilevitzMalkin2000], J. Comput. Syst. Sci. 60(3),
  pp. 592–629, 2000.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### 1. Statistical `(δ, ε)`-CDS, Randomness Perturbation, and GIKM Lifts -/

section StatisticalCDS

variable {ι : Type*} {X M : ι → Type*} {S R : Type*}

/-- Replace a `CDSScheme`'s shared randomness distribution `C.randDist` by `Q`, keeping `C.enc`
and `C.dec` unchanged. -/
@[expose] def CDSScheme.withRandDist (C : CDSScheme ι X M S R) (Q : PMF R) :
    CDSScheme ι X M S R where
  randDist := Q
  enc := C.enc
  dec := C.dec

/-- Statistical `δ`-approximate correctness of a `CDSScheme` for predicate `P`: for every
authorized input `x` (`P x`) and secret `s`, the decoded output distribution lies within `CloseTo`
distance `δ` of `PMF.pure s`. -/
@[expose] def CDSScheme.IsApproxCorrect (C : CDSScheme ι X M S R)
    (P : (∀ i, X i) → Prop) (δ : ℝ≥0∞) : Prop :=
  ∀ x s, P x → CloseTo ((C.msgDist x s).map (C.dec x)) (PMF.pure s) δ

/-- Statistical `ε`-secret-hiding privacy of a `CDSScheme` for predicate `P`: for every
unauthorized input `x` (`¬ P x`) and secrets `s, s'`, `C.msgDist x s` and `C.msgDist x s'` lie
within `CloseTo` distance `ε`. -/
@[expose] def CDSScheme.IsStatisticallyPrivate (C : CDSScheme ι X M S R)
    (P : (∀ i, X i) → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ x s s', ¬ P x → CloseTo (C.msgDist x s) (C.msgDist x s') ε

/-- Exact CDS correctness coincides with `0`-approximate correctness. -/
theorem CDSScheme.isCorrect_iff_isApproxCorrect_zero (C : CDSScheme ι X M S R)
    (P : (∀ i, X i) → Prop) :
    C.IsCorrect P ↔ C.IsApproxCorrect P 0 := by
  constructor
  · intro h x s hx
    rw [closeTo_zero_iff, PMF.map_eq_pure_iff]
    exact fun m hm => h x s m hx hm
  · intro h x s m hx hm
    exact (PMF.map_eq_pure_iff.mp (closeTo_zero_iff.mp (h x s hx))) m hm

/-- Exact perfect CDS privacy coincides with `0`-statistical privacy. -/
theorem CDSScheme.isPrivate_iff_isStatisticallyPrivate_zero (C : CDSScheme ι X M S R)
    (P : (∀ i, X i) → Prop) :
    C.IsPrivate P ↔ C.IsStatisticallyPrivate P 0 := by
  simp only [IsPrivate, IsStatisticallyPrivate, closeTo_zero_iff]

/-- Monotonicity of `CDSScheme.IsApproxCorrect` in the error tolerance. -/
theorem CDSScheme.isApproxCorrect_mono {C : CDSScheme ι X M S R} {P : (∀ i, X i) → Prop}
    {δ₁ δ₂ : ℝ≥0∞} (h : C.IsApproxCorrect P δ₁) (hle : δ₁ ≤ δ₂) :
    C.IsApproxCorrect P δ₂ :=
  fun x s hx => (h x s hx).mono hle

/-- Monotonicity of `CDSScheme.IsStatisticallyPrivate` in the distance tolerance. -/
theorem CDSScheme.isStatisticallyPrivate_mono {C : CDSScheme ι X M S R} {P : (∀ i, X i) → Prop}
    {ε₁ ε₂ : ℝ≥0∞} (h : C.IsStatisticallyPrivate P ε₁) (hle : ε₁ ≤ ε₂) :
    C.IsStatisticallyPrivate P ε₂ :=
  fun x s s' hx => (h x s s' hx).mono hle

/-- Replacing `C.randDist` by a `ρ`-close distribution `Q` preserves `δ`-approximate correctness
within `δ + ρ`. -/
theorem CDSScheme.isApproxCorrect_withRandDist {C : CDSScheme ι X M S R}
    {P : (∀ i, X i) → Prop} {δ ρ : ℝ≥0∞} (hcorr : C.IsApproxCorrect P δ)
    {Q : PMF R} (hQ : CloseTo Q C.randDist ρ) :
    (C.withRandDist Q).IsApproxCorrect P (δ + ρ) := fun x s hx => by
  rw [add_comm]
  exact ((hQ.map (C.msg x s)).map (C.dec x)).trans (hcorr x s hx)

/-- Replacing `C.randDist` by a `ρ`-close distribution `Q` preserves `ε`-statistical privacy within
`ε + 2 * ρ`. -/
theorem CDSScheme.isStatisticallyPrivate_withRandDist {C : CDSScheme ι X M S R}
    {P : (∀ i, X i) → Prop} {ε ρ : ℝ≥0∞} (hpriv : C.IsStatisticallyPrivate P ε)
    {Q : PMF R} (hQ : CloseTo Q C.randDist ρ) :
    (C.withRandDist Q).IsStatisticallyPrivate P (ε + 2 * ρ) := fun x s s' hx => by
  have h0 : CloseTo ((C.withRandDist Q).msgDist x s) (C.msgDist x s) ρ := hQ.map (C.msg x s)
  have h1 : CloseTo ((C.withRandDist Q).msgDist x s') (C.msgDist x s') ρ := hQ.map (C.msg x s')
  game_trans using [h0, hpriv x s s' hx, h1]
  rw [two_mul]
  exact le_of_eq (by ac_rfl)

/-- **Statistical GIKM PSM → CDS Reduction**: `(δ, ε)` statistical conditional-release PSM induces
`δ`-approximate correctness and `2 * ε`-statistical privacy for `cdsOfPSM psm s₀`, recovering
`cds_of_psm` at `(0, 0)`. -/
theorem cds_of_psm_statistical {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S))
    (P : (∀ i, X i) → Bool) (i₀ : ι) (s₀ : S) {δ ε : ℝ≥0∞}
    (hcorr : psm.IsApproxCorrect
      (fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none) δ)
    (hpriv : psm.IsStatisticallyPrivate
      (fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none) ε) :
    (cdsOfPSM psm s₀).IsApproxCorrect (fun x => P x = true) δ ∧
      (cdsOfPSM psm s₀).IsStatisticallyPrivate (fun x => P x = true) (2 * ε) :=
  ⟨fun x s hx => cdsOfPSM_isApproxCorrect psm P i₀ s₀ hcorr x hx s,
    fun x s s' hx => cdsOfPSM_msgDist_closeTo psm P i₀ s₀ hpriv x hx s s'⟩

/-- **Statistical 1-Bit GIKM PSM → CDS Reduction**: `(δ, ε)` statistical 1-bit PSM for `P x && s`
induces `δ`-approximate correctness and `2 * ε`-statistical privacy for `cdsOfPSMBool psm`,
recovering `cds_of_psm_bool` at `(0, 0)`. -/
theorem cds_of_psm_bool_statistical {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool)
    (P : (∀ i, X i) → Bool) (i₀ : ι) {δ ε : ℝ≥0∞}
    (hcorr : psm.IsApproxCorrect (fun xs => P (fun i => (xs i).1) && (xs i₀).2) δ)
    (hpriv : psm.IsStatisticallyPrivate (fun xs => P (fun i => (xs i).1) && (xs i₀).2) ε) :
    (cdsOfPSMBool psm).IsApproxCorrect (fun x => P x = true) δ ∧
      (cdsOfPSMBool psm).IsStatisticallyPrivate (fun x => P x = true) (2 * ε) :=
  ⟨fun x s hx => cdsOfPSMBool_isApproxCorrect psm P i₀ hcorr x hx s,
    fun x s s' hx => cdsOfPSMBool_msgDist_closeTo psm P i₀ hpriv x hx s s'⟩

end StatisticalCDS

/-! ### 2. Concrete `Game.SuccWithin` and `Game.IndistinguishableWithin` Games -/

section ConcreteGames

/-- Concrete decoding-error game for a family of CDS schemes `C` and predicate `P`: an adversary
samples an authorized input `x` (`P n x`) and secret `s` via `A n`, runs `(C n).msgDist x.val s`,
and wins (`true`) when `(C n).dec x.val m ≠ s`. -/
@[expose] noncomputable def cdsCorrectErrorGame {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {S R : ℕ → Type} (C : ∀ n, CDSScheme (ι n) (X n) (M n) (S n) (R n))
    (P : ∀ n, (∀ i, X n i) → Prop) [∀ n, DecidableEq (S n)]
    (A : ∀ n, ProbComp ({x : ∀ i, X n i // P n x} × S n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).bind fun ⟨x, s⟩ =>
    ((C n).msgDist x.val s).map fun m => decide ((C n).dec x.val m ≠ s)

/-- Statistical `δ n`-approximate correctness gives concrete `Game.SuccWithin` decoding error
bound `δ n` over arbitrary `{Resource}` and `Within`. -/
theorem cdsCorrectError_succWithin {Resource : Type*} {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {S R : ℕ → Type} (C : ∀ n, CDSScheme (ι n) (X n) (M n) (S n) (R n))
    (P : ∀ n, (∀ i, X n i) → Prop) [∀ n, DecidableEq (S n)] {δ : ℕ → ℝ≥0}
    (hcorr : ∀ n, (C n).IsApproxCorrect (P n) (δ n))
    (Within : ℕ → Resource → (∀ n, ProbComp ({x : ∀ i, X n i // P n x} × S n)) → Prop) :
    Game.SuccWithin (cdsCorrectErrorGame C P) Within (fun n _ => δ n) := by
  intro n _ A _
  refine Game.succProbability_bind_le_of_support _ _ fun ⟨x, s⟩ _ => ?_
  rw [Game.succProbability_map_le_iff_toOuterMeasure_le]
  have hpure := closeTo_pure_iff.mp (hcorr n x.val s x.property)
  rw [PMF.toOuterMeasure_map_apply] at hpure
  simpa only [Set.preimage, Set.mem_compl_singleton_iff, decide_eq_true_eq, ne_eq] using hpure

/-- Concrete referee secret-distinguishing experiment for a family of CDS schemes `C` on inputs
`x`, challenge secrets `(s₀, s₁)`, and challenge bit `b`. -/
@[expose] noncomputable def cdsMsgGame {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {S R : ℕ → Type}
    (C : ∀ n, CDSScheme (ι n) (X n) (M n) (S n) (R n))
    (x : ∀ n, ∀ i, X n i) (s₀ s₁ : ∀ n, S n) (b : Bool)
    (D : ∀ n, (∀ i, M n i) → Game) (n : ℕ) : Game :=
  ((C n).msgDist (x n) (if b then s₁ n else s₀ n)).bind (D n)

/-- Variational equivalence: unrestricted `Game.IndistinguishableWithin` for `cdsMsgGame` holds if
and only if `(C n).msgDist (x n) (s₀ n)` and `(C n).msgDist (x n) (s₁ n)` are pointwise `CloseTo`
within `ε n`. -/
theorem cdsMsg_indistinguishableWithin_iff_closeTo {Resource : Type*} [Nonempty Resource]
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {S R : ℕ → Type}
    (C : ∀ n, CDSScheme (ι n) (X n) (M n) (S n) (R n))
    (x : ∀ n, ∀ i, X n i) (s₀ s₁ : ∀ n, S n) (ε : ℕ → ℝ≥0) :
    Game.IndistinguishableWithin
        (cdsMsgGame C x s₀ s₁ false) (cdsMsgGame C x s₀ s₁ true)
        (fun (_ : ℕ) (_ : Resource) (_ : ∀ n, (∀ i, M n i) → Game) => True) (fun n _ => ε n) ↔
      ∀ n, CloseTo ((C n).msgDist (x n) (s₀ n)) ((C n).msgDist (x n) (s₁ n)) (ε n) := by
  classical
  refine ⟨fun hind n => Game.closeTo_iff_forall_advantage_bind_le.mpr fun test => ?_,
    fun hclose n _ D _ => ?_⟩
  · let D : ∀ k, (∀ i, M k i) → Game :=
      fun k m => if h : k = n then test (h ▸ m) else PMF.pure false
    have hDn : D n = test := funext fun m => by simp [D]
    simpa only [cdsMsgGame, Bool.false_eq_true, ↓reduceIte, hDn] using
      hind n (Classical.arbitrary Resource) D trivial
  · simpa only [cdsMsgGame, Bool.false_eq_true, ↓reduceIte] using
      Game.advantage_bind_le_of_closeTo (hclose n) (D n)

/-- `ε n`-statistical privacy yields concrete `ε n` `Game.IndistinguishableWithin` security for
`cdsMsgGame` on unauthorized inputs `¬ P n (x n)` over arbitrary `{Resource}` and `Within`. -/
theorem cdsMsg_indistinguishableWithin_of_isStatisticallyPrivate {Resource : Type*}
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {S R : ℕ → Type}
    (C : ∀ n, CDSScheme (ι n) (X n) (M n) (S n) (R n))
    (P : ∀ n, (∀ i, X n i) → Prop) {ε : ℕ → ℝ≥0}
    (hpriv : ∀ n, (C n).IsStatisticallyPrivate (P n) (ε n))
    {x : ∀ n, ∀ i, X n i} (hx : ∀ n, ¬ P n (x n))
    (s₀ s₁ : ∀ n, S n)
    (Within : ℕ → Resource → (∀ n, (∀ i, M n i) → Game) → Prop) :
    Game.IndistinguishableWithin
      (cdsMsgGame C x s₀ s₁ false) (cdsMsgGame C x s₀ s₁ true) Within (fun n _ => ε n) :=
  fun n _ D _ => by
    simpa only [cdsMsgGame, Bool.false_eq_true, ↓reduceIte] using
      Game.advantage_bind_le_of_closeTo (hpriv n (x n) (s₀ n) (s₁ n) (hx n)) (D n)

/-- Concrete uniform-secret prediction game against a CDS referee view on inputs `x`. -/
@[expose] noncomputable def cdsPredictGame {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {S R : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] [∀ n, DecidableEq (S n)]
    (C : ∀ n, CDSScheme (ι n) (X n) (M n) (S n) (R n))
    (x : ∀ n, ∀ i, X n i)
    (A : ∀ n, (∀ i, M n i) → ProbComp (S n)) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (S n)).bind fun s =>
    ((C n).msgDist (x n) s).bind fun m => (ProbComp.eval (A n m)).map fun s' => decide (s' = s)

/-- Under `ε n`-statistical privacy on unauthorized inputs `¬ P n (x n)`, any predictor guesses a
uniform secret with probability at most `|S n|⁻¹ + ε n` over arbitrary `{Resource}` and `Within`. -/
theorem cdsPredict_succWithin {Resource : Type*} {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {S R : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] [∀ n, DecidableEq (S n)]
    (C : ∀ n, CDSScheme (ι n) (X n) (M n) (S n) (R n))
    (P : ∀ n, (∀ i, X n i) → Prop) {ε : ℕ → ℝ≥0}
    (hpriv : ∀ n, (C n).IsStatisticallyPrivate (P n) (ε n))
    {x : ∀ n, ∀ i, X n i} (hx : ∀ n, ¬ P n (x n))
    (Within : ℕ → Resource → (∀ n, (∀ i, M n i) → ProbComp (S n)) → Prop) :
    Game.SuccWithin (cdsPredictGame C x) Within
      (fun n _ => (Fintype.card (S n) : ℝ≥0)⁻¹ + ε n) := by
  intro n _ A _
  obtain ⟨s₀⟩ := ‹∀ n, Nonempty (S n)› n
  exact Game.succProbability_uniform_bind_le_of_closeTo
    (fun s => (C n).msgDist (x n) s) ((C n).msgDist (x n) s₀)
    (fun s => hpriv n (x n) s s₀ (hx n)) (fun m => ProbComp.eval (A n m))

/-- Computable `ProbComp Bool` referee distinguisher decoding `m` via `C.dec x` and testing
equality with `s₁` (no machine-cost certificate attached). -/
@[expose] def cdsDecodeDistinguisher {ι : Type*} {X M : ι → Type*} {S R : Type*}
    [DecidableEq S] (C : CDSScheme ι X M S R) (x : ∀ i, X i) (s₁ : S)
    (m : ∀ i, M i) : ProbComp Bool :=
  pure (decide (C.dec x m = s₁))

/-- **Authorized-Input Distinguishing Separation** (pointwise at `n : ℕ`): if
`(C n).IsApproxCorrect (P n) (δ n)`, `P n (x n)` holds, and `s₀ n ≠ s₁ n`, then
`cdsDecodeDistinguisher` achieves `cdsMsgGame` advantage at least `1 - 2 * δ n`
(`= 1` when `δ n = 0`), refuting any `< 1 - 2 * δ n` bound via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_cdsMsgGame_authorized_ge {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {S R : ℕ → Type} (C : ∀ n, CDSScheme (ι n) (X n) (M n) (S n) (R n))
    (P : ∀ n, (∀ i, X n i) → Prop) {δ : ℕ → ℝ≥0} (n : ℕ) [DecidableEq (S n)]
    (hcorr : (C n).IsApproxCorrect (P n) (δ n))
    (x : ∀ n, ∀ i, X n i) (s₀ s₁ : ∀ n, S n)
    (hx : P n (x n)) (hs : s₀ n ≠ s₁ n) (D : ∀ k, (∀ i, M k i) → Game)
    (hD : ∀ m, D n m = ProbComp.eval (cdsDecodeDistinguisher (C n) (x n) (s₁ n) m)) :
    1 - 2 * δ n ≤ Game.advantage (cdsMsgGame C x s₀ s₁ false D n)
      (cdsMsgGame C x s₀ s₁ true D n) := by
  have heval (s : S n) :
      ((C n).msgDist (x n) s).bind (D n) =
        (((C n).msgDist (x n) s).map ((C n).dec (x n))).map fun y => decide (y = s₁ n) := by
    have hD_comp : D n = PMF.pure ∘ fun m => decide ((C n).dec (x n) m = s₁ n) :=
      funext fun m => by rw [hD m, cdsDecodeDistinguisher, ProbComp.eval_pure, Function.comp_apply]
    rw [hD_comp, PMF.bind_pure_comp, PMF.map_comp, Function.comp_def]
  have h0 : Game.succProbability (cdsMsgGame C x s₀ s₁ false D n) ≤ δ n := by
    have hadv := Game.advantage_map_le_of_closeTo (hcorr (x n) (s₀ n) hx)
      (fun y => decide (y = s₁ n))
    simpa only [cdsMsgGame, Bool.false_eq_true, ↓reduceIte, heval, PMF.pure_map,
      decide_eq_false hs, Game.advantage_pure_false] using hadv
  have h1 : 1 - δ n ≤ Game.succProbability (cdsMsgGame C x s₀ s₁ true D n) := by
    have hadv := Game.advantage_map_le_of_closeTo (hcorr (x n) (s₁ n) hx)
      (fun y => decide (y = s₁ n))
    have hfail : Game.failProbability (cdsMsgGame C x s₀ s₁ true D n) ≤ δ n := by
      simpa only [cdsMsgGame, ↓reduceIte, heval, PMF.pure_map, decide_true,
        Game.advantage_pure_true] using hadv
    exact Game.one_sub_le_succProbability_of_failProbability_le hfail
  rw [show (1 : ℝ≥0) - 2 * δ n = (1 - δ n) - δ n by rw [tsub_tsub, two_mul]]
  exact (Game.tsub_le_advantage_of_le h1 h0).trans_eq (Game.advantage_comm _ _)

/-- **Authorized-Input Secret-Prediction Separation** (pointwise at `n : ℕ`): if
`(C n).IsApproxCorrect (P n) (δ n)`, `P n (x n)` holds, and `A n` decodes via `(C n).dec (x n)`,
then `A` succeeds in `cdsPredictGame` with probability at least `1 - δ n` (`= 1` when
`δ n = 0`). -/
theorem succProbability_cdsPredictGame_authorized_ge {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {S R : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] [∀ n, DecidableEq (S n)]
    (C : ∀ n, CDSScheme (ι n) (X n) (M n) (S n) (R n))
    (P : ∀ n, (∀ i, X n i) → Prop) {δ : ℕ → ℝ≥0} (n : ℕ)
    (hcorr : (C n).IsApproxCorrect (P n) (δ n))
    (x : ∀ n, ∀ i, X n i) (hx : P n (x n))
    (A : ∀ k, (∀ i, M k i) → ProbComp (S k))
    (hA : ∀ m, ProbComp.eval (A n m) = PMF.pure ((C n).dec (x n) m)) :
    1 - δ n ≤ Game.succProbability (cdsPredictGame C x A n) := by
  refine Game.le_succProbability_bind_of_support _ _ fun s _ => ?_
  have heq : ((C n).msgDist (x n) s).bind (fun m => (ProbComp.eval (A n m)).map
      fun s' => decide (s' = s)) =
      (((C n).msgDist (x n) s).map ((C n).dec (x n))).map fun s' => decide (s' = s) := by
    have hA_comp : (fun m => (ProbComp.eval (A n m)).map fun s' => decide (s' = s)) =
        PMF.pure ∘ fun m => decide ((C n).dec (x n) m = s) :=
      funext fun m => by rw [hA m, PMF.pure_map, Function.comp_apply]
    rw [hA_comp, PMF.bind_pure_comp, PMF.map_comp, Function.comp_def]
  have hfail : Game.failProbability (((C n).msgDist (x n) s).bind fun m =>
      (ProbComp.eval (A n m)).map fun s' => decide (s' = s)) ≤ δ n := by
    have hadv := Game.advantage_map_le_of_closeTo (hcorr (x n) s hx)
      (fun s' => decide (s' = s))
    simpa only [heq, PMF.pure_map, decide_true, Game.advantage_pure_true] using hadv
  exact Game.one_sub_le_succProbability_of_failProbability_le hfail

end ConcreteGames

/-! ### 3. Bidirectional Concrete Transfers (`cdsOfAccessScheme` ↔ `accessSchemeOfCDS`) -/

section AccessSchemeTransfers

private theorem cdsActiveCoalition_decide_mem {Party : Type*} [Fintype Party]
    [DecidableEq Party] (I : Finset Party) :
    cdsActiveCoalition (fun i => decide (i ∈ I)) = I := by
  ext i
  simp only [cdsActiveCoalition, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]

/-- `cdsOfAccessScheme scheme μ` is exact-correct for `accessPred scheme.access` for every key
distribution `μ : PMF Key` (unlike privacy, correctness does not require `μ ∈ scheme.sources`). -/
theorem cdsOfAccessScheme_isCorrect {Secret Key Party : Type*} [Fintype Party]
    {Share : Party → Type*} (scheme : AccessScheme Secret Key Party Share) (μ : PMF Key) :
    (cdsOfAccessScheme scheme μ).IsCorrect (accessPred scheme.access) :=
  CDSScheme.isCorrect_of_forall _ _ fun x hx s k => by
    have hsome : ∀ i : cdsActiveCoalition x,
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).isSome := fun i => by
      have hi : x i.val = true := (Finset.mem_filter.mp i.property).2
      simp only [CDSScheme.msg, cdsOfAccessScheme, hi, ↓reduceIte, Option.isSome_some]
    have hview : (fun i : cdsActiveCoalition x =>
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).get (hsome i)) =
        fun i : cdsActiveCoalition x => scheme.share k s i.val := funext fun i => by
      have hi : x i.val = true := (Finset.mem_filter.mp i.property).2
      simp only [CDSScheme.msg, cdsOfAccessScheme, hi, ↓reduceIte, Option.get_some]
    change (if h : ∀ i : cdsActiveCoalition x,
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).isSome then
      scheme.reconstruct (cdsActiveCoalition x) fun i =>
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).get (h i)
      else _) = s
    rw [dite_eq_left_of_eq_true (eq_true hsome), hview]
    exact scheme.correct k s (cdsActiveCoalition x) hx

/-- If `μ` lies within `CloseTo` distance `ε` of some allowed source `ν ∈ scheme.sources`, then
`cdsOfAccessScheme scheme μ` is `(2 * ε)`-statistically private for `accessPred scheme.access`. -/
theorem cdsOfAccessScheme_isStatisticallyPrivate_of_closeTo {Secret Key Party : Type*}
    [Fintype Party] {Share : Party → Type*}
    (scheme : AccessScheme Secret Key Party Share) {μ ν : PMF Key}
    (hν : ν ∈ scheme.sources) {ε : ℝ≥0∞} (hclose : CloseTo μ ν ε) :
    (cdsOfAccessScheme scheme μ).IsStatisticallyPrivate (accessPred scheme.access) (2 * ε) := by
  have hpriv : (cdsOfAccessScheme scheme ν).IsStatisticallyPrivate (accessPred scheme.access) 0 :=
    ((cdsOfAccessScheme scheme ν).isPrivate_iff_isStatisticallyPrivate_zero _).mp
      (cds_of_accessScheme scheme hν).2.1
  have hpriv' : (cdsOfAccessScheme scheme μ).IsStatisticallyPrivate
      (accessPred scheme.access) (0 + 2 * ε) :=
    CDSScheme.isStatisticallyPrivate_withRandDist hpriv hclose
  simpa only [zero_add] using hpriv'

/-- Embed a coalition view on `cdsActiveCoalition x` into a CDS message tuple
`∀ i, Option (Share i)` by setting inactive parties to `none`. -/
@[expose] def cdsLiftView {Party : Type*} {Share : Party → Type*} [Fintype Party]
    (x : Party → Bool) (v : (i : cdsActiveCoalition x) → Share i.val) :
    ∀ i, Option (Share i) :=
  fun i => if hi : x i = true then some (v ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    else none

private theorem msgDist_cdsOfAccessScheme_eq {Secret Key Party : Type*} [Fintype Party]
    {Share : Party → Type*} (scheme : AccessScheme Secret Key Party Share) (μ : PMF Key)
    (x : Party → Bool) (s : Secret) :
    (cdsOfAccessScheme scheme μ).msgDist x s =
      (scheme.viewDist μ (cdsActiveCoalition x) s).map (cdsLiftView x) := by
  rw [CDSScheme.msgDist, AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp]
  refine congrArg μ.map (funext fun k => funext fun i => ?_)
  by_cases hi : x i = true
  · simp only [Function.comp_def, CDSScheme.msg, cdsOfAccessScheme, cdsLiftView, hi, ↓reduceIte,
      ↓reduceDIte]
  · simp only [Function.comp_def, CDSScheme.msg, cdsOfAccessScheme, cdsLiftView, hi,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]

/-- Commutation of `cdsMsgGame` on `cdsOfAccessScheme` with `accessSchemeViewGame` from
`AccessStructure.Concrete` along `cdsLiftView`. -/
theorem cdsMsgGame_cdsOfAccessScheme_eq {Secret Key Party : ℕ → Type}
    {Share : ∀ n, Party n → Type} [∀ n, Fintype (Party n)]
    (S : ∀ n, AccessScheme (Secret n) (Key n) (Party n) (Share n))
    (P : ∀ n, PMF (Key n)) (x : ∀ n, Party n → Bool) (s₀ s₁ : ∀ n, Secret n) (b : Bool)
    (D : ∀ n, (∀ i, Option (Share n i)) → Game) (n : ℕ) :
    cdsMsgGame (fun k => cdsOfAccessScheme (S k) (P k)) x s₀ s₁ b D n =
      accessSchemeViewGame S P (fun k => cdsActiveCoalition (x k)) s₀ s₁ b
        (fun k v => D k (cdsLiftView (x k) v)) n := by
  cases b <;>
    simp only [cdsMsgGame, accessSchemeViewGame, shareViewGame, Bool.false_eq_true, ↓reduceIte,
      msgDist_cdsOfAccessScheme_eq, AccessScheme.viewDist, PMF.bind_map, Function.comp_def]

/-- Commutation of `cdsPredictGame` on `cdsOfAccessScheme` with `accessSchemePredictGame` from
`AccessStructure.Concrete` along `cdsLiftView`. -/
theorem cdsPredictGame_cdsOfAccessScheme_eq {Secret Key Party : ℕ → Type}
    {Share : ∀ n, Party n → Type} [∀ n, Fintype (Party n)]
    [∀ n, Fintype (Secret n)] [∀ n, Nonempty (Secret n)] [∀ n, DecidableEq (Secret n)]
    (S : ∀ n, AccessScheme (Secret n) (Key n) (Party n) (Share n))
    (P : ∀ n, PMF (Key n)) (x : ∀ n, Party n → Bool)
    (A : ∀ n, (∀ i, Option (Share n i)) → ProbComp (Secret n)) (n : ℕ) :
    cdsPredictGame (fun k => cdsOfAccessScheme (S k) (P k)) x A n =
      accessSchemePredictGame S P (fun k => cdsActiveCoalition (x k))
        (fun k v => A k (cdsLiftView (x k) v)) n := by
  simp only [cdsPredictGame, accessSchemePredictGame, msgDist_cdsOfAccessScheme_eq,
    AccessScheme.viewDist, PMF.bind_map, Function.comp_def]

/-- **Conditional Forward Transfer Helper (`AccessScheme` → `CDSScheme`)**: conditioned on an
`accessSchemeViewGame` bound `hview` and a caller-supplied admissibility premise `hwithin` mapping
each `TargetWithin` adversary `D` along `cdsLiftView` into `ViewWithin` at resource `mapRes n r`,
transfers the `Game.IndistinguishableWithin` bound to `cdsMsgGame` on `cdsOfAccessScheme` via
`Game.IndistinguishableWithin.of_reduction`. -/
theorem cdsOfAccessScheme_indistinguishableWithin_of_view
    {Secret Key Party : ℕ → Type} {Share : ∀ n, Party n → Type}
    {ViewResource TargetResource : Type*} [∀ n, Fintype (Party n)]
    (S : ∀ n, AccessScheme (Secret n) (Key n) (Party n) (Share n))
    (P : ∀ n, PMF (Key n)) (x : ∀ n, Party n → Bool) (s₀ s₁ : ∀ n, Secret n)
    {ViewWithin : ℕ → ViewResource →
      (∀ n, ((i : cdsActiveCoalition (x n)) → Share n i.val) → Game) → Prop}
    {TargetWithin : ℕ → TargetResource →
      (∀ n, (∀ i, Option (Share n i)) → Game) → Prop}
    {ε : ℕ → ViewResource → ℝ≥0}
    (hview : Game.IndistinguishableWithin
      (accessSchemeViewGame S P (fun k => cdsActiveCoalition (x k)) s₀ s₁ false)
      (accessSchemeViewGame S P (fun k => cdsActiveCoalition (x k)) s₀ s₁ true)
      ViewWithin ε)
    (mapRes : ℕ → TargetResource → ViewResource)
    (hwithin : ∀ n r D, TargetWithin n r D →
      ViewWithin n (mapRes n r) (fun k v => D k (cdsLiftView (x k) v))) :
    Game.IndistinguishableWithin
      (cdsMsgGame (fun k => cdsOfAccessScheme (S k) (P k)) x s₀ s₁ false)
      (cdsMsgGame (fun k => cdsOfAccessScheme (S k) (P k)) x s₀ s₁ true)
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hview.of_reduction (fun D k v => D k (cdsLiftView (x k) v))
      mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin fun n r D _ => by
        simp only [cdsMsgGame_cdsOfAccessScheme_eq, one_mul, add_zero, le_refl]

/-- Concrete zero-advantage message privacy for `cdsOfAccessScheme` on unauthorized inputs
`¬ accessPred (S n).access (x n)` under allowed sources `P n ∈ (S n).sources`, obtained directly
from `accessSchemeView_indistinguishableWithin`. -/
theorem cdsOfAccessScheme_indistinguishableWithin {Secret Key Party : ℕ → Type}
    {Share : ∀ n, Party n → Type} {Resource : Type*} [∀ n, Fintype (Party n)]
    (S : ∀ n, AccessScheme (Secret n) (Key n) (Party n) (Share n))
    (P : ∀ n, PMF (Key n)) (hP : ∀ n, P n ∈ (S n).sources)
    (x : ∀ n, Party n → Bool) (hx : ∀ n, ¬ accessPred (S n).access (x n))
    (s₀ s₁ : ∀ n, Secret n)
    (Within : ℕ → Resource → (∀ n, (∀ i, Option (Share n i)) → Game) → Prop) :
    Game.IndistinguishableWithin
      (cdsMsgGame (fun k => cdsOfAccessScheme (S k) (P k)) x s₀ s₁ false)
      (cdsMsgGame (fun k => cdsOfAccessScheme (S k) (P k)) x s₀ s₁ true)
      Within (fun _ _ => 0) :=
  cdsOfAccessScheme_indistinguishableWithin_of_view S P x s₀ s₁
    (accessSchemeView_indistinguishableWithin S P (fun k => cdsActiveCoalition (x k)) hP hx s₀ s₁
      fun _ _ _ => True)
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- Concrete `|Secret n|⁻¹` uniform-secret prediction bound for `cdsOfAccessScheme` on
unauthorized inputs under allowed sources, obtained from `accessSchemePredict_succWithin`. -/
theorem cdsOfAccessScheme_predict_succWithin {Secret Key Party : ℕ → Type}
    {Share : ∀ n, Party n → Type} {Resource : Type*} [∀ n, Fintype (Party n)]
    [∀ n, Fintype (Secret n)] [∀ n, Nonempty (Secret n)] [∀ n, DecidableEq (Secret n)]
    (S : ∀ n, AccessScheme (Secret n) (Key n) (Party n) (Share n))
    (P : ∀ n, PMF (Key n)) (hP : ∀ n, P n ∈ (S n).sources)
    (x : ∀ n, Party n → Bool) (hx : ∀ n, ¬ accessPred (S n).access (x n))
    (Within : ℕ → Resource → (∀ n, (∀ i, Option (Share n i)) → ProbComp (Secret n)) → Prop) :
    Game.SuccWithin (cdsPredictGame (fun k => cdsOfAccessScheme (S k) (P k)) x) Within
      (fun n _ => (Fintype.card (Secret n) : ℝ≥0)⁻¹) := by
  have hred :
      Game.SuccWithin (cdsPredictGame (fun k => cdsOfAccessScheme (S k) (P k)) x) Within
        (fun n _ => 1 * (Fintype.card (Secret n) : ℝ≥0)⁻¹ + 0) :=
    (accessSchemePredict_succWithin (Resource := Unit) S P (fun k => cdsActiveCoalition (x k))
      hP hx fun _ _ _ => True).of_reduction
        (fun (A : ∀ k, (∀ i, Option (Share k i)) → ProbComp (Secret k)) k v =>
          A k (cdsLiftView (x k) v))
        (fun _ _ => ()) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ _ => trivial)
        fun n r A _ => by
          rw [cdsPredictGame_cdsOfAccessScheme_eq, one_mul, add_zero]
  simpa only [one_mul, add_zero] using hred

private theorem viewDistOf_cds_eq_map_restrict {Secret Party R : Type*}
    {M : Party → Type*} [DecidableEq Party]
    (cds : CDSScheme Party (fun _ => Bool) M Secret R) (I : Finset Party) (s : Secret) :
    AccessStructure.viewDistOf cds.randDist (fun r s' i => cds.enc i true s' r) I s =
      (cds.msgDist (fun i => decide (i ∈ I)) s).map I.restrict := by
  rw [AccessStructure.viewDistOf, CDSScheme.msgDist, PMF.map_comp]
  refine congrArg cds.randDist.map (funext fun r => funext fun i => ?_)
  simp only [Function.comp_def, Finset.restrict, CDSScheme.msg, decide_eq_true i.property]

private theorem viewDist_accessSchemeOfCDS_eq {Secret Party R : Type*}
    {M : Party → Type*} [Fintype Party] [DecidableEq Party]
    (A : AccessStructure Party) (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i) (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A)) (hpriv : cds.IsPrivate (accessPred A))
    (I : Finset Party) (s : Secret) :
    (accessSchemeOfCDS A cds bot hsilent hcorr hpriv).viewDist
        (restrictSupport cds.randDist) I s =
      (cds.msgDist (fun i => decide (i ∈ I)) s).map I.restrict := by
  rw [← viewDistOf_cds_eq_map_restrict, AccessScheme.viewDist, AccessStructure.viewDistOf]
  simp only [accessSchemeOfCDS_share]
  conv_rhs =>
    rw [AccessStructure.viewDistOf, ← PMF.restrictSupport_map_val cds.randDist, PMF.map_comp]
  rfl

/-- Commutation of `shareViewGame` for a CDS sharing family `fun r s i => cds.enc i true s r` with
`cdsMsgGame` along `Finset.restrict`. -/
theorem shareViewGame_cds_eq {Secret Party R : ℕ → Type} {M : ∀ n, Party n → Type}
    [∀ n, DecidableEq (Party n)]
    (cds : ∀ n, CDSScheme (Party n) (fun _ => Bool) (M n) (Secret n) (R n))
    (I : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, Secret n) (b : Bool)
    (D : ∀ n, ((i : I n) → M n i.val) → Game) (n : ℕ) :
    shareViewGame (fun k r s i => (cds k).enc i true s r)
        (fun k => (cds k).randDist) I s₀ s₁ b D n =
      cdsMsgGame cds (fun k i => decide (i ∈ I k)) s₀ s₁ b
        (fun k m => D k ((I k).restrict m)) n := by
  cases b <;>
    simp only [shareViewGame, cdsMsgGame, Bool.false_eq_true, ↓reduceIte,
      viewDistOf_cds_eq_map_restrict, PMF.bind_map, Function.comp_def]

/-- Commutation of `accessSchemeViewGame` on `accessSchemeOfCDS` with `cdsMsgGame` along
`Finset.restrict`. -/
theorem accessSchemeViewGame_accessSchemeOfCDS_eq {Secret Party R : ℕ → Type}
    {M : ∀ n, Party n → Type} [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
    (A : ∀ n, AccessStructure (Party n))
    (cds : ∀ n, CDSScheme (Party n) (fun _ => Bool) (M n) (Secret n) (R n))
    (bot : ∀ n i, M n i) (hsilent : ∀ n i s r, (cds n).enc i false s r = bot n i)
    (hcorr : ∀ n, (cds n).IsCorrect (accessPred (A n)))
    (hpriv : ∀ n, (cds n).IsPrivate (accessPred (A n)))
    (I : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, Secret n) (b : Bool)
    (D : ∀ n, ((i : I n) → M n i.val) → Game) (n : ℕ) :
    accessSchemeViewGame
        (fun k => accessSchemeOfCDS (A k) (cds k) (bot k) (hsilent k) (hcorr k) (hpriv k))
        (fun k => restrictSupport (cds k).randDist) I s₀ s₁ b D n =
      cdsMsgGame cds (fun k i => decide (i ∈ I k)) s₀ s₁ b
        (fun k m => D k ((I k).restrict m)) n := by
  cases b <;>
    · simp only [accessSchemeViewGame, shareViewGame, cdsMsgGame, Bool.false_eq_true, ↓reduceIte]
      rw [← AccessScheme.viewDist, viewDist_accessSchemeOfCDS_eq, PMF.bind_map]
      rfl

/-- Commutation of `accessSchemePredictGame` on `accessSchemeOfCDS` with `cdsPredictGame` along
`Finset.restrict`. -/
theorem accessSchemePredictGame_accessSchemeOfCDS_eq {Secret Party R : ℕ → Type}
    {M : ∀ n, Party n → Type} [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
    [∀ n, Fintype (Secret n)] [∀ n, Nonempty (Secret n)] [∀ n, DecidableEq (Secret n)]
    (A : ∀ n, AccessStructure (Party n))
    (cds : ∀ n, CDSScheme (Party n) (fun _ => Bool) (M n) (Secret n) (R n))
    (bot : ∀ n i, M n i) (hsilent : ∀ n i s r, (cds n).enc i false s r = bot n i)
    (hcorr : ∀ n, (cds n).IsCorrect (accessPred (A n)))
    (hpriv : ∀ n, (cds n).IsPrivate (accessPred (A n)))
    (I : ∀ n, Finset (Party n))
    (G : ∀ n, ((i : I n) → M n i.val) → ProbComp (Secret n)) (n : ℕ) :
    accessSchemePredictGame
        (fun k => accessSchemeOfCDS (A k) (cds k) (bot k) (hsilent k) (hcorr k) (hpriv k))
        (fun k => restrictSupport (cds k).randDist) I G n =
      cdsPredictGame cds (fun k i => decide (i ∈ I k))
        (fun k m => G k ((I k).restrict m)) n := by
  simp only [accessSchemePredictGame, cdsPredictGame,
    viewDist_accessSchemeOfCDS_eq, PMF.bind_map, Function.comp_def]

/-- **Conditional Backward Transfer Helper (`CDSScheme` → `AccessScheme`)**: conditioned on a
`cdsMsgGame` bound `hcds` and a caller-supplied admissibility premise `hwithin` mapping each
`TargetWithin` adversary `D` along `(I ·).restrict` into `CDSWithin` at resource `mapRes n r`,
transfers `Game.IndistinguishableWithin` across `accessSchemeOfCDS` via
`Game.IndistinguishableWithin.of_reduction`. Since `accessSchemeOfCDS` already assumes exact
`hpriv`, on unauthorized coalitions `accessSchemeView_indistinguishableWithin` directly yields an
unconditional `0` advantage bound. -/
theorem accessSchemeView_indistinguishableWithin_of_cdsMsg
    {Secret Party R : ℕ → Type} {M : ∀ n, Party n → Type}
    {CDSResource TargetResource : Type*} [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
    (A : ∀ n, AccessStructure (Party n))
    (cds : ∀ n, CDSScheme (Party n) (fun _ => Bool) (M n) (Secret n) (R n))
    (bot : ∀ n i, M n i) (hsilent : ∀ n i s r, (cds n).enc i false s r = bot n i)
    (hcorr : ∀ n, (cds n).IsCorrect (accessPred (A n)))
    (hpriv : ∀ n, (cds n).IsPrivate (accessPred (A n)))
    (I : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, Secret n)
    {CDSWithin : ℕ → CDSResource → (∀ n, (∀ i, M n i) → Game) → Prop}
    {TargetWithin : ℕ → TargetResource → (∀ n, ((i : I n) → M n i.val) → Game) → Prop}
    {ε : ℕ → CDSResource → ℝ≥0}
    (hcds : Game.IndistinguishableWithin
      (cdsMsgGame cds (fun k i => decide (i ∈ I k)) s₀ s₁ false)
      (cdsMsgGame cds (fun k i => decide (i ∈ I k)) s₀ s₁ true)
      CDSWithin ε)
    (mapRes : ℕ → TargetResource → CDSResource)
    (hwithin : ∀ n r D, TargetWithin n r D →
      CDSWithin n (mapRes n r) (fun k m => D k ((I k).restrict m))) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame
        (fun k => accessSchemeOfCDS (A k) (cds k) (bot k) (hsilent k) (hcorr k) (hpriv k))
        (fun k => restrictSupport (cds k).randDist) I s₀ s₁ false)
      (accessSchemeViewGame
        (fun k => accessSchemeOfCDS (A k) (cds k) (bot k) (hsilent k) (hcorr k) (hpriv k))
        (fun k => restrictSupport (cds k).randDist) I s₀ s₁ true)
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hcds.of_reduction (fun D k m => D k ((I k).restrict m))
      mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin fun n r D _ => by
        simp only [accessSchemeViewGame_accessSchemeOfCDS_eq, one_mul, add_zero, le_refl]

/-- **Conditional Backward Prediction Transfer Helper (`CDSScheme` → `AccessScheme`)**:
conditioned on a `cdsPredictGame` bound `hcds` and a caller-supplied admissibility premise
`hwithin` mapping each `TargetWithin` predictor `G` along `(I ·).restrict` into `CDSWithin` at
resource `mapRes n r`, transfers `Game.SuccWithin` across `accessSchemeOfCDS` via
`Game.SuccWithin.of_reduction`. Since `accessSchemeOfCDS` already assumes exact `hpriv`, on
unauthorized coalitions `accessSchemePredict_succWithin` directly yields an unconditional
`|Secret n|⁻¹` bound. -/
theorem accessSchemePredict_succWithin_of_cdsPredict
    {Secret Party R : ℕ → Type} {M : ∀ n, Party n → Type}
    {CDSResource TargetResource : Type*} [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
    [∀ n, Fintype (Secret n)] [∀ n, Nonempty (Secret n)] [∀ n, DecidableEq (Secret n)]
    (A : ∀ n, AccessStructure (Party n))
    (cds : ∀ n, CDSScheme (Party n) (fun _ => Bool) (M n) (Secret n) (R n))
    (bot : ∀ n i, M n i) (hsilent : ∀ n i s r, (cds n).enc i false s r = bot n i)
    (hcorr : ∀ n, (cds n).IsCorrect (accessPred (A n)))
    (hpriv : ∀ n, (cds n).IsPrivate (accessPred (A n)))
    (I : ∀ n, Finset (Party n))
    {CDSWithin : ℕ → CDSResource → (∀ n, (∀ i, M n i) → ProbComp (Secret n)) → Prop}
    {TargetWithin : ℕ → TargetResource →
      (∀ n, ((i : I n) → M n i.val) → ProbComp (Secret n)) → Prop}
    {ε : ℕ → CDSResource → ℝ≥0}
    (hcds : Game.SuccWithin (cdsPredictGame cds (fun k i => decide (i ∈ I k))) CDSWithin ε)
    (mapRes : ℕ → TargetResource → CDSResource)
    (hwithin : ∀ n r G, TargetWithin n r G →
      CDSWithin n (mapRes n r) (fun k m => G k ((I k).restrict m))) :
    Game.SuccWithin
      (accessSchemePredictGame
        (fun k => accessSchemeOfCDS (A k) (cds k) (bot k) (hsilent k) (hcorr k) (hpriv k))
        (fun k => restrictSupport (cds k).randDist) I)
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hcds.of_reduction (fun G k m => G k ((I k).restrict m))
      mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin fun n r G _ => by
        simp only [accessSchemePredictGame_accessSchemeOfCDS_eq, one_mul, add_zero, le_refl]

/-- **Unbundled Statistical `CDSScheme` → `SecretSharing` Privacy Transfer**: any
`ε`-statistically private `CDSScheme` for `accessPred A` induces `StatisticallyPrivate A` on its
active sharing family `fun r s i => cds.enc i true s r` over `{cds.randDist}` (without requiring
silence on `false` or correctness), feeding directly into
`SecretSharing.statisticallyPrivate_indistinguishableWithin`. -/
theorem statisticallyPrivate_of_cds {Secret Party R : Type*} {M : Party → Type*}
    [DecidableEq Party] [∀ i, Fintype (M i)] [Fintype Party]
    {A : AccessStructure Party} (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    {ε : ℝ≥0} (hpriv : cds.IsStatisticallyPrivate (accessPred A) ε) :
    StatisticallyPrivate A (SourceClass.singleton cds.randDist)
      (fun r s i => cds.enc i true s r) ε := by
  intro Q hQ I hI s₀ s₁
  rw [Set.mem_singleton_iff.mp hQ, viewDistOf_cds_eq_map_restrict, viewDistOf_cds_eq_map_restrict]
  have hpred : ¬ accessPred A (fun i => decide (i ∈ I)) := by
    simpa only [accessPred, cdsActiveCoalition_decide_mem] using hI
  exact closeTo_coe_iff_dist_le.mp ((hpriv _ s₀ s₁ hpred).map I.restrict)

end AccessSchemeTransfers

/-! ### 4. Sharpness Separations (Non-Silent & Out-of-`sources`) -/

section SharpnessSeparations

/-- **Non-Silent `accessSchemeOfCDS` Sharpness**: dropping `hsilent` from `accessSchemeOfCDS`
fails even for `2`-party `Bool` CDS over uniform randomness. There exist a monotone access structure
`A` authorizing `{0}` and a `CDSScheme` `cds` satisfying `cds.IsCorrect (accessPred A)` and
`cds.IsPrivate (accessPred A)` (by leaking the mask `r` via inactive party `1`'s `false`-message),
yet failing silence for every `bot`, having zero `shareViewGame` advantage on `{0}`, and admitting
no reconstruction map `rec` for `{false, true}` from `fun k s i => cds.enc i true s k`. -/
theorem exists_nonSilent_cds_no_share_reconstruct {Resource : Type*}
    (Within : ℕ → Resource → (∀ _n, ((i : ({0} : Finset (Fin 2))) → Bool) → Game) → Prop) :
    ∃ (A : AccessStructure (Fin 2))
      (cds : CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Bool Bool),
      A.authorized {0} ∧
      cds.IsCorrect (accessPred A) ∧
      cds.IsPrivate (accessPred A) ∧
      (∀ bot : Fin 2 → Bool, ∃ i s r, cds.enc i false s r ≠ bot i) ∧
      Game.IndistinguishableWithin
        (shareViewGame (fun _ r s i => cds.enc i true s r) (fun _ => cds.randDist)
          (fun _ => {0}) (fun _ => false) (fun _ => true) false)
        (shareViewGame (fun _ r s i => cds.enc i true s r) (fun _ => cds.randDist)
          (fun _ => {0}) (fun _ => false) (fun _ => true) true)
        Within (fun _ _ => 0) ∧
      ∀ rec : ((i : ({0} : Finset (Fin 2))) → Bool) → Bool,
        ¬ ((∀ r ∈ cds.randDist.support,
              rec (fun i => cds.enc i.val true false r) = false) ∧
            (∀ r ∈ cds.randDist.support,
              rec (fun i => cds.enc i.val true true r) = true)) := by
  let A : AccessStructure (Fin 2) := AccessStructure.ofSets {{0}}
  let cds : CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Bool Bool :=
    { randDist := PMF.uniformOfFintype Bool
      enc := fun i b s r => if i = 0 then (if b then xor s r else r) else r
      dec := fun _ m => xor (m 0) (m 1) }
  have hauth : A.authorized {0} := ⟨{0}, Set.mem_singleton _, Finset.Subset.rfl⟩
  have hcorr : cds.IsCorrect (accessPred A) := CDSScheme.isCorrect_of_forall _ _ fun x hx s r => by
    obtain ⟨b, hb, hsub⟩ := hx
    rw [Set.mem_singleton_iff.mp hb] at hsub
    have hx0 : x 0 = true := by
      have hmem := hsub (Finset.mem_singleton_self 0)
      simpa only [cdsActiveCoalition, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
    simp only [cds, CDSScheme.msg, hx0, ↓reduceIte, Fin.isValue, one_ne_zero]
    cases s <;> cases r <;> rfl
  have hpriv : cds.IsPrivate (accessPred A) := fun x s s' hx => by
    have hx0 : x 0 = false := by
      cases h0 : x 0
      · rfl
      · exfalso
        exact hx ⟨{0}, Set.mem_singleton _, Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩)⟩
    refine congrArg cds.randDist.map (funext fun r => funext fun i => ?_)
    fin_cases i
    · change (if x 0 = true then xor s r else r) = if x 0 = true then xor s' r else r
      rw [hx0]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rfl
  have hnosilent : ∀ bot : Fin 2 → Bool, ∃ i s r, cds.enc i false s r ≠ bot i := fun bot =>
    ⟨1, false, !(bot 1), by simp [cds]⟩
  have hview :
      AccessStructure.viewDistOf cds.randDist (fun r s i => cds.enc i true s r) {0} false =
        AccessStructure.viewDistOf cds.randDist (fun r s i => cds.enc i true s r) {0} true := by
    ext v
    simp only [AccessStructure.viewDistOf, cds, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
      PMF.uniformOfFintype_apply, Finset.mem_singleton, funext_iff, Subtype.forall,
      Fin.isValue, ↓reduceIte, Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true]
    cases hv : v ⟨0, Finset.mem_singleton_self 0⟩ <;> simp [hv, add_comm]
  have hind : Game.IndistinguishableWithin
      (shareViewGame (fun _ r s i => cds.enc i true s r) (fun _ => cds.randDist)
        (fun _ => {0}) (fun _ => false) (fun _ => true) false)
      (shareViewGame (fun _ r s i => cds.enc i true s r) (fun _ => cds.randDist)
        (fun _ => {0}) (fun _ => false) (fun _ => true) true)
      Within (fun _ _ => 0) := fun _ _ D _ => by
    simp only [shareViewGame, Bool.false_eq_true, ↓reduceIte, hview, Game.advantage_self, le_refl]
  refine ⟨A, cds, hauth, hcorr, hpriv, hnosilent, hind, fun rec ⟨h0, h1⟩ => ?_⟩
  have hrec0 := h0 false (PMF.mem_support_uniformOfFintype _)
  have hrec1 := h1 true (PMF.mem_support_uniformOfFintype _)
  have heq : (fun i : ({0} : Finset (Fin 2)) => cds.enc i.val true false false) =
      fun i : ({0} : Finset (Fin 2)) => cds.enc i.val true true true := by
    ext ⟨i, hi⟩
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    simp [cds]
  rw [heq, hrec1] at hrec0
  exact Bool.false_ne_true hrec0.symm

/-- **Violated-`sources` Sharpness (`cdsOfAccessScheme`)**: `hμ : μ ∈ scheme.sources` in
`cds_of_accessScheme` is essential. There exist an `AccessScheme`, a distribution
`μ ∉ scheme.sources`, and an unauthorized input `x` where `cdsOfAccessScheme scheme μ` remains
exact-correct yet achieves `cdsMsgGame` distinguishing advantage `= 1`. -/
theorem exists_cdsOfAccessScheme_advantage_one_of_notMem_sources :
    ∃ (scheme : AccessScheme Bool Bool (Fin 2) (fun _ => Bool)) (μ : PMF Bool)
      (x : Fin 2 → Bool) (D : ∀ _n : ℕ, (∀ _i : Fin 2, Option Bool) → Game),
      μ ∉ scheme.sources ∧
      (cdsOfAccessScheme scheme μ).IsCorrect (accessPred scheme.access) ∧
      ¬ accessPred scheme.access x ∧
      Game.advantage
        (cdsMsgGame (fun _ => cdsOfAccessScheme scheme μ) (fun _ => x)
          (fun _ => false) (fun _ => true) false D 0)
        (cdsMsgGame (fun _ => cdsOfAccessScheme scheme μ) (fun _ => x)
          (fun _ => false) (fun _ => true) true D 0) = 1 := by
  let scheme : AccessScheme Bool Bool (Fin 2) (fun _ => Bool) :=
    { access := AccessStructure.all (Fin 2)
      sources := SourceClass.singleton (PMF.uniformOfFintype Bool)
      share := fun k s i => if i = 0 then xor s k else k
      reconstruct := fun s v =>
        if h : ∀ i : Fin 2, i ∈ s then xor (v ⟨0, h 0⟩) (v ⟨1, h 1⟩) else false
      correct := fun k s coal hcoal => by
        have h01 : ∀ i : Fin 2, i ∈ coal := hcoal
        simp only [h01, Fin.isValue, one_ne_zero, ↓reduceIte]
        cases s <;> cases k <;> rfl
      view_indist := fun P hP s hs m₀ m₁ => by
        rw [Set.mem_singleton_iff.mp hP]
        obtain ⟨i₀, hi₀⟩ := not_forall.mp hs
        fin_cases i₀
        · have hsub : (fun k (i : s) => if (i : Fin 2) = 0 then xor m₀ k else k) =
              fun k (i : s) => if (i : Fin 2) = 0 then xor m₁ k else k := by
            funext k ⟨i, hi⟩
            fin_cases i
            · exact absurd hi hi₀
            · rfl
          simp only [AccessStructure.viewDistOf, hsub]
        · have h1' : (1 : Fin 2) ∉ s := hi₀
          by_cases h0 : (0 : Fin 2) ∈ s
          · have hs_eq : s = {0} := by
              ext i
              fin_cases i <;> simp [h0, h1']
            subst hs_eq
            ext v
            simp only [AccessStructure.viewDistOf, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
              PMF.uniformOfFintype_apply, funext_iff, Subtype.forall, Finset.mem_singleton,
              Fin.isValue]
            cases m₀ <;> cases m₁ <;> cases v ⟨0, Finset.mem_singleton_self 0⟩ <;> simp [add_comm]
          · have hfun : (fun k (i : s) => if (i : Fin 2) = 0 then xor m₀ k else k) =
                fun k (i : s) => if (i : Fin 2) = 0 then xor m₁ k else k := by
              funext k ⟨i, hi⟩
              fin_cases i
              · exact absurd hi h0
              · exact absurd hi h1'
            simp only [AccessStructure.viewDistOf, hfun] }
  refine ⟨scheme, PMF.pure false, ![true, false],
    fun _ m => PMF.pure (decide (m 0 = some true)), fun hmem => ?_,
    cdsOfAccessScheme_isCorrect scheme _, fun hauth => ?_, ?_⟩
  · have htrue : (2 : ℝ≥0∞)⁻¹ = 0 := by
      simpa only [scheme, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat] using
        (congrArg (fun p : PMF Bool => p true) (Set.mem_singleton_iff.mp hmem)).symm
    norm_num at htrue
  · have h1 := hauth 1
    simp [cdsActiveCoalition] at h1
  · simp only [cdsMsgGame, CDSScheme.msgDist, cdsOfAccessScheme, CDSScheme.msg, scheme,
      PMF.pure_map, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Bool.false_bne, Bool.true_bne, Option.some.injEq, decide_false]
    exact Game.advantage_pure_of_ne Bool.false_ne_true

end SharpnessSeparations

end Cslib.Crypto.Protocols.MPC
