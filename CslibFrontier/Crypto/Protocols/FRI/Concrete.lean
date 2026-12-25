/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete
public import CslibFrontier.Crypto.Protocols.FRI.BatchSoundness
public import CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Query-bounded concrete `Game.SuccWithin` soundness for FRI, Batched FRI, and BCS-FRI

This module packages the `ℝ≥0∞` soundness bounds of `FRI.JohnsonSoundness` and
`FRI.BatchSoundness` into `Cslib.Crypto.Game.SuccWithin` and
`Cslib.Crypto.Game.Indistinguishable` statements over `ℝ≥0` using the query-bounded BCS ROM
concrete interface (`BCSProverBudget`, `WithinBCSProverQueries`, `bcsROMError`, `bcsROMError_mono`,
`bcsROMSoundness_within`, and `negligible_bcsROMError` from
`CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete`), together with `n`-indexed family soundness and a
non-vacuity query-round lower-bound separation (`not_friIOP_interactiveGame_succWithin_lt_half`).

## Main definitions

* `Cslib.Crypto.Protocols.FRI.oneRoundCheatParams`,
  `Cslib.Crypto.Protocols.FRI.oneRoundFarWord`: minimal `ZMod 3` one-round FRI non-vacuity
  instance (`d = 1, m = 0, q = 1, e = 0`).

## Main results

* `Cslib.Crypto.Protocols.FRI.friIOP_interactiveGame_succWithin_of_johnson`: concrete
  `Game.SuccWithin` Johnson interactive soundness bound for `friSmoothIOP`.
* `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_succWithin_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_succWithin_of_johnson`: concrete `Game.SuccWithin`
  compiled BCS-FRI ROM soundness bounds indexed by Merkle digest length `σ` under
  `WithinBCSProverQueries`.
* `Cslib.Crypto.Protocols.FRI.friBatchBCS_romSoundness_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBatchBCS_romSoundness_succWithin_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friBatchBCS_romSoundness_succWithin_of_johnson_eta`: concrete
  `Game.SuccWithin` bounds for compiled batched BCS-FRI (`friSmoothBatchIOP`) under
  `WithinBCSProverQueries` across the Johnson, unique-decoding, and conjecture-free Johnson `η`-gap
  regimes.
* `Cslib.Crypto.Protocols.FRI.friIOP_family_interactiveGame_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_family_romSoundness_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friIOP_family_indistinguishable_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_family_indistinguishable_of_johnson`: `n`-indexed family
  concrete security and asymptotic `Game.Indistinguishable` recovery.
* `Cslib.Crypto.Protocols.FRI.oneRoundFarWord_not_mem`,
  `Cslib.Crypto.Protocols.FRI.not_friIOP_interactiveGame_succWithin_lt_half`: concrete
  non-vacuity separation witnessing a constant prover succeeding with probability `1 / 2` on
  `d = 1, m = 0, q = 1, e = 0`, refuting every admissible `Game.SuccWithin` bound `< 1 / 2`.
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open scoped BigOperators ENNReal NNReal
open Cslib.Code Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability

/-! ### Adapters from `ℝ≥0∞` soundness bounds to `Game.SuccWithin` -/

private theorem friSmoothRBRError_ne_top {F : Type} [Field F] [Fintype F]
    (params : FRISmoothParams F) (e B : ℕ) :
    friSmoothRBRError params e B ≠ ⊤ := by
  rw [friSmoothRBRError]
  exact max_ne_top (by finiteness) (by finiteness)

/-! ### Single-word Smooth FRI (`friSmoothIOP`, `bcsSoundnessGame`) `SuccWithin` -/

section SingleWord

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Explicit-constant Johnson concrete `Game.SuccWithin` interactive soundness of
`friSmoothIOP`. -/
theorem friIOP_interactiveGame_succWithin_of_johnson {Resource : Type*}
    (params : FRISmoothParams F) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIChal F params.d params.q) → Prop) :
    Game.SuccWithin (fun P _ => iopInteractiveGame (friSmoothIOP params) stmt P) Within
      (fun _ _ => Real.toNNReal (friSmoothJohnsonCommitError params mJ) +
        (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / 2 ^ params.d) ^ params.q) := by
  intro _ _ P _
  ennreal_to_nnreal [Game.succProbability, ← ENNReal.ofNNReal_toNNReal] using
    friSmoothIOP_interactiveGame_le_of_johnson params hmJ he hfar P

private theorem friBCS_family_romSoundness_of_rbr {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, FRISmoothParams (F n)) (e B σ : ℕ → ℕ)
    (hrbr : ∀ n, IOPRoundByRoundSoundness (friSmoothIOP (params n))
      ((params n).proximityLang (e n))
      (friSmoothDoomed (params n) (2 ^ (params n).d - e n - 1))
      (friSmoothGoodStep (params n) (2 ^ (params n).d - e n - 1)))
    (hescape : ∀ n, ∀ x ∉ (params n).proximityLang (e n), ∀ pref π,
      friSmoothDoomed (params n) (2 ^ (params n).d - e n - 1) x pref →
      (PMF.uniformOfFintype (FRIChal (F n) (params n).d (params n).q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep (params n) (2 ^ (params n).d - e n - 1) x pref π c} ≤
      friSmoothRBRError (params n) (e n) (B n))
    (encSym : ∀ n, F n → List Bool) (decSym : ∀ n, List Bool → F n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n)) :
    Game.SuccWithin
      (fun (P : ∀ n, OracleComp (BCSROMSpec (OracleTable (params n).d (F n))
            (FRIChal (F n) (params n).d (params n).q))
          (OracleTable (params n).d (F n) × BCSProof ((params n).m + 1) (F n))) n =>
        bcsSoundnessGame (friSmoothIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n))
      (WithinBCSProverQueries (fun n => friSmoothIOP (params n)) encSym)
      (fun n b => bcsROMError ((params n).m + 1) (σ n)
        (Fintype.card (FRIChal (F n) (params n).d (params n).q)) b.fsQueries
        (b.mtQueries + b.verQueries) ((friSmoothRBRError (params n) (e n) (B n)).toNNReal)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mp <|
    bcsROMSoundness_within (fun n => friSmoothIOP (params n))
      (fun n => (params n).proximityLang (e n))
      (fun n => friSmoothDoomed (params n) (2 ^ (params n).d - e n - 1))
      (fun n => friSmoothGoodStep (params n) (2 ^ (params n).d - e n - 1))
      hrbr (fun n => (friSmoothRBRError (params n) (e n) (B n)).toNNReal)
      (fun n x hx pref π hd => by
        simpa only [ENNReal.coe_toNNReal (friSmoothRBRError_ne_top (params n) (e n) (B n))] using
          hescape n x hx pref π hd)
      encSym decSym hdec (fun _ => 0) σ

/-- Unconditional concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness in the
unique-decoding regime, indexed by Merkle digest length `σ` and `BCSProverBudget`. -/
theorem friBCS_romSoundness_succWithin_of_unique
    (params : FRISmoothParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp
            (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
          (OracleTable params.d F × BCSProof (params.m + 1) F)) σ =>
        bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothIOP params) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 1) σ
        (Fintype.card (FRIChal F params.d params.q)) b.fsQueries (b.mtQueries + b.verQueries)
        ((friSmoothRBRError params e
          (2 ^ params.d - 2 ^ (params.d - params.firstStepLog))).toNNReal)) :=
  friBCS_family_romSoundness_of_rbr (fun _ => params) (fun _ => e)
    (fun _ => 2 ^ params.d - 2 ^ (params.d - params.firstStepLog)) id
    (fun _ => (friSmoothIOP_rbrSound_of_unique params huniq).1)
    (fun _ => (friSmoothIOP_rbrSound_of_unique params huniq).2)
    (fun _ => encSym) (fun _ => decSym) (fun _ => hdec)

/-- Concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness for an `n`-indexed family of
`FRISmoothParams` instances in the Johnson-bound regime. -/
theorem friBCS_family_romSoundness_succWithin_of_johnson {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, FRISmoothParams (F n)) (e mJ σ : ℕ → ℕ) (hmJ : ∀ n, 1 ≤ mJ n)
    (he : ∀ n, (e n : ℝ) / (2 ^ (params n).d : ℝ) ≤
      1 - Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) -
        Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) / (2 * (mJ n : ℝ)))
    (encSym : ∀ n, F n → List Bool) (decSym : ∀ n, List Bool → F n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n)) :
    Game.SuccWithin
      (fun (P : ∀ n, OracleComp (BCSROMSpec (OracleTable (params n).d (F n))
            (FRIChal (F n) (params n).d (params n).q))
          (OracleTable (params n).d (F n) × BCSProof ((params n).m + 1) (F n))) n =>
        bcsSoundnessGame (friSmoothIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n))
      (WithinBCSProverQueries (fun n => friSmoothIOP (params n)) encSym)
      (fun n b => bcsROMError ((params n).m + 1) (σ n)
        (Fintype.card (FRIChal (F n) (params n).d (params n).q)) b.fsQueries
        (b.mtQueries + b.verQueries)
        ((friSmoothRBRError (params n) (e n)
          (friSmoothJohnsonCommitBound (params n) (mJ n))).toNNReal)) :=
  friBCS_family_romSoundness_of_rbr params e
    (fun n => friSmoothJohnsonCommitBound (params n) (mJ n)) σ
    (fun n => (friSmoothIOP_rbrSound_of_johnson (params n) (hmJ n) (he n)).1)
    (fun n => (friSmoothIOP_rbrSound_of_johnson (params n) (hmJ n) (he n)).2) encSym decSym hdec

/-- Concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness in the Johnson-bound regime,
indexed by Merkle digest length `σ` and `BCSProverBudget`. -/
theorem friBCS_romSoundness_succWithin_of_johnson
    (params : FRISmoothParams F) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp
            (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
          (OracleTable params.d F × BCSProof (params.m + 1) F)) σ =>
        bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothIOP params) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 1) σ
        (Fintype.card (FRIChal F params.d params.q)) b.fsQueries (b.mtQueries + b.verQueries)
        ((friSmoothRBRError params e (friSmoothJohnsonCommitBound params mJ)).toNNReal)) :=
  friBCS_family_romSoundness_succWithin_of_johnson (fun _ => params) (fun _ => e) (fun _ => mJ) id
    (fun _ => hmJ) (fun _ => he) (fun _ => encSym) (fun _ => decSym) (fun _ => hdec)

end SingleWord

/-! ### Batched Smooth FRI (`friSmoothBatchIOP`, `bcsSoundnessGame`) `SuccWithin` -/

private theorem friSmoothBatchRBRError_ne_top {F : Type} [Field F] [Fintype F]
    (params : FRISmoothParams F) (e B : ℕ) (errB : ℝ) :
    friSmoothBatchRBRError params (ENNReal.ofReal errB) e B ≠ ⊤ := by
  rw [friSmoothBatchRBRError]
  exact max_ne_top ENNReal.ofReal_ne_top (friSmoothRBRError_ne_top params e B)

section Batched

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem friBatchBCS_romSoundness_of_rbr
    (params : FRISmoothParams F) (t e : ℕ) (ε_rbr : ℝ≥0)
    (hescape : ∀ stmt ∉ params.batchProximityLang t e, ∀ pref π,
      friSmoothBatchDoomed params t (2 ^ params.d - e - 1) stmt pref →
      (PMF.uniformOfFintype (FRIBatchChal F params.d params.q t)).toOuterMeasure
        {c | ¬ friSmoothBatchGoodStep params t (2 ^ params.d - e - 1) stmt pref π c} ≤
      (ε_rbr : ℝ≥0∞))
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e)
          (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params t) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 2) σ
        (Fintype.card (FRIBatchChal F params.d params.q t)) b.fsQueries
        (b.mtQueries + b.verQueries) ε_rbr) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mp <|
    bcsROMSoundness_within (fun _ => friSmoothBatchIOP params t)
      (fun _ => params.batchProximityLang t e)
      (fun _ => friSmoothBatchDoomed params t (2 ^ params.d - e - 1))
      (fun _ => friSmoothBatchGoodStep params t (2 ^ params.d - e - 1))
      (fun _ => friSmoothBatchIOP_rbrSound params t e)
      (fun _ => ε_rbr) (fun _ => hescape)
      (fun _ => encSym) (fun _ => decSym) (fun _ => hdec) (fun _ => 0) id

omit [DecidableEq F] in
private theorem coe_friSmoothRBRError_eq (params : FRISmoothParams F) (e B : ℕ) :
    friSmoothRBRError params e B =
      ((max ((B : ℝ≥0) / (Fintype.card F : ℝ≥0))
        ((((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / ((2 ^ params.d : ℕ) : ℝ≥0)) ^
          params.q) : ℝ≥0) : ℝ≥0∞) := by
  have hF : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2d : ((2 ^ params.d : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  rw [friSmoothRBRError, ENNReal.coe_max, ENNReal.coe_div hF, ENNReal.coe_pow, ENNReal.coe_div h2d]
  simp only [ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat]

private theorem friSmoothBatchRBREscape_of_johnson
    (params : FRISmoothParams F) (t : ℕ) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ))) :
    ∀ stmt ∉ params.batchProximityLang t e, ∀ pref π,
      friSmoothBatchDoomed params t (2 ^ params.d - e - 1) stmt pref →
      (PMF.uniformOfFintype (FRIBatchChal F params.d params.q t)).toOuterMeasure
        {c | ¬ friSmoothBatchGoodStep params t (2 ^ params.d - e - 1) stmt pref π c} ≤
      friSmoothBatchRBRError params
        (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
          (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
        e (friSmoothJohnsonCommitBound params mJ) :=
  friSmoothBatchRBREscape_of_escape params t (smoothBatchRound0Escape_of_johnson params t hmJ he)
    (weightedCurveGapBound_of_johnson params hmJ he)

/-- Concrete `Game.SuccWithin` compiled batched BCS-FRI ROM soundness in the Johnson-bound regime,
indexed by Merkle digest length `σ` and `BCSProverBudget`, given a symbol decoder `decSym` that is
a left inverse on encoded symbols (`Function.LeftInverse decSym encSym`). -/
theorem friBatchBCS_romSoundness_succWithin_of_johnson
    (params : FRISmoothParams F) (t : ℕ) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e)
          (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params t) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 2) σ
        (Fintype.card (FRIBatchChal F params.d params.q t)) b.fsQueries (b.mtQueries + b.verQueries)
        ((friSmoothBatchRBRError params
          (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          e (friSmoothJohnsonCommitBound params mJ)).toNNReal)) :=
  friBatchBCS_romSoundness_of_rbr params t e _ (fun x hx pref π hd => by
    simpa only [ENNReal.coe_toNNReal (friSmoothBatchRBRError_ne_top params _ _ _)] using
      friSmoothBatchRBREscape_of_johnson params t hmJ he x hx pref π hd) hdec

/-- Concrete `Game.SuccWithin` compiled batched BCS-FRI ROM soundness in the unconditional
unique-decoding regime (`2 * e + params.dim 0 ≤ 2 ^ params.d`), indexed by Merkle digest length
`σ` and `BCSProverBudget`, given a symbol decoder `decSym` that is a left inverse on encoded
symbols (`Function.LeftInverse decSym encSym`). -/
theorem friBatchBCS_romSoundness_succWithin_of_unique
    (params : FRISmoothParams F) (t : ℕ) {e : ℕ}
    (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e)
          (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params t) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 2) σ
        (Fintype.card (FRIBatchChal F params.d params.q t)) b.fsQueries
        (b.mtQueries + b.verQueries)
        (max (((2 ^ params.d : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0))
          ((((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / ((2 ^ params.d : ℕ) : ℝ≥0)) ^ params.q))) :=
  friBatchBCS_romSoundness_of_rbr params t e _ (fun x hx pref π hd => by
    refine (friSmoothBatchRBREscape_of_escape params t
      (smoothBatchRound0Escape_of_unique params t huniq)
      (weightedCurveGapBound_of_unique params huniq) x hx pref π hd).trans ?_
    have hF : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h1 : (2 ^ params.d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
        ((((2 ^ params.d : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div hF, ENNReal.coe_natCast, ENNReal.coe_natCast, Nat.cast_pow,
        Nat.cast_ofNat]
    rw [friSmoothBatchRBRError, coe_friSmoothRBRError_eq, h1, ENNReal.coe_max, ENNReal.coe_max]
    exact max_le (le_max_left _ _) (max_le
      ((ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _))).trans (le_max_left _ _))
      (le_max_right _ _))) hdec

/-- Concrete `Game.SuccWithin` compiled batched BCS-FRI ROM soundness in the conjecture-free
Johnson `η`-gap regime (`0 < η`, `(e : ℝ) / 2 ^ d ≤ 1 - √ρ - η`), indexed by Merkle digest length
`σ` and `BCSProverBudget`, given a symbol decoder `decSym` that is a left inverse on encoded
symbols (`Function.LeftInverse decSym encSym`). -/
theorem friBatchBCS_romSoundness_succWithin_of_johnson_eta
    (params : FRISmoothParams F) (t : ℕ) {e : ℕ} {η : ℝ} (hη : 0 < η)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) - η)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e)
          (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params t) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 2) σ
        (Fintype.card (FRIBatchChal F params.d params.q t)) b.fsQueries
        (b.mtQueries + b.verQueries)
        (max (Real.toNNReal (115200 * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (η ^ 6) * (Fintype.card F : ℝ))))
          (max ((friSmoothJohnsonEtaCommitBound params η : ℝ≥0) / (Fintype.card F : ℝ≥0))
            ((((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / ((2 ^ params.d : ℕ) : ℝ≥0)) ^
              params.q)))) :=
  friBatchBCS_romSoundness_of_rbr params t e _ (fun x hx pref π hd => by
    refine (friSmoothBatchRBREscape_of_escape params t
      (smoothBatchRound0Escape_of_johnson_eta params t hη he)
      (weightedCurveGapBound_of_johnson_eta params hη he) x hx pref π hd).trans_eq ?_
    rw [friSmoothBatchRBRError, coe_friSmoothRBRError_eq, ENNReal.coe_max]
    rfl) hdec

end Batched

/-! ### `n`-Indexed FRI Families and Asymptotic `Game.Indistinguishable` Recovery -/

section AsymptoticFamily

/-- Concrete `Game.SuccWithin` interactive soundness for an `n`-indexed family of `friSmoothIOP`
instances in the Johnson-bound regime. -/
theorem friIOP_family_interactiveGame_succWithin_of_johnson {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {Resource : Type*} (params : ∀ n, FRISmoothParams (F n)) (e mJ : ℕ → ℕ)
    (hmJ : ∀ n, 1 ≤ mJ n)
    (he : ∀ n, (e n : ℝ) / (2 ^ (params n).d : ℝ) ≤
      1 - Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) -
        Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) / (2 * (mJ n : ℝ)))
    (stmt : ∀ n, OracleTable (params n).d (F n))
    (hfar : ∀ n, stmt n ∉ (params n).proximityLang (e n))
    (Within : ℕ → Resource →
      (∀ n, InteractiveIOPProver (params n).d (F n)
        (FRIChal (F n) (params n).d (params n).q)) → Prop) :
    Game.SuccWithin
      (fun (P : ∀ n, InteractiveIOPProver (params n).d (F n)
          (FRIChal (F n) (params n).d (params n).q)) n =>
        iopInteractiveGame (friSmoothIOP (params n)) (stmt n) (P n))
      Within
      (fun n _ => Real.toNNReal (friSmoothJohnsonCommitError (params n) (mJ n)) +
        (((2 ^ (params n).d - e n - 1 : ℕ) : ℝ≥0) / 2 ^ (params n).d) ^ (params n).q) := by
  intro n _ P _
  ennreal_to_nnreal [Game.succProbability, ← ENNReal.ofNNReal_toNNReal] using
    friSmoothIOP_interactiveGame_le_of_johnson (params n) (hmJ n) (he n) (hfar n) (P n)

/-- Asymptotic `Game.Indistinguishable` recovery against `PMF.pure false` for an `n`-indexed
`friSmoothIOP` family whenever the Johnson commit and query error terms decay negligibly in `n`. -/
theorem friIOP_family_indistinguishable_of_johnson {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, FRISmoothParams (F n)) (e mJ : ℕ → ℕ)
    (hmJ : ∀ n, 1 ≤ mJ n)
    (he : ∀ n, (e n : ℝ) / (2 ^ (params n).d : ℝ) ≤
      1 - Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) -
        Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) / (2 * (mJ n : ℝ)))
    (stmt : ∀ n, OracleTable (params n).d (F n))
    (hfar : ∀ n, stmt n ∉ (params n).proximityLang (e n))
    (hneg : Negligible fun n =>
      Real.toNNReal (friSmoothJohnsonCommitError (params n) (mJ n)) +
        (((2 ^ (params n).d - e n - 1 : ℕ) : ℝ≥0) / 2 ^ (params n).d) ^ (params n).q) :
    Game.Indistinguishable
      (fun (P : ∀ n, InteractiveIOPProver (params n).d (F n)
          (FRIChal (F n) (params n).d (params n).q)) n =>
        iopInteractiveGame (friSmoothIOP (params n)) (stmt n) (P n))
      (fun _ _ => PMF.pure false) (fun _ => True) :=
  Game.SuccWithin.indistinguishable_pure_false (fun (_ : ℕ → Unit) => True)
    (friIOP_family_interactiveGame_succWithin_of_johnson params e mJ hmJ he stmt hfar
      (fun _ (_ : Unit) _ => True))
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
    (fun _ _ => hneg)

private theorem inv_card_friChal_le_friRBRError_toNNReal {F : Type} [Field F] [Fintype F]
    (params : FRISmoothParams F) (hd : 0 < params.d) (e mJ : ℕ) :
    (Fintype.card (FRIChal F params.d params.q) : ℝ≥0)⁻¹ ≤
      (friSmoothRBRError params e (friSmoothJohnsonCommitBound params mJ)).toNNReal := by
  have hdim_pos : 0 < params.dim 0 := params.one_le_dim 0
  have hdim_le : params.dim 0 ≤ 2 ^ params.d := by
    simpa only [FRISmoothParams.domainSize, FRISmoothParams.cumLog, friCumLog_zero,
      Nat.sub_zero] using params.dim_le_domainSize (Nat.zero_le params.m)
  have hfirst_pos : 1 ≤ params.firstStepLog := by
    dsimp only [FRISmoothParams.firstStepLog]
    split_ifs with hm
    · exact params.hstepPos ⟨0, hm⟩
    · exact le_rfl
  have hdrop_pos : 0 < 2 ^ params.d - 2 ^ (params.d - params.firstStepLog) :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega))
  have hB : 1 ≤ friSmoothJohnsonCommitBound params mJ :=
    (Nat.le_div_iff_mul_le hdim_pos).mpr <| by
      rw [one_mul]
      calc params.dim 0 ≤ 2 ^ params.d := hdim_le
        _ ≤ (2 ^ params.d) ^ 2 := Nat.le_self_pow (by decide) _
        _ ≤ 1800 * (mJ + 1) ^ 6 * (2 ^ params.d - 2 ^ (params.d - params.firstStepLog)) *
            (2 ^ params.d) ^ 2 :=
          Nat.le_mul_of_pos_left _ (by positivity)
  have hcard : Fintype.card F ≤ Fintype.card (FRIChal F params.d params.q) := by
    rw [card_friChal]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hnn : (Fintype.card (FRIChal F params.d params.q) : ℝ≥0)⁻¹ ≤
      (friSmoothJohnsonCommitBound params mJ : ℝ≥0) / (Fintype.card F : ℝ≥0) := by
    rw [← one_div]
    exact div_le_div₀ (by positivity) (by exact_mod_cast hB) (by positivity)
      (by exact_mod_cast hcard)
  have := friSmoothRBRError_ne_top params e (friSmoothJohnsonCommitBound params mJ)
  have hmax : (friSmoothJohnsonCommitBound params mJ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
      friSmoothRBRError params e (friSmoothJohnsonCommitBound params mJ) := le_max_left _ _
  ennreal_to_nnreal at hmax
  exact hnn.trans hmax

private theorem exists_isCostBounded_of_bind {ι : Type} {spec : OracleSpec ι}
    (hne : ∀ q, Nonempty (spec q)) {α β : Type} {cost : ι → ℕ}
    {p : OracleComp spec α} {next : α → OracleComp spec β} {B : ℕ}
    (h : IsCostBounded cost (p >>= next) B) :
    ∃ a : α, IsCostBounded cost (next a) B := by
  induction p generalizing B with
  | pure a => exact ⟨a, h⟩
  | liftBind q cont ih =>
    obtain ⟨_, hcont⟩ := IsCostBounded.liftBind_iff.mp h
    obtain ⟨d⟩ := hne q
    obtain ⟨a, ha⟩ := ih d (hcont d)
    exact ⟨a, ha.mono (Nat.sub_le _ _)⟩

private theorem isCostBounded_of_liftLeft {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {α : Type} {cost : ι₁ ⊕ ι₂ → ℕ}
    {program : OracleComp spec₁ α} {B : ℕ}
    (h : IsCostBounded cost (OracleComp.liftLeft (spec₂ := spec₂) program) B) :
    IsCostBounded (fun q => cost (.inl q)) program B := by
  induction program generalizing B with
  | pure a => exact .pure a B
  | liftBind q cont ih =>
    have hq : PFunctor.FreeM.liftBind q cont = OracleComp.query q >>= cont := rfl
    rw [hq, OracleComp.liftLeft_bind, OracleComp.liftLeft_query] at h
    have hq' : OracleComp.query (spec := spec₁ ⊕ₒ spec₂) (Sum.inl q) >>=
        (fun x => OracleComp.liftLeft (spec₂ := spec₂) (cont x)) =
        PFunctor.FreeM.liftBind (Sum.inl q : ι₁ ⊕ ι₂) fun x =>
          OracleComp.liftLeft (spec₂ := spec₂) (cont x) := rfl
    rw [hq'] at h
    obtain ⟨hle, hcont⟩ := IsCostBounded.liftBind_iff.mp h
    exact IsCostBounded.liftBind_iff.mpr ⟨hle, fun a => ih a (hcont a)⟩

private theorem isCostBounded_of_bind_mem_support {ι : Type} {spec : OracleSpec ι}
    {α β : Type} {cost : ι → ℕ} {p : OracleComp spec α} {next : α → OracleComp spec β}
    {B : ℕ} {a : α}
    (ha : a ∈ p.support) (h : IsCostBounded cost (p >>= next) B) :
    IsCostBounded cost (next a) B := by
  induction p generalizing B with
  | pure a' =>
    simp only [OracleComp.support, OracleComp.supportWith, Set.mem_singleton_iff] at ha
    subst ha
    exact h
  | liftBind q cont ih =>
    obtain ⟨_, hcont⟩ := IsCostBounded.liftBind_iff.mp h
    simp only [OracleComp.support, OracleComp.supportWith, Set.mem_iUnion, Set.mem_univ,
      exists_prop, true_and] at ha
    obtain ⟨r, hr⟩ := ha
    exact (ih r hr (hcont r)).mono (Nat.sub_le _ _)

private theorem isCostBounded_merkleVerifyProg_bind
    {d : ℕ} {root : List Bool} {i : ℕ} {leaf : List Bool} {path : List (List Bool)}
    {next : Bool → OracleComp MerkleHashSpec Bool} {B : ℕ}
    (hg : path.length = d ∧ i < 2 ^ d)
    (h : IsCostBounded (fun _ => 1) (merkleVerifyProg d root i leaf path >>= next) B) :
    1 ≤ B ∧ ∃ b : Bool, IsCostBounded (fun _ => 1) (next b) (B - 1) := by
  simp only [merkleVerifyProg, hg, and_self, ↓reduceIte, merkleRootOfPathProg,
    bind_assoc, pure_bind] at h
  obtain ⟨inputs, hq⟩ := exists_isCostBounded_of_bind (fun _ => ⟨[]⟩) h
  change IsCostBounded (fun _ => 1) (PFunctor.FreeM.liftBind (inputs.headD []) fun x => _) B at hq
  obtain ⟨h1, hcont⟩ := IsCostBounded.liftBind_iff.mp hq
  exact ⟨h1, _, hcont []⟩

private theorem length_zip_le_of_isCostBounded_merkleVerify {r d : ℕ} {Sym : Type}
    (encSym : Sym → List Bool) (roots : Fin r → List Bool) :
    ∀ (qs : List (Fin r × Fin (2 ^ d))) (ops : List (MerkleOpening Sym))
      {next : List Bool → OracleComp MerkleHashSpec Bool} {B : ℕ} {checks : List Bool},
      checks ∈ OracleComp.support ((qs.zip ops).mapM fun ((j, idx), ⟨val, path⟩) =>
        merkleVerifyProg d (roots j) idx.val (encSym val) path) →
      checks.all id = true →
      IsCostBounded (fun _ => 1)
        (((qs.zip ops).mapM fun ((j, idx), ⟨val, path⟩) =>
          merkleVerifyProg d (roots j) idx.val (encSym val) path) >>= next) B →
      (qs.zip ops).length ≤ B
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | _ :: _, [], _, _, _, _, _, _ => Nat.zero_le _
  | q :: qs', op :: ops', next, B, checks, hsupp, hall, h => by
    simp only [List.zip_cons_cons, List.mapM_cons, bind_assoc] at h
    simp only [List.zip_cons_cons, List.mapM_cons, OracleComp.mem_supportWith_bind_iff] at hsupp
    obtain ⟨c, hc, cs, hcs, hret⟩ := hsupp
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hret
    subst hret
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
    rcases hall with ⟨rfl, hcs_all⟩
    have hg : op.path.length = d ∧ q.2.val < 2 ^ d := by
      by_contra hng
      simp only [merkleVerifyProg, hng, ↓reduceIte, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hc
      cases hc
    obtain ⟨h1, b, hb⟩ := isCostBounded_merkleVerifyProg_bind hg h
    have hrest := length_zip_le_of_isCostBounded_merkleVerify encSym roots qs' ops' hcs hcs_all hb
    simp only [List.zip_cons_cons, List.length_cons]
    omega

private theorem bcsSoundnessGame_friIOP_eq_zero_of_lt {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (params : FRISmoothParams F) (encSym : F → List Bool)
    (lang : Set (OracleTable params.d F))
    (P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
      (OracleTable params.d F × BCSProof (params.m + 1) F))
    (σ q_V : ℕ)
    (hP_V : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM (friSmoothIOP params) encSym x prf) q_V)
    (hq : q_V < params.proofOracleQueries) :
    bcsSoundnessGame (friSmoothIOP params) encSym lang P σ true = 0 := by
  by_contra hne
  have hsupp : true ∈ (bcsSoundnessGame (friSmoothIOP params) encSym lang P σ).support :=
    (PMF.mem_support_iff _ _).mpr hne
  rw [bcsSoundnessGame, PMF.mem_support_map_iff] at hsupp
  obtain ⟨⟨b, st'⟩, hrun, hb⟩ := hsupp
  dsimp only at hb
  subst hb
  have hprog := OracleComp.mem_supportWith_of_mem_support_runWith _
    (fun _ _ _ _ _ => Set.mem_univ _) hrun
  rw [bcsSoundnessProg, OracleComp.mem_supportWith_bind_iff] at hprog
  obtain ⟨⟨x, prf⟩, hP_mem, hbind⟩ := hprog
  rw [OracleComp.mem_supportWith_bind_iff] at hbind
  obtain ⟨ok, hV_supp, hret⟩ := hbind
  simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hret
  cases ok
  · simp only [Bool.and_false] at hret
    cases hret
  rw [bcsVerifyROM, OracleComp.mem_supportWith_bind_iff] at hV_supp
  obtain ⟨chals, hch_supp, hopen_supp⟩ := hV_supp
  have hopen_cost := isCostBounded_of_bind_mem_support hch_supp (hP_V x prf hP_mem)
  have hunit : IsCostBounded (fun _ => 1)
      (bcsVerifyOpeningsProg (friSmoothIOP params) encSym x prf chals) q_V := by
    simpa [bcsMTCost] using isCostBounded_of_liftLeft hopen_cost
  change true ∈ OracleComp.support (OracleComp.liftLeft _) at hopen_supp
  rw [OracleComp.support_liftLeft] at hopen_supp
  by_cases hlen : prf.openings.length = ((friSmoothIOP params).queries x chals).length
  · simp only [bcsVerifyOpeningsProg, hlen, ↓reduceIte] at hopen_supp hunit
    rw [OracleComp.mem_supportWith_bind_iff] at hopen_supp
    obtain ⟨checks, hchecks_supp, hdec⟩ := hopen_supp
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hdec
    have hchecks_all : checks.all id = true := (Bool.and_eq_true_iff.mp hdec.symm).1
    have hzip := length_zip_le_of_isCostBounded_merkleVerify encSym prf.roots
      ((friSmoothIOP params).queries x chals) prf.openings hchecks_supp hchecks_all hunit
    rw [List.length_zip, hlen, min_self, length_friSmoothIOP_queries] at hzip
    omega
  · simp only [bcsVerifyOpeningsProg, hlen, ↓reduceIte, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hopen_supp
    cases hopen_supp

/-- Universal asymptotic `Game.Indistinguishable` recovery against `PMF.pure false` for compiled
`n`-indexed BCS-FRI ROM provers with polynomially bounded Fiat–Shamir and Merkle query budgets. -/
theorem friBCS_family_indistinguishable_of_johnson {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, FRISmoothParams (F n)) (e mJ σ : ℕ → ℕ) (hmJ : ∀ n, 1 ≤ mJ n)
    (he : ∀ n, (e n : ℝ) / (2 ^ (params n).d : ℝ) ≤
      1 - Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) -
        Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) / (2 * (mJ n : ℝ)))
    (encSym : ∀ n, F n → List Bool) (decSym : ∀ n, List Bool → F n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n))
    (hε : Negligible fun n =>
      (friSmoothRBRError (params n) (e n)
        (friSmoothJohnsonCommitBound (params n) (mJ n))).toNNReal)
    (hσ : Negligible fun n => (((2 ^ σ n : ℕ) : ℝ≥0)⁻¹)) :
    Game.Indistinguishable
      (fun P n =>
        bcsSoundnessGame (friSmoothIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n))
      (fun _ _ => PMF.pure false)
      (fun P => ∃ t_FS t_MT q_V : ℕ → ℕ,
        PolynomiallyBounded t_FS ∧ PolynomiallyBounded t_MT ∧ PolynomiallyBounded q_V ∧
        ∀ n, WithinBCSProverQueries (fun k => friSmoothIOP (params k)) encSym n
          ⟨t_FS n, t_MT n, q_V n⟩ P) := by
  rw [Game.indistinguishable_pure_false_iff]
  rintro P ⟨t_FS, t_MT, q_V, hFS, hMT, hqV, hP⟩
  let ε_rbr : ℕ → ℝ≥0 := fun n =>
    (friSmoothRBRError (params n) (e n)
      (friSmoothJohnsonCommitBound (params n) (mJ n))).toNNReal
  have hlt1 : ∀ᶠ n in Filter.atTop, ε_rbr n < 1 := by
    have ht0 : Filter.Tendsto ε_rbr Filter.atTop (nhds 0) := by
      simpa [ε_rbr] using hε 0
    exact ht0.eventually (Iio_mem_nhds one_pos)
  have hq_pos : ∀ᶠ n in Filter.atTop, 1 ≤ (params n).q := by
    filter_upwards [hlt1] with n hn
    refine Nat.pos_of_ne_zero fun hqeq => not_le_of_gt hn ?_
    have hle : (1 : ℝ≥0∞) ≤
        friSmoothRBRError (params n) (e n) (friSmoothJohnsonCommitBound (params n) (mJ n)) := by
      dsimp only [friSmoothRBRError]
      rw [hqeq, pow_zero]
      exact le_max_right _ _
    simpa only [ε_rbr, ENNReal.toNNReal_one] using
      ENNReal.toNNReal_mono (friSmoothRBRError_ne_top (params n) (e n) _) hle
  have hbound : ∀ᶠ n in Filter.atTop,
      Game.succProbability
        (bcsSoundnessGame (friSmoothIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n)) ≤
      bcsROMError (q_V n) (σ n) (Fintype.card (FRIChal (F n) (params n).d (params n).q))
        (t_FS n) (t_MT n + q_V n) (ε_rbr n) := by
    filter_upwards [hq_pos] with n hqn
    by_cases hm_le : (params n).m + 1 ≤ q_V n
    · have hsucc := friBCS_family_romSoundness_succWithin_of_johnson params e mJ σ hmJ he encSym
        decSym hdec n ⟨t_FS n, t_MT n, q_V n⟩ P (hP n)
      exact hsucc.trans (bcsROMError_mono hm_le le_rfl Fintype.card_pos le_rfl le_rfl le_rfl le_rfl)
    · have hlt_q : q_V n < (params n).proofOracleQueries :=
        (not_le.mp hm_le).trans_le <| (Nat.add_le_add (Nat.le_add_left _ _) (by decide)).trans <|
          (Nat.le_mul_of_pos_left (params n).singleRepQueries hqn).trans (Nat.le_add_left _ _)
      have hzero := bcsSoundnessGame_friIOP_eq_zero_of_lt (params n) (encSym n)
        ((params n).proximityLang (e n)) (P n) (σ n) (q_V n) (hP n).2.2 hlt_q
      simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, zero_le]
  have hd_pos : ∀ n, 0 < (params n).d := fun n => Nat.pos_of_ne_zero fun hdeq => by
    have hdim1 : (params n).dim 0 = 1 := le_antisymm
      (by simpa [FRISmoothParams.domainSize, hdeq] using (params n).dim_le_domainSize (by omega))
      ((params n).one_le_dim 0)
    have hen := he n
    simp only [hdeq, hdim1, pow_zero, div_one, Nat.cast_one, Real.sqrt_one, sub_self,
      zero_sub] at hen
    have hmJ_pos : (0 : ℝ) < (mJ n : ℝ) := mod_cast hmJ n
    linarith [Nat.cast_nonneg (α := ℝ) (e n), (by positivity : (0 : ℝ) < 1 / (2 * (mJ n : ℝ)))]
  exact negligible_of_eventually_le
    (negligible_bcsROMError (cardC := fun n =>
        ⟨Fintype.card (FRIChal (F n) (params n).d (params n).q), Fintype.card_pos⟩)
      hqV hFS (hMT.add hqV) hε
      (negligible_of_le hε fun n =>
        inv_card_friChal_le_friRBRError_toNNReal (params n) (hd_pos n) (e n) (mJ n))
      hσ)
    hbound

end AsymptoticFamily

/-! ### Non-vacuity lower-bound witness for `friSmoothIOP` (`q = 1`, probability `1 / 2`) -/

section NonVacuity

namespace NonVacuity
/-- Primality witness for `ZMod 3` in the one-round FRI non-vacuity example. -/
scoped instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
end NonVacuity

open scoped NonVacuity

/-- Toy `d = 1, m = 0, kFinal = 1, q = 1` FRI parameters over `ZMod 3` for non-vacuity. -/
@[expose] def oneRoundCheatParams : FRISmoothParams (ZMod 3) :=
  FRISmoothParams.binary (d := 1) (m := 0) (kFinal := 1) (q := 1) (g := 1) (ω := 2)
    (hm := by decide) (hkPos := by decide) (hkLe := by decide)
    (hg := by decide) (h2 := by decide)
    (hω := by
      rw [show (2 : ZMod 3) = -1 by decide]
      exact IsPrimitiveRoot.neg_one 3 (by decide))

/-- Non-constant two-point word `![0, 1]` over `ZMod 3` outside
`oneRoundCheatParams.proximityLang 0`. -/
@[expose] def oneRoundFarWord : OracleTable 1 (ZMod 3) :=
  fun i => if i.val = 0 then 0 else 1

/-- Proof that `oneRoundFarWord` is not in the radius-`0` proximity language of
`oneRoundCheatParams`. -/
theorem oneRoundFarWord_not_mem :
    oneRoundFarWord ∉ oneRoundCheatParams.proximityLang 0 := by
  rintro ⟨c, ⟨p, hpdeg, hpeval⟩, hdist⟩
  have heq : oneRoundFarWord = c := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hdist)
  have hp0 : p.degree ≤ 0 :=
    Order.le_of_lt_succ (Polynomial.mem_degreeLT.mp
      (by simpa [oneRoundCheatParams, FRISmoothParams.dim] using hpdeg))
  rw [Polynomial.eq_C_of_degree_le_zero hp0] at hpeval
  have h0 := congrFun (heq ▸ hpeval) 0
  have h1 := congrFun (heq ▸ hpeval) 1
  simp only [FRISmoothParams.eval, cosetEval, LinearMap.pi_apply, Polynomial.leval_apply,
    Polynomial.eval_C] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

private theorem oneRoundCheat_run_eq :
    iopInteractiveGame (friSmoothIOP oneRoundCheatParams) oneRoundFarWord (fun _ => PMF.pure 0) =
      (PMF.uniformOfFintype (Fin 1 → FRIChal (ZMod 3) 1 1)).map fun chals =>
        iopVerify (friSmoothIOP oneRoundCheatParams) oneRoundFarWord chals (fun _ => 0) := by
  have hprover :
      iopInteractiveGame (friSmoothIOP oneRoundCheatParams) oneRoundFarWord (fun _ => PMF.pure 0) =
        iopInteractiveGame (friSmoothIOP oneRoundCheatParams) oneRoundFarWord
          (InteractiveIOPProver.ofCausal (r := 1) fun _ _ =>
            (0 : OracleTable oneRoundCheatParams.d (ZMod 3))) := by
    simp [iopInteractiveGame, oneRoundCheatParams, iopRunRounds, InteractiveIOPProver.ofCausal]
  have hcausal := iopInteractiveGame_ofCausal_eq (friSmoothIOP oneRoundCheatParams) oneRoundFarWord
    (fun (_ : Fin 1) _ => (0 : OracleTable oneRoundCheatParams.d (ZMod 3)))
  exact hprover.trans hcausal

private theorem oneRoundCheat_eval_true :
    iopInteractiveGame (friSmoothIOP oneRoundCheatParams) oneRoundFarWord
        (fun _ => PMF.pure 0) true = (1 / 2 : ℝ≥0∞) := by
  let eval : (Fin 1 → FRIChal (ZMod 3) 1 1) → Bool := fun chals =>
    iopVerify (friSmoothIOP oneRoundCheatParams) oneRoundFarWord chals (fun _ => 0)
  have hcard : Fintype.card (Fin 1 → FRIChal (ZMod 3) 1 1) = 6 := by
    simp [Fintype.card_pi, card_friChal, ZMod.card]
  have hfilt : (Finset.univ.filter fun chals : Fin 1 → FRIChal (ZMod 3) 1 1 =>
      eval chals = true).card = 3 := by
    decide
  rw [oneRoundCheat_run_eq, ← PMF.toOuterMeasure_apply_singleton]
  refine (PMF.toOuterMeasure_map_apply eval _ {true}).trans ?_
  have hpre : eval ⁻¹' {true} = {chals | eval chals = true} := rfl
  rw [hpre, PMF.toOuterMeasure_uniformOfFintype, hcard]
  simpa [Set.mem_ofPred_eq, hfilt, div_eq_mul_inv]
    using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : ((3 : ℝ≥0) / 6 : ℝ≥0) = 1 / 2)

/-- Non-vacuity witness for `friSmoothIOP`: on `d = 1, m = 0, kFinal = 1, q = 1, e = 0` over
`ZMod 3`, the far word `![0, 1] ∉ proximityLang 0` admits a constant prover `fun _ => PMF.pure 0`
passing with probability `1 / 2`, refuting every concrete `Game.SuccWithin` bound admitting that
prover at `(n₀, r₀)` with `ε n₀ r₀ < 1 / 2`. -/
theorem not_friIOP_interactiveGame_succWithin_lt_half {Resource : Type*}
    (Within : ℕ → Resource →
      InteractiveIOPProver 1 (ZMod 3) (FRIChal (ZMod 3) 1 1) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (fun _ => PMF.pure 0)) (hε : ε n₀ r₀ < 1 / 2) :
    ¬ Game.SuccWithin
      (fun (P : InteractiveIOPProver 1 (ZMod 3) (FRIChal (ZMod 3) 1 1)) (_ : ℕ) =>
        iopInteractiveGame (friSmoothIOP oneRoundCheatParams) oneRoundFarWord P)
      Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r₀ (fun _ => PMF.pure 0) hw ?_
  have hhalf : Game.succProbability
      (iopInteractiveGame (friSmoothIOP oneRoundCheatParams) oneRoundFarWord
        (fun _ => PMF.pure 0)) = (1 / 2 : ℝ≥0) := by
    ennreal_to_nnreal [Game.succProbability] using oneRoundCheat_eval_true
  exact hε.trans_eq hhalf.symm

end NonVacuity

end Cslib.Crypto.Protocols.FRI
