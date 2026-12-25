/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.Interactive
public import CslibFrontier.Crypto.Protocols.WHIR.Protocol
public import CslibFrontier.Crypto.Protocols.WHIR.RoundSoundness
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Round-by-Round, Interactive, and BCS-ROM Soundness of Multi-Round WHIR

This module proves end-to-end round-by-round soundness (`IOPRoundByRoundSoundness`), adaptive
interactive soundness (`BCS.iopInteractiveGame_le_sum`), and adaptive two-channel BCS
random-oracle soundness (`BCS.bcsROMSoundness_bound`,
`BCS.bcsROMSoundness_bound_of_prover_verifier`) for the multi-round WHIR IOPP
`Cslib.Crypto.Protocols.WHIR.whirIOP` ([ArnonChiesaFenziYogev2025], EUROCRYPT 2025,
ePrint 2024/1586, locator not verified; [BenSassonChiesaSpooner2016]).

## Main definitions

* `Cslib.Crypto.Protocols.WHIR.whirProximityLang`: Constrained Reed–Solomon proximity language
  at initial agreement threshold `a₀` (equivalent to Hamming distance `≤ |L₀| - a₀` from
  `constrainedRS`).
* `Cslib.Crypto.Protocols.WHIR.whirDoomed`, `Cslib.Crypto.Protocols.WHIR.whirGoodStep`:
  round-by-round doomed-state and good-step predicates across all `3 * M + 1` rounds of `whirIOP`.
* `Cslib.Crypto.Protocols.WHIR.whirRoundEscape`, `Cslib.Crypto.Protocols.WHIR.whirSumError`,
  `Cslib.Crypto.Protocols.WHIR.whirSupRBRError`: per-round, summed interactive, and supremum
  round-by-round escape error budgets.

## Main results

* `Cslib.Crypto.Protocols.WHIR.mem_whirProximityLang_iff_exists_hammingDist_le`: equivalence of
  `whirProximityLang` with Hamming-distance proximity to `constrainedRS`.
* `Cslib.Crypto.Protocols.WHIR.whirDoomed_start_iff`,
  `Cslib.Crypto.Protocols.WHIR.whirDoomed_afterSumcheck_iff`,
  `Cslib.Crypto.Protocols.WHIR.whirDoomed_afterOOD_iff`,
  `Cslib.Crypto.Protocols.WHIR.whirDoomed_final_iff`: clean characterizations of `whirDoomed` at
  each of the four WHIR round types.
* `Cslib.Crypto.Protocols.WHIR.whirIOP_rbrSound`: unconditional `IOPRoundByRoundSoundness`
  invariant for `whirIOP`.
* `Cslib.Crypto.Protocols.WHIR.whirIOP_perRoundEscape_of_mca`: per-round escape probability bounds
  across all four WHIR round types.
* `Cslib.Crypto.Protocols.WHIR.whirIOP_interactiveGame_le_of_mca`,
  `Cslib.Crypto.Protocols.WHIR.whirBCS_romSoundness_bound_of_mca`,
  `Cslib.Crypto.Protocols.WHIR.whirBCS_romSoundness_bound_of_prover_mca`: parametric interactive
  and adaptive two-channel BCS-ROM soundness bounds under per-round `HasRSLineMCA` and list-size
  bounds.
* `Cslib.Crypto.Protocols.WHIR.whirIOP_interactiveGame_le_of_unique`,
  `Cslib.Crypto.Protocols.WHIR.whirBCS_romSoundness_bound_of_unique`: **unconditional**
  unique-decoding interactive and BCS-ROM soundness (OOD collision error vanishes identically).
* `Cslib.Crypto.Protocols.WHIR.whirIOP_interactiveGame_le_beyond_unique`,
  `Cslib.Crypto.Protocols.WHIR.whirBCS_romSoundness_bound_beyond_unique`: **unconditional**
  beyond-unique-decoding interactive and BCS-ROM soundness under `(1 - δ_fold) ^ 3 > ρ_fold`
  (strictly past unique decoding when `ρ_fold < √5 - 2`) paired with Johnson list decoding.

## References

* [G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, *WHIR: Reed–Solomon Proximity Testing with Super-Fast
  Verification*][ArnonChiesaFenziYogev2025] (EUROCRYPT 2025, ePrint 2024/1586, locator not
  verified).
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (locator not verified).
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020] (Theorem 4.1).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.WHIR

open Finset Polynomial Cslib.Code Cslib.Code.LinearCodeIOPP
open Cslib.Crypto.Protocols.FRI Cslib.Crypto.Protocols.BCS Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Transcript Prefix Projection Helpers and Error Budgets -/

section PrefixHelpers

variable {F : Type} [Field F]

/-- Default placeholder challenge in `WHIRChalOf params` used to pad short prefixes. -/
def defaultWHIRChal (params : WHIRParams F) : WHIRChalOf params :=
  ⟨0, fun _ => 0, fun _ => ⟨0, by positivity⟩, 0, fun _ => ⟨0, by positivity⟩⟩

/-- Extract the oracle family `Fin (3 * M + 1) → OracleTable dMax F` from a transcript prefix,
padding indices `≥ pref.length` with the zero table. -/
def prefOracles (params : WHIRParams F)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params)) :
    Fin params.numRounds → OracleTable params.dMax F :=
  fun j => (pref[j.val]?.getD (fun _ => 0, defaultWHIRChal params)).1

/-- Extract the challenge family `Fin (3 * M + 1) → WHIRChalOf params` from a transcript prefix,
padding indices `≥ pref.length` with `defaultWHIRChal`. -/
def prefChals (params : WHIRParams F)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params)) :
    Fin params.numRounds → WHIRChalOf params :=
  fun j => (pref[j.val]?.getD (fun _ => 0, defaultWHIRChal params)).2

theorem prefOracles_append_of_lt (params : WHIRParams F)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params)
    {j : Fin params.numRounds} (hj : j.val < pref.length) :
    prefOracles params (pref ++ [(π, c)]) j = prefOracles params pref j := by
  simp [prefOracles, List.getElem?_append_left hj]

theorem prefChals_append_of_lt (params : WHIRParams F)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params)
    {j : Fin params.numRounds} (hj : j.val < pref.length) :
    prefChals params (pref ++ [(π, c)]) j = prefChals params pref j := by
  simp [prefChals, List.getElem?_append_left hj]

theorem prefOracles_append_self (params : WHIRParams F)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params)
    {j : Fin params.numRounds} (hj : j.val = pref.length) :
    prefOracles params (pref ++ [(π, c)]) j = π := by
  simp [prefOracles, hj]

theorem prefChals_append_self (params : WHIRParams F)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params)
    {j : Fin params.numRounds} (hj : j.val = pref.length) :
    prefChals params (pref ++ [(π, c)]) j = c := by
  simp [prefChals, hj]

theorem prefOracles_ofFn (params : WHIRParams F)
    (oracles : Fin params.numRounds → OracleTable params.dMax F)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    prefOracles params (List.ofFn fun j => (oracles j, chals j)) = oracles := by
  funext j
  have hlt : j.val < (List.ofFn fun j : Fin params.numRounds => (oracles j, chals j)).length := by
    rw [List.length_ofFn]; exact j.isLt
  rw [prefOracles, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, List.getElem_ofFn, Fin.eta]

theorem prefChals_ofFn (params : WHIRParams F)
    (oracles : Fin params.numRounds → OracleTable params.dMax F)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    prefChals params (List.ofFn fun j => (oracles j, chals j)) = chals := by
  funext j
  have hlt : j.val < (List.ofFn fun j : Fin params.numRounds => (oracles j, chals j)).length := by
    rw [List.length_ofFn]; exact j.isLt
  rw [prefChals, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, List.getElem_ofFn, Fin.eta]

theorem whirWordAt_append_of_le (params : WHIRParams F) (stmt : WHIRStmt params)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params)
    {k : ℕ} (hk : k ≤ params.M) (hle : 3 * k ≤ pref.length) :
    whirWordAt params stmt (prefOracles params (pref ++ [(π, c)])) k hk =
      whirWordAt params stmt (prefOracles params pref) k hk :=
  whirWordAt_congr params stmt hk fun _ hr =>
    prefOracles_append_of_lt params pref π c (lt_of_lt_of_le hr hle)

theorem whirStateAt_append_of_le (params : WHIRParams F) (stmt : WHIRStmt params)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params)
    {k : ℕ} (hk : k ≤ params.M) (hle : 3 * k ≤ pref.length) :
    whirStateAt params stmt (prefOracles params (pref ++ [(π, c)]))
        (prefChals params (pref ++ [(π, c)])) k hk =
      whirStateAt params stmt (prefOracles params pref) (prefChals params pref) k hk :=
  whirStateAt_congr params stmt hk
    (fun _ hr => prefOracles_append_of_lt params pref π c (lt_of_lt_of_le hr hle))
    (fun _ hr => prefChals_append_of_lt params pref π c (lt_of_lt_of_le hr hle))

/-- Some sumcheck round `i < bound` already violated `h_i(0) + h_i(1) = σ_i` in transcript prefix
`pref`. -/
def whirSumcheckFailedBefore (params : WHIRParams F) (stmt : WHIRStmt params)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params)) (bound : ℕ) : Prop :=
  ∃ i : Fin params.M, i.val < bound ∧
    (whirSumcheckPolyAt params (prefOracles params pref) i).eval 0 +
      (whirSumcheckPolyAt params (prefOracles params pref) i).eval 1 ≠
    (whirStateAt params stmt (prefOracles params pref) (prefChals params pref)
      i.val (Nat.le_of_lt i.isLt)).2

/-- Extending a prefix preserves `whirSumcheckFailedBefore` whenever every round `< bound` already
lies inside `pref`. -/
theorem whirSumcheckFailedBefore_append (params : WHIRParams F) (stmt : WHIRStmt params)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params) {bound : ℕ}
    (hb : ∀ i : Fin params.M, i.val < bound → 3 * i.val < pref.length) :
    whirSumcheckFailedBefore params stmt (pref ++ [(π, c)]) bound ↔
      whirSumcheckFailedBefore params stmt pref bound := by
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have hlt := hb i hi
  have hst := whirStateAt_append_of_le params stmt pref π c (Nat.le_of_lt i.isLt) (by omega)
  have hsc : whirSumcheckPolyAt params (prefOracles params (pref ++ [(π, c)])) i =
      whirSumcheckPolyAt params (prefOracles params pref) i := by
    simp only [whirSumcheckPolyAt, whirSumcheckCoeffsAt,
      prefOracles_append_of_lt params pref π c
        (j := ⟨3 * i.val, by simp only [WHIRParams.numRounds]; have := i.isLt; omega⟩)
        (by dsimp; exact hlt)]
  rw [hst, hsc]

/-- Per-round escape error budget across all `3 * M + 1` rounds of `whirIOP`. -/
noncomputable def whirRoundEscape [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (B_mca ℓ_mca ℓ_list : Fin params.M → ℕ) (j : Fin params.numRounds) : ℝ≥0∞ :=
  if hj : j.val = 3 * params.M then
    (((a (Fin.last params.M) - 1 : ℕ) : ℝ≥0∞) /
      (params.domainSize (Fin.last params.M) : ℝ≥0∞)) ^ params.tFinal
  else
    let i : Fin params.M :=
      ⟨j.val / 3, by have := j.isLt; simp only [WHIRParams.numRounds] at *; omega⟩
    if j.val % 3 = 0 then
      ((B_mca i + 2 * ℓ_mca i : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
    else if j.val % 3 = 1 then
      ((ℓ_list i).choose 2 : ℝ≥0∞) *
        (((params.dim i.succ - 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ params.sOOD
    else
      (((aFold i - 1 : ℕ) : ℝ≥0∞) / (params.halfDomainSize i : ℝ≥0∞)) ^ params.tShift +
        ((ℓ_list i * (params.sOOD + params.tShift) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)

/-- Summed interactive WHIR soundness error across all `M` iterations plus the final check. -/
noncomputable def whirSumError [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (B_mca ℓ_mca ℓ_list : Fin params.M → ℕ) : ℝ≥0∞ :=
  (∑ i : Fin params.M,
    (((B_mca i + 2 * ℓ_mca i : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
      ((ℓ_list i).choose 2 : ℝ≥0∞) *
        (((params.dim i.succ - 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ params.sOOD +
      ((((aFold i - 1 : ℕ) : ℝ≥0∞) / (params.halfDomainSize i : ℝ≥0∞)) ^ params.tShift +
        ((ℓ_list i * (params.sOOD + params.tShift) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)))) +
    (((a (Fin.last params.M) - 1 : ℕ) : ℝ≥0∞) /
      (params.domainSize (Fin.last params.M) : ℝ≥0∞)) ^ params.tFinal

/-- Exact identity: summing `whirRoundEscape` over `Fin (3 * M + 1)` equals `whirSumError`. -/
theorem sum_whirRoundEscape_eq_whirSumError [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (B_mca ℓ_mca ℓ_list : Fin params.M → ℕ) :
    (∑ j : Fin params.numRounds, whirRoundEscape params a aFold B_mca ℓ_mca ℓ_list j) =
      whirSumError params a aFold B_mca ℓ_mca ℓ_list := by
  change (∑ j : Fin (3 * params.M + 1), whirRoundEscape params a aFold B_mca ℓ_mca ℓ_list j) = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  · let e : Fin params.M × Fin 3 ≃ Fin (3 * params.M) :=
      { toFun := fun p => ⟨3 * p.1.val + p.2.val, by grind⟩
        invFun := fun j => (⟨j.val / 3, by grind⟩, ⟨j.val % 3, by grind⟩)
        left_inv := fun ⟨x, y⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun j => Fin.ext (by dsimp; omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_three]
    have hne : ∀ k : Fin 3, (e (i, k)).castSucc.val ≠ 3 * params.M := fun k => by
      change 3 * i.val + k.val ≠ 3 * params.M
      omega
    have hdiv : ∀ k : Fin 3, (e (i, k)).castSucc.val / 3 = i.val := fun k => by
      change (3 * i.val + k.val) / 3 = i.val
      omega
    have hmod : ∀ k : Fin 3, (e (i, k)).castSucc.val % 3 = k.val := fun k => by
      change (3 * i.val + k.val) % 3 = k.val
      omega
    simp only [whirRoundEscape, hne 0, hne 1, hne 2, ↓reduceDIte, hdiv 0, hdiv 1, hdiv 2,
      Fin.eta, hmod 0, hmod 1, hmod 2, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  · simp [whirRoundEscape]

/-- Uniform per-round escape bound `sup_j (whirRoundEscape ... j)` consumed by
`BCS.bcsROMSoundness_bound`. -/
noncomputable def whirSupRBRError [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (B_mca ℓ_mca ℓ_list : Fin params.M → ℕ) : ℝ≥0∞ :=
  Finset.univ.sup (whirRoundEscape params a aFold B_mca ℓ_mca ℓ_list)

end PrefixHelpers

/-! ### Section 2: Proximity Language, Round-by-Round Doomed State, and Characterizations -/

section RBRDefs

variable {F : Type} [Field F] [DecidableEq F]

/-- **Constrained Reed–Solomon proximity language** at agreement threshold `a₀`: statements whose
input word `f₀` on `L₀` agrees on at least `a₀` coordinates with some polynomial in
`constrainedRS (params.evalPt 0) params.m₀ stmt.w₀ stmt.σ₀`. -/
def whirProximityLang (params : WHIRParams F) (a₀ : ℕ) : Set (WHIRStmt params) :=
  {stmt | ∃ P : F[X], P.degree < (2 ^ params.m₀ : ℕ) ∧
    hypercubeWeightSum params.m₀ stmt.w₀ P = stmt.σ₀ ∧
    a₀ ≤ (rsAgreeSet (params.evalPt 0)
      (whirRestrictTable (params.domainSize_le_table 0) stmt.f₀) P).card}

/-- Equivalence between `whirProximityLang params a₀` and Hamming distance `≤ |L₀| - a₀` to
`constrainedRS`. -/
theorem mem_whirProximityLang_iff_exists_hammingDist_le (params : WHIRParams F) {a₀ : ℕ}
    (ha₀ : a₀ ≤ params.domainSize 0) (stmt : WHIRStmt params) :
    stmt ∈ whirProximityLang params a₀ ↔
      ∃ u ∈ constrainedRS (params.evalPt 0) params.m₀ stmt.w₀ stmt.σ₀,
        hammingDist (whirRestrictTable (params.domainSize_le_table 0) stmt.f₀) u ≤
          params.domainSize 0 - a₀ := by
  have ha' : a₀ ≤ Fintype.card (Fin (params.domainSize 0)) := by simpa using ha₀
  constructor
  · rintro ⟨P, hdeg, hsum, hcard⟩
    refine ⟨fun j => P.eval (params.evalPt 0 j), ⟨P, hdeg, fun _ => rfl, hsum⟩, ?_⟩
    simpa only [Fintype.card_fin] using
      (hammingDist_le_sub_iff_le_card_rsAgreeSet (params.evalPt 0) _ P ha').mpr hcard
  · rintro ⟨u, ⟨P, hdeg, hu, hsum⟩, hdist⟩
    refine ⟨P, hdeg, hsum, ?_⟩
    have hu_eq : u = fun j => P.eval (params.evalPt 0 j) := funext fun j => (hu j).symm
    rw [hu_eq] at hdist
    exact (hammingDist_le_sub_iff_le_card_rsAgreeSet (params.evalPt 0) _ P ha').mp
      (by simpa only [Fintype.card_fin] using hdist)

/-- **WHIR round-by-round doomed-state predicate** across all `3 * M + 1` rounds. -/
def whirDoomed [Fintype F] (params : WHIRParams F) (a : Fin (params.M + 1) → ℕ)
    (aFold : Fin params.M → ℕ) (stmt : WHIRStmt params)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params)) : Prop :=
  if hgt : params.numRounds < pref.length then
    True
  else if heq : pref.length = params.numRounds then
    ¬ whirAccepts params stmt (prefChals params pref) (prefOracles params pref)
  else
    let k := pref.length / 3
    let o := prefOracles params pref
    let c := prefChals params pref
    if hr0 : pref.length % 3 = 0 then
      have hk : k ≤ params.M := by simp only [WHIRParams.numRounds, k] at *; omega
      whirSumcheckFailedBefore params stmt pref k ∨
        ∀ P : F[X], P.degree < (params.dim ⟨k, Nat.lt_succ_of_le hk⟩ : ℕ) →
          hypercubeWeightSum (params.vars ⟨k, Nat.lt_succ_of_le hk⟩)
              (whirStateAt params stmt o c k hk).1 P =
            (whirStateAt params stmt o c k hk).2 →
          (rsAgreeSet (params.evalPt ⟨k, Nat.lt_succ_of_le hk⟩)
            (whirWordAt params stmt o k hk) P).card < a ⟨k, Nat.lt_succ_of_le hk⟩
    else
      have hk : k < params.M := by simp only [WHIRParams.numRounds, k] at *; omega
      let i : Fin params.M := ⟨k, hk⟩
      let st := whirStateAt params stmt o c k (Nat.le_of_lt hk)
      let α := (c ⟨3 * k, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar
      let w' := foldWeight (castBoolFun (params.vars_castSucc_eq_succ i) st.1) α
      let σ' := (whirSumcheckPolyAt params o i).eval α
      let foldFar : Prop :=
        ∀ q : F[X], q.degree < (params.dim i.succ : ℕ) →
          hypercubeWeightSum (params.vars i.succ) w' q = σ' →
          (rsAgreeSet (params.sqEvalPt i) (whirFoldedWordAt params stmt o c i) q).card < aFold i
      if hr1 : pref.length % 3 = 1 then
        whirSumcheckFailedBefore params stmt pref (k + 1) ∨ foldFar
      else
        let L := agreePolyList (params.evalPt i.succ) (params.dim i.succ)
          (whirWordAt params stmt o (k + 1) hk) (a i.succ)
        let z := (c ⟨3 * k + 1, by simp only [WHIRParams.numRounds]; omega⟩).oodPts
        whirSumcheckFailedBefore params stmt pref (k + 1) ∨
          (foldFar ∧ ¬∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ∀ r : Fin params.sOOD, p.eval (z r) = q.eval (z r))

/-- Characterization of `whirDoomed` at the start of iteration `k ≤ M` (`pref.length = 3 * k`). -/
theorem whirDoomed_start_iff [Fintype F] (params : WHIRParams F) (a : Fin (params.M + 1) → ℕ)
    (aFold : Fin params.M → ℕ) (stmt : WHIRStmt params)
    {pref : List (OracleTable params.dMax F × WHIRChalOf params)}
    {k : ℕ} (hk : k ≤ params.M) (hlen : pref.length = 3 * k) :
    whirDoomed params a aFold stmt pref ↔
      whirSumcheckFailedBefore params stmt pref k ∨
        ∀ P : F[X], P.degree < (params.dim ⟨k, Nat.lt_succ_of_le hk⟩ : ℕ) →
          hypercubeWeightSum (params.vars ⟨k, Nat.lt_succ_of_le hk⟩)
              (whirStateAt params stmt (prefOracles params pref) (prefChals params pref) k hk).1 P =
            (whirStateAt params stmt (prefOracles params pref) (prefChals params pref) k hk).2 →
          (rsAgreeSet (params.evalPt ⟨k, Nat.lt_succ_of_le hk⟩)
            (whirWordAt params stmt (prefOracles params pref) k hk) P).card <
            a ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have hgt : ¬ params.numRounds < pref.length := by simp only [WHIRParams.numRounds]; omega
  have hne : pref.length ≠ params.numRounds := by simp only [WHIRParams.numRounds]; omega
  have hm0 : pref.length % 3 = 0 := by omega
  have hd : pref.length / 3 = k := by omega
  rw [whirDoomed, dite_eq_right hgt, dite_eq_right hne, dite_eq_left hm0]
  let Q : (kv : ℕ) → kv ≤ params.M → Prop := fun kv hkv =>
    whirSumcheckFailedBefore params stmt pref kv ∨
      ∀ P : F[X], P.degree < (params.dim ⟨kv, Nat.lt_succ_of_le hkv⟩ : ℕ) →
        hypercubeWeightSum (params.vars ⟨kv, Nat.lt_succ_of_le hkv⟩)
            (whirStateAt params stmt (prefOracles params pref) (prefChals params pref) kv hkv).1
            P =
          (whirStateAt params stmt (prefOracles params pref) (prefChals params pref) kv hkv).2 →
        (rsAgreeSet (params.evalPt ⟨kv, Nat.lt_succ_of_le hkv⟩)
          (whirWordAt params stmt (prefOracles params pref) kv hkv) P).card <
          a ⟨kv, Nat.lt_succ_of_le hkv⟩
  change Q (pref.length / 3) (by omega) ↔ Q k hk
  have hgen : ∀ (kv : ℕ) (hkv : kv ≤ params.M), kv = k → (Q kv hkv ↔ Q k hk) := by
    rintro kv hkv rfl; exact Iff.rfl
  exact hgen (pref.length / 3) (by omega) hd

/-- Characterization of `whirDoomed` after sumcheck round `3 * i` (`pref.length = 3 * i + 1`). -/
theorem whirDoomed_afterSumcheck_iff [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ) (stmt : WHIRStmt params)
    {pref : List (OracleTable params.dMax F × WHIRChalOf params)}
    (i : Fin params.M) (hlen : pref.length = 3 * i.val + 1) :
    whirDoomed params a aFold stmt pref ↔
      whirSumcheckFailedBefore params stmt pref (i.val + 1) ∨
        ∀ q : F[X], q.degree < (params.dim i.succ : ℕ) →
          hypercubeWeightSum (params.vars i.succ)
            (foldWeight (castBoolFun (params.vars_castSucc_eq_succ i)
              (whirStateAt params stmt (prefOracles params pref) (prefChals params pref)
                i.val (Nat.le_of_lt i.isLt)).1)
              (prefChals params pref
                ⟨3 * i.val, by simp only [WHIRParams.numRounds]; have := i.isLt; omega⟩).foldScalar)
            q =
            (whirSumcheckPolyAt params (prefOracles params pref) i).eval
              (prefChals params pref
                ⟨3 * i.val, by simp only [WHIRParams.numRounds]; have := i.isLt; omega⟩).foldScalar
          → (rsAgreeSet (params.sqEvalPt i)
              (whirFoldedWordAt params stmt (prefOracles params pref) (prefChals params pref) i)
              q).card < aFold i := by
  have hgt : ¬ params.numRounds < pref.length := by
    have := i.isLt; simp only [WHIRParams.numRounds]; omega
  have hne : pref.length ≠ params.numRounds := by
    have := i.isLt; simp only [WHIRParams.numRounds]; omega
  have hm0 : pref.length % 3 ≠ 0 := by omega
  have hm1 : pref.length % 3 = 1 := by omega
  have hd : pref.length / 3 = i.val := by omega
  rw [whirDoomed, dite_eq_right hgt, dite_eq_right hne, dite_eq_right hm0, dite_eq_left hm1]
  let Q : (kv : ℕ) → kv < params.M → Prop := fun kv hkv =>
    whirSumcheckFailedBefore params stmt pref (kv + 1) ∨
      ∀ q : F[X], q.degree < (params.dim (⟨kv, hkv⟩ : Fin params.M).succ : ℕ) →
        hypercubeWeightSum (params.vars (⟨kv, hkv⟩ : Fin params.M).succ)
          (foldWeight (castBoolFun (params.vars_castSucc_eq_succ ⟨kv, hkv⟩)
            (whirStateAt params stmt (prefOracles params pref) (prefChals params pref)
              kv (Nat.le_of_lt hkv)).1)
            (prefChals params pref
              ⟨3 * kv, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar) q =
          (whirSumcheckPolyAt params (prefOracles params pref) ⟨kv, hkv⟩).eval
            (prefChals params pref
              ⟨3 * kv, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar →
        (rsAgreeSet (params.sqEvalPt ⟨kv, hkv⟩)
          (whirFoldedWordAt params stmt (prefOracles params pref) (prefChals params pref)
            ⟨kv, hkv⟩) q).card < aFold ⟨kv, hkv⟩
  change Q (pref.length / 3) (by have := i.isLt; omega) ↔ Q i.val i.isLt
  have hgen : ∀ (kv : ℕ) (hkv : kv < params.M), kv = i.val → (Q kv hkv ↔ Q i.val i.isLt) := by
    rintro kv hkv rfl; exact Iff.rfl
  exact hgen (pref.length / 3) (by have := i.isLt; omega) hd

/-- Characterization of `whirDoomed` after OOD round `3 * i + 1` (`pref.length = 3 * i + 2`). -/
theorem whirDoomed_afterOOD_iff [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ) (stmt : WHIRStmt params)
    {pref : List (OracleTable params.dMax F × WHIRChalOf params)}
    (i : Fin params.M) (hlen : pref.length = 3 * i.val + 2) :
    whirDoomed params a aFold stmt pref ↔
      whirSumcheckFailedBefore params stmt pref (i.val + 1) ∨
        ((∀ q : F[X], q.degree < (params.dim i.succ : ℕ) →
          hypercubeWeightSum (params.vars i.succ)
            (foldWeight (castBoolFun (params.vars_castSucc_eq_succ i)
              (whirStateAt params stmt (prefOracles params pref) (prefChals params pref)
                i.val (Nat.le_of_lt i.isLt)).1)
              (prefChals params pref
                ⟨3 * i.val, by simp only [WHIRParams.numRounds]; have := i.isLt; omega⟩).foldScalar)
            q =
            (whirSumcheckPolyAt params (prefOracles params pref) i).eval
              (prefChals params pref
                ⟨3 * i.val, by simp only [WHIRParams.numRounds]; have := i.isLt; omega⟩).foldScalar
          → (rsAgreeSet (params.sqEvalPt i)
              (whirFoldedWordAt params stmt (prefOracles params pref) (prefChals params pref) i)
              q).card < aFold i)
        ∧ ¬∃ p ∈ agreePolyList (params.evalPt i.succ) (params.dim i.succ)
              (whirWordAt params stmt (prefOracles params pref) (i.val + 1) i.isLt) (a i.succ),
            ∃ q ∈ agreePolyList (params.evalPt i.succ) (params.dim i.succ)
              (whirWordAt params stmt (prefOracles params pref) (i.val + 1) i.isLt) (a i.succ),
              p ≠ q ∧ ∀ r : Fin params.sOOD,
                p.eval ((prefChals params pref
                  ⟨3 * i.val + 1,
                    by simp only [WHIRParams.numRounds]; have := i.isLt; omega⟩).oodPts r) =
                q.eval ((prefChals params pref
                  ⟨3 * i.val + 1,
                    by simp only [WHIRParams.numRounds]; have := i.isLt; omega⟩).oodPts r)) := by
  have hgt : ¬ params.numRounds < pref.length := by
    have := i.isLt; simp only [WHIRParams.numRounds]; omega
  have hne : pref.length ≠ params.numRounds := by
    have := i.isLt; simp only [WHIRParams.numRounds]; omega
  have hm0 : pref.length % 3 ≠ 0 := by omega
  have hm1 : pref.length % 3 ≠ 1 := by omega
  have hd : pref.length / 3 = i.val := by omega
  rw [whirDoomed, dite_eq_right hgt, dite_eq_right hne, dite_eq_right hm0, dite_eq_right hm1]
  let Q : (kv : ℕ) → kv < params.M → Prop := fun kv hkv =>
    let o := prefOracles params pref
    let ch := prefChals params pref
    let ii : Fin params.M := ⟨kv, hkv⟩
    let L := agreePolyList (params.evalPt ii.succ) (params.dim ii.succ)
      (whirWordAt params stmt o (kv + 1) hkv) (a ii.succ)
    let z := (ch ⟨3 * kv + 1, by simp only [WHIRParams.numRounds]; omega⟩).oodPts
    whirSumcheckFailedBefore params stmt pref (kv + 1) ∨
      ((∀ q : F[X], q.degree < (params.dim ii.succ : ℕ) →
        hypercubeWeightSum (params.vars ii.succ)
          (foldWeight (castBoolFun (params.vars_castSucc_eq_succ ii)
            (whirStateAt params stmt o ch kv (Nat.le_of_lt hkv)).1)
            (ch ⟨3 * kv, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar) q =
          (whirSumcheckPolyAt params o ii).eval
            (ch ⟨3 * kv, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar →
        (rsAgreeSet (params.sqEvalPt ii) (whirFoldedWordAt params stmt o ch ii) q).card <
          aFold ii)
      ∧ ¬∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ∀ r : Fin params.sOOD, p.eval (z r) = q.eval (z r))
  change Q (pref.length / 3) (by have := i.isLt; omega) ↔ Q i.val i.isLt
  have hgen : ∀ (kv : ℕ) (hkv : kv < params.M), kv = i.val → (Q kv hkv ↔ Q i.val i.isLt) := by
    rintro kv hkv rfl; exact Iff.rfl
  exact hgen (pref.length / 3) (by have := i.isLt; omega) hd

/-- Characterization of `whirDoomed` on a complete transcript (`pref.length = 3 * M + 1`). -/
theorem whirDoomed_final_iff [Fintype F] (params : WHIRParams F) (a : Fin (params.M + 1) → ℕ)
    (aFold : Fin params.M → ℕ) (stmt : WHIRStmt params)
    {pref : List (OracleTable params.dMax F × WHIRChalOf params)}
    (hlen : pref.length = params.numRounds) :
    whirDoomed params a aFold stmt pref ↔
      ¬ whirAccepts params stmt (prefChals params pref) (prefOracles params pref) := by
  have hgt : ¬ params.numRounds < pref.length := by omega
  rw [whirDoomed, dite_eq_right hgt, dite_eq_left hlen]

/-- **WHIR round-by-round good-step predicate:** preserves `whirDoomed` on active rounds
`pref.length < 3 * M + 1` and holds trivially on unreachable lengths `≥ 3 * M + 1`. -/
def whirGoodStep [Fintype F] (params : WHIRParams F) (a : Fin (params.M + 1) → ℕ)
    (aFold : Fin params.M → ℕ) (stmt : WHIRStmt params)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params) : Prop :=
  if pref.length < params.numRounds then
    whirDoomed params a aFold stmt (pref ++ [(π, c)])
  else
    True

/-- **Unconditional round-by-round soundness invariant for `whirIOP`:** holds for every parameter
bundle `params` and arbitrary agreement threshold schedules `(a, aFold)`. -/
theorem whirIOP_rbrSound [Fintype F] (params : WHIRParams F) (a : Fin (params.M + 1) → ℕ)
    (aFold : Fin params.M → ℕ) :
    IOPRoundByRoundSoundness (whirIOP params) (whirProximityLang params (a 0))
      (whirDoomed params a aFold) (whirGoodStep params a aFold) where
  init_doomed := fun stmt hstmt => by
    rw [whirDoomed_start_iff params a aFold stmt (Nat.zero_le _) List.length_nil]
    right
    intro P hdeg hsum
    by_contra hge
    exact hstmt ⟨P, by simpa [WHIRParams.dim, WHIRParams.vars] using hdeg, hsum, not_lt.mp hge⟩
  step_doomed := fun stmt pref π c _ hgood => by
    by_cases hlt : pref.length < params.numRounds
    · simpa only [whirGoodStep, hlt, ↓reduceIte] using hgood
    · have hgt : params.numRounds < (pref ++ [(π, c)]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [whirDoomed, dite_eq_left hgt]
      trivial
  reject_of_doomed := fun stmt oracles chals hdoomed => by
    have hlen : (List.ofFn fun j : Fin params.numRounds => (oracles j, chals j)).length =
        params.numRounds := by simp
    rw [whirDoomed_final_iff params a aFold stmt hlen, prefOracles_ofFn, prefChals_ofFn] at hdoomed
    exact Bool.eq_false_iff.mpr fun htrue =>
      hdoomed ((iopVerify_whirIOP_eq_true_iff params stmt chals oracles).mp htrue)

end RBRDefs

/-! ### Section 3: Per-Round Escape Bounds (All Four WHIR Round Types) -/

section PerRoundEscape

variable {F : Type} [Field F] [DecidableEq F]

private theorem toOuterMeasure_zero_of_good [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ) (stmt : WHIRStmt params)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) {B : ℝ≥0∞}
    (hall : ∀ c : WHIRChalOf params, whirGoodStep params a aFold stmt pref π c) :
    (PMF.uniformOfFintype (WHIRChalOf params)).toOuterMeasure
        {c | ¬ whirGoodStep params a aFold stmt pref π c} ≤ B := by
  have hemp : {c : WHIRChalOf params | ¬ whirGoodStep params a aFold stmt pref π c} = ∅ :=
    Set.eq_empty_of_forall_notMem fun c hc => hc (hall c)
  rw [hemp]
  exact (MeasureTheory.OuterMeasure.empty _).trans_le zero_le

private theorem card_rsAgreeSet_wordHalf (params : WHIRParams F) (stmt : WHIRStmt params)
    (o : Fin params.numRounds → OracleTable params.dMax F) (i : Fin params.M) (P : F[X]) :
    (rsAgreeSet (cosetPoint (params.gDom i.castSucc) (params.ωDom i.castSucc)
          (2 * params.halfDomainSize i))
        (whirWordHalfAt params stmt o i) P).card =
      (rsAgreeSet (params.evalPt i.castSucc)
        (whirWordAt params stmt o i.val (Nat.le_of_lt i.isLt)) P).card := by
  refine Finset.card_bij
    (fun j _ => ⟨j.val, by rw [params.domainSize_eq_two_mul_half i]; exact j.isLt⟩)
    (fun j hj => ?_) (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j hj => ?_)
  · simp only [rsAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa only [whirWordHalfAt, WHIRParams.evalPt, cosetPoint] using hj
  · refine ⟨⟨j.val, by rw [← params.domainSize_eq_two_mul_half i]; exact j.isLt⟩, ?_, Fin.ext rfl⟩
    simp only [rsAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa only [whirWordHalfAt, WHIRParams.evalPt, cosetPoint, Fin.eta] using hj

private abbrev rIdx0 (params : WHIRParams F) (i : Fin params.M) : Fin params.numRounds :=
  ⟨3 * i.val, by
    have := i.isLt
    simp only [WHIRParams.numRounds]
    omega⟩

private abbrev rIdx1 (params : WHIRParams F) (i : Fin params.M) : Fin params.numRounds :=
  ⟨3 * i.val + 1, by
    have := i.isLt
    simp only [WHIRParams.numRounds]
    omega⟩

private abbrev rIdx2 (params : WHIRParams F) (i : Fin params.M) : Fin params.numRounds :=
  ⟨3 * i.val + 2, by
    have := i.isLt
    simp only [WHIRParams.numRounds]
    omega⟩

omit [DecidableEq F] in
private theorem whirSumcheckPolyAt_append_of_lt (params : WHIRParams F)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params) (i : Fin params.M)
    (h : 3 * i.val < pref.length) :
    whirSumcheckPolyAt params (prefOracles params (pref ++ [(π, c)])) i =
      whirSumcheckPolyAt params (prefOracles params pref) i := by
  have ho : prefOracles params (pref ++ [(π, c)]) (rIdx0 params i) =
      prefOracles params pref (rIdx0 params i) :=
    prefOracles_append_of_lt params pref π c h
  simp only [whirSumcheckPolyAt, whirSumcheckCoeffsAt, ho]

omit [DecidableEq F] in
private theorem whirSumcheckPolyAt_append_self (params : WHIRParams F)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params) (i : Fin params.M)
    (h : pref.length = 3 * i.val) :
    whirSumcheckPolyAt params (prefOracles params (pref ++ [(π, c)])) i =
      quadPoly (π ⟨0, by have := params.h3; omega⟩) (π ⟨1, by have := params.h3; omega⟩)
        (π ⟨2, by have := params.h3; omega⟩) := by
  have ho : prefOracles params (pref ++ [(π, c)]) (rIdx0 params i) = π :=
    prefOracles_append_self params pref π c h.symm
  simp only [whirSumcheckPolyAt, whirSumcheckCoeffsAt, ho]

omit [DecidableEq F] in
private theorem whirFoldedWordAt_append_of_lt (params : WHIRParams F) (stmt : WHIRStmt params)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (c : WHIRChalOf params) (i : Fin params.M)
    (h : 3 * i.val < pref.length) :
    whirFoldedWordAt params stmt (prefOracles params (pref ++ [(π, c)]))
        (prefChals params (pref ++ [(π, c)])) i =
      whirFoldedWordAt params stmt (prefOracles params pref) (prefChals params pref) i := by
  have hw := whirWordAt_append_of_le params stmt pref π c (Nat.le_of_lt i.isLt) (by omega)
  have hc : prefChals params (pref ++ [(π, c)]) (rIdx0 params i) =
      prefChals params pref (rIdx0 params i) :=
    prefChals_append_of_lt params pref π c h
  unfold whirFoldedWordAt whirWordHalfAt
  rw [hw, hc]

/-- **Per-round escape bound for a WHIR sumcheck-folding round (`3 * i`):** conditioned on a
doomed state before round `3 * i`, the prover escapes with probability at most
`(B_mca + 2 * ℓ_mca) / |F|` via affine-line MCA. -/
theorem whirIOP_escape_sumcheck_round [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (stmt : WHIRStmt params) (i : Fin params.M) (B_mca ℓ_mca : ℕ)
    (ha_fold : a i.castSucc ≤ 2 * aFold i)
    (hmca : HasRSLineMCA (params.sqEvalPt i) (params.dim i.succ) (aFold i) B_mca ℓ_mca)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (hlen : pref.length = 3 * i.val)
    (hdoomed : whirDoomed params a aFold stmt pref) :
    (PMF.uniformOfFintype (WHIRChalOf params)).toOuterMeasure
        {c | ¬ whirGoodStep params a aFold stmt pref π c} ≤
      ((B_mca + 2 * ℓ_mca : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have hlt : pref.length < params.numRounds := by
    have := i.isLt
    simp only [WHIRParams.numRounds]
    omega
  rw [whirDoomed_start_iff params a aFold stmt (Nat.le_of_lt i.isLt) hlen] at hdoomed
  set hPoly := quadPoly (π ⟨0, by have := params.h3; omega⟩)
    (π ⟨1, by have := params.h3; omega⟩) (π ⟨2, by have := params.h3; omega⟩)
  set st := whirStateAt params stmt (prefOracles params pref) (prefChals params pref)
    i.val (Nat.le_of_lt i.isLt)
  rcases hdoomed with hfail | hfar
  · refine toOuterMeasure_zero_of_good params a aFold stmt pref π fun c => ?_
    rw [whirGoodStep, ite_eq_left hlt,
      whirDoomed_afterSumcheck_iff params a aFold stmt i (by simp [hlen])]
    obtain ⟨j, hj, hne⟩ := hfail
    left
    refine ⟨j, by omega, ?_⟩
    rw [whirStateAt_append_of_le params stmt pref π c (Nat.le_of_lt j.isLt) (by omega),
      whirSumcheckPolyAt_append_of_lt params pref π c j (by omega)]
    exact hne
  · by_cases hh_sum : hPoly.eval 0 + hPoly.eval 1 = st.2
    · have hsub : {c : WHIRChalOf params | ¬ whirGoodStep params a aFold stmt pref π c} ⊆
          {c : WHIRChalOf params | ∃ q : F[X], q.degree < (params.dim i.succ : ℕ) ∧
            hypercubeWeightSum (params.vars i.succ)
              (foldWeight (castBoolFun (params.vars_castSucc_eq_succ i) st.1) c.foldScalar) q =
              hPoly.eval c.foldScalar ∧
            aFold i ≤ (rsAgreeSet (params.sqEvalPt i)
              (affineFoldWord (params.gDom i.castSucc) (params.ωDom i.castSucc)
                (whirWordHalfAt params stmt (prefOracles params pref) i)
                c.foldScalar) q).card} := by
        intro c hc
        rw [Set.mem_ofPred_eq, whirGoodStep, ite_eq_left hlt,
          whirDoomed_afterSumcheck_iff params a aFold stmt i (by simp [hlen])] at hc
        push Not at hc
        obtain ⟨_, q, hq_deg, hq_sum, hq_card⟩ := hc
        have hst_eq :=
          whirStateAt_append_of_le params stmt pref π c (Nat.le_of_lt i.isLt) (by omega)
        have hw_eq :=
          whirWordAt_append_of_le params stmt pref π c (Nat.le_of_lt i.isLt) (by omega)
        have hc0 : prefChals params (pref ++ [(π, c)]) (rIdx0 params i) = c :=
          prefChals_append_self params pref π c hlen.symm
        have hsc := whirSumcheckPolyAt_append_self params pref π c i hlen
        have hfold_eq : whirFoldedWordAt params stmt (prefOracles params (pref ++ [(π, c)]))
            (prefChals params (pref ++ [(π, c)])) i =
            affineFoldWord (params.gDom i.castSucc) (params.ωDom i.castSucc)
              (whirWordHalfAt params stmt (prefOracles params pref) i) c.foldScalar := by
          unfold whirFoldedWordAt whirWordHalfAt
          rw [hw_eq, hc0]
        refine ⟨q, hq_deg, by simpa only [hst_eq, hc0, hsc, st, hPoly] using hq_sum, ?_⟩
        rwa [hfold_eq] at hq_card
      refine (MeasureTheory.measure_mono hsub).trans ?_
      rw [toOuterMeasure_whirChal_foldScalar (P := fun α => ∃ q : F[X],
        q.degree < (params.dim i.succ : ℕ) ∧
        hypercubeWeightSum (params.vars i.succ)
          (foldWeight (castBoolFun (params.vars_castSucc_eq_succ i) st.1) α) q = hPoly.eval α ∧
        aFold i ≤ (rsAgreeSet (params.sqEvalPt i)
          (affineFoldWord (params.gDom i.castSucc) (params.ωDom i.castSucc)
            (whirWordHalfAt params stmt (prefOracles params pref) i) α) q).card)]
      refine whir_sumcheck_fold_soundness_of_mca (params.hg i.castSucc) params.h2
        (params.isPrimitiveRoot_two_mul_half i) hmca
        (castBoolFun (params.vars_castSucc_eq_succ i) st.1) st.2
        (whirWordHalfAt params stmt (prefOracles params pref) i)
        (fun P hPdeg hPsum => ?_) hPoly (degree_quadPoly_le _ _ _) hh_sum
      rw [hypercubeWeightSum_castBoolFun] at hPsum
      rw [card_rsAgreeSet_wordHalf]
      have hPdeg' : P.degree < (params.dim i.castSucc : ℕ) := by
        simpa only [WHIRParams.dim, params.vars_castSucc_eq_succ i] using hPdeg
      exact lt_of_lt_of_le (hfar P hPdeg' hPsum) ha_fold
    · refine toOuterMeasure_zero_of_good params a aFold stmt pref π fun c => ?_
      rw [whirGoodStep, ite_eq_left hlt,
        whirDoomed_afterSumcheck_iff params a aFold stmt i (by simp [hlen])]
      left
      refine ⟨i, Nat.lt_succ_self i.val, ?_⟩
      rw [whirStateAt_append_of_le params stmt pref π c (Nat.le_of_lt i.isLt) (by omega),
        whirSumcheckPolyAt_append_self params pref π c i hlen]
      exact hh_sum

/-- **Per-round escape bound for a WHIR out-of-domain sampling round (`3 * i + 1`):** conditioned on
a doomed state after sumcheck round `3 * i`, the prover escapes with probability at most
`C(ℓ_list, 2) * ((dim i.succ - 1) / |F|) ^ sOOD`. -/
theorem whirIOP_escape_ood_round [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (stmt : WHIRStmt params) (i : Fin params.M) (ℓ_list : ℕ)
    (hlist : ∀ w : Fin (params.domainSize i.succ) → F,
      (agreePolyList (params.evalPt i.succ) (params.dim i.succ) w (a i.succ)).card ≤ ℓ_list)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (hlen : pref.length = 3 * i.val + 1)
    (hdoomed : whirDoomed params a aFold stmt pref) :
    (PMF.uniformOfFintype (WHIRChalOf params)).toOuterMeasure
        {c | ¬ whirGoodStep params a aFold stmt pref π c} ≤
      (ℓ_list.choose 2 : ℝ≥0∞) *
        (((params.dim i.succ - 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ params.sOOD := by
  have hlt : pref.length < params.numRounds := by
    have := i.isLt
    simp only [WHIRParams.numRounds]
    omega
  rw [whirDoomed_afterSumcheck_iff params a aFold stmt i hlen] at hdoomed
  rcases hdoomed with hfail | hfold_far
  · refine toOuterMeasure_zero_of_good params a aFold stmt pref π fun c => ?_
    rw [whirGoodStep, ite_eq_left hlt,
      whirDoomed_afterOOD_iff params a aFold stmt i (by simp [hlen])]
    left
    rwa [whirSumcheckFailedBefore_append params stmt pref π c (fun j hj => by omega)]
  · set wNext := whirRestrictTable (params.domainSize_le_table i.succ) π
    set L := agreePolyList (params.evalPt i.succ) (params.dim i.succ) wNext (a i.succ)
    have hsub : {c : WHIRChalOf params | ¬ whirGoodStep params a aFold stmt pref π c} ⊆
        {c : WHIRChalOf params | ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧
          ∀ r : Fin params.sOOD, p.eval (c.oodPts r) = q.eval (c.oodPts r)} := by
      intro c hc
      rw [Set.mem_ofPred_eq, whirGoodStep, ite_eq_left hlt,
        whirDoomed_afterOOD_iff params a aFold stmt i (by simp [hlen])] at hc
      push Not at hc
      have hst_eq := whirStateAt_append_of_le params stmt pref π c (Nat.le_of_lt i.isLt) (by omega)
      have hc0 : prefChals params (pref ++ [(π, c)]) (rIdx0 params i) =
          prefChals params pref (rIdx0 params i) :=
        prefChals_append_of_lt params pref π c (hlen ▸ Nat.lt_succ_self (3 * i.val))
      have hc1 : prefChals params (pref ++ [(π, c)]) (rIdx1 params i) = c :=
        prefChals_append_self params pref π c hlen.symm
      have ho1 : prefOracles params (pref ++ [(π, c)]) (rIdx1 params i) = π :=
        prefOracles_append_self params pref π c hlen.symm
      have hwNext : whirWordAt params stmt (prefOracles params (pref ++ [(π, c)]))
          (i.val + 1) i.isLt = wNext := by
        simp only [whirWordAt, ho1, wNext]
      have hsc := whirSumcheckPolyAt_append_of_lt params pref π c i (by omega)
      have hfold_eq := whirFoldedWordAt_append_of_lt params stmt pref π c i (by omega)
      have hres := hc.2 (fun q hq_deg hq_sum => by
        rw [hst_eq, hc0, hsc] at hq_sum
        rw [hfold_eq]
        exact hfold_far q hq_deg hq_sum)
      simpa only [Set.mem_ofPred_eq, hwNext, hc1] using hres
    refine (MeasureTheory.measure_mono hsub).trans ?_
    rw [toOuterMeasure_whirChal_oodPts (P := fun z => ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧
      ∀ r : Fin params.sOOD, p.eval (z r) = q.eval (z r))]
    exact (toOuterMeasure_oodCollision_le (s := params.sOOD) L
      fun p hp => (mem_agreePolyList.mp hp).1).trans
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.choose_le_choose 2 (hlist wNext))) zero_le)

/-- **Per-round escape bound for a WHIR shift-query and constraint-combination round
(`3 * i + 2`):** conditioned on a doomed state after OOD round `3 * i + 1`, the prover escapes with
probability at most
`((aFold i - 1) / halfDomainSize i) ^ tShift + ℓ_list * (sOOD + tShift) / |F|`. -/
theorem whirIOP_escape_shiftCombine_round [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (stmt : WHIRStmt params) (i : Fin params.M) (ℓ_list : ℕ)
    (hlist : ∀ w : Fin (params.domainSize i.succ) → F,
      (agreePolyList (params.evalPt i.succ) (params.dim i.succ) w (a i.succ)).card ≤ ℓ_list)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (hlen : pref.length = 3 * i.val + 2)
    (hdoomed : whirDoomed params a aFold stmt pref) :
    (PMF.uniformOfFintype (WHIRChalOf params)).toOuterMeasure
        {c | ¬ whirGoodStep params a aFold stmt pref π c} ≤
      (((aFold i - 1 : ℕ) : ℝ≥0∞) / (params.halfDomainSize i : ℝ≥0∞)) ^ params.tShift +
        ((ℓ_list * (params.sOOD + params.tShift) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have hlt : pref.length < params.numRounds := by
    have := i.isLt
    simp only [WHIRParams.numRounds]
    omega
  have hlen' : ∀ c, (pref ++ [(π, c)]).length = 3 * (i.val + 1) := fun _ => by
    simp only [List.length_append, List.length_singleton, hlen]
    omega
  rw [whirDoomed_afterOOD_iff params a aFold stmt i hlen] at hdoomed
  rcases hdoomed with hfail | ⟨hfold_far, hsep⟩
  · refine toOuterMeasure_zero_of_good params a aFold stmt pref π fun c => ?_
    rw [whirGoodStep, ite_eq_left hlt,
      whirDoomed_start_iff params a aFold stmt i.isLt (hlen' c)]
    left
    rwa [whirSumcheckFailedBefore_append params stmt pref π c (fun j hj => by omega)]
  · set o := prefOracles params pref
    set ch := prefChals params pref
    set st := whirStateAt params stmt o ch i.val (Nat.le_of_lt i.isLt)
    set α := (ch (rIdx0 params i)).foldScalar
    set w' := foldWeight (castBoolFun (params.vars_castSucc_eq_succ i) st.1) α
    set σ' := (whirSumcheckPolyAt params o i).eval α
    set z := (ch (rIdx1 params i)).oodPts
    set y : Fin params.sOOD → F := fun r => π ⟨r.val, lt_of_lt_of_le r.isLt params.hsOOD⟩
    set wNext := whirWordAt params stmt o (i.val + 1) i.isLt
    set L := agreePolyList (params.evalPt i.succ) (params.dim i.succ) wNext (a i.succ)
    set fFold := whirFoldedWordAt params stmt o ch i
    have hsub : {c : WHIRChalOf params | ¬ whirGoodStep params a aFold stmt pref π c} ⊆
        {c : WHIRChalOf params | ∃ p ∈ L,
          hypercubeWeightSum (params.vars i.succ)
              (combineWeights (params.vars i.succ) w'
                (Fin.append z (fun t => params.sqEvalPt i (params.shiftIdx i c t)))
                c.combineChal) p =
            combineTargets σ'
              (Fin.append y (fun t => fFold (params.shiftIdx i c t))) c.combineChal} := by
      intro c hc
      rw [Set.mem_ofPred_eq, whirGoodStep, ite_eq_left hlt,
        whirDoomed_start_iff params a aFold stmt i.isLt (hlen' c)] at hc
      push Not at hc
      obtain ⟨_, p, hp_deg, hp_sum, hp_card⟩ := hc
      have hst_eq := whirStateAt_append_of_le params stmt pref π c (Nat.le_of_lt i.isLt) (by omega)
      have ho0 : prefOracles params (pref ++ [(π, c)]) (rIdx0 params i) = o (rIdx0 params i) :=
        prefOracles_append_of_lt params pref π c (hlen ▸ Nat.lt_add_of_pos_right two_pos)
      have hc0 : prefChals params (pref ++ [(π, c)]) (rIdx0 params i) = ch (rIdx0 params i) :=
        prefChals_append_of_lt params pref π c (hlen ▸ Nat.lt_add_of_pos_right two_pos)
      have ho1 : prefOracles params (pref ++ [(π, c)]) (rIdx1 params i) = o (rIdx1 params i) :=
        prefOracles_append_of_lt params pref π c (hlen ▸ Nat.lt_succ_self (3 * i.val + 1))
      have hc1 : prefChals params (pref ++ [(π, c)]) (rIdx1 params i) = ch (rIdx1 params i) :=
        prefChals_append_of_lt params pref π c (hlen ▸ Nat.lt_succ_self (3 * i.val + 1))
      have ho2 : prefOracles params (pref ++ [(π, c)]) (rIdx2 params i) = π :=
        prefOracles_append_self params pref π c hlen.symm
      have hc2 : prefChals params (pref ++ [(π, c)]) (rIdx2 params i) = c :=
        prefChals_append_self params pref π c hlen.symm
      have hwNext : whirWordAt params stmt (prefOracles params (pref ++ [(π, c)]))
          (i.val + 1) i.isLt = wNext := by
        simp only [whirWordAt, ho1, wNext, o]
      have hfold_eq := whirFoldedWordAt_append_of_lt params stmt pref π c i (by omega)
      have hood_eq : whirOODAnswersAt params (prefOracles params (pref ++ [(π, c)])) i = y := by
        funext r
        simp only [whirOODAnswersAt, ho2, y]
      have hp_card' : a i.succ ≤ (rsAgreeSet (params.evalPt i.succ) wNext p).card := by
        change a i.succ ≤ (rsAgreeSet (params.evalPt i.succ)
          (whirWordAt params stmt (prefOracles params (pref ++ [(π, c)])) (i.val + 1) i.isLt)
          p).card at hp_card
        rwa [hwNext] at hp_card
      have hpL : p ∈ L := mem_agreePolyList.mpr ⟨hp_deg, by
        simpa only [rsAgreeSet, eq_comm] using hp_card'⟩
      refine ⟨p, hpL, ?_⟩
      change hypercubeWeightSum (params.vars i.succ)
        (whirStateAt params stmt (prefOracles params (pref ++ [(π, c)]))
          (prefChals params (pref ++ [(π, c)])) (i.val + 1) i.isLt).1 p =
        (whirStateAt params stmt (prefOracles params (pref ++ [(π, c)]))
          (prefChals params (pref ++ [(π, c)])) (i.val + 1) i.isLt).2 at hp_sum
      simp only [whirStateAt, whirStepState, hst_eq, whirSumcheckCoeffsAt, ho0, hc0, hc1, hc2,
        hfold_eq, hood_eq, Fin.eta] at hp_sum
      simpa only [w', σ', st, α, z, y, fFold, o, ch, whirSumcheckPolyAt, whirSumcheckCoeffsAt,
        quadPoly_eval] using hp_sum
    refine (MeasureTheory.measure_mono hsub).trans ?_
    simp only [WHIRParams.shiftIdx]
    rw [toOuterMeasure_whirChal_shiftCombine (params.halfDomLog_le_dMax i)
      (P := fun qg => ∃ p ∈ L,
        hypercubeWeightSum (params.vars i.succ)
            (combineWeights (params.vars i.succ) w'
              (Fin.append z (fun t => params.sqEvalPt i (qg.1 t))) qg.2) p =
          combineTargets σ' (Fin.append y (fun t => fFold (qg.1 t))) qg.2)]
    simpa only [Fintype.card_fin] using toOuterMeasure_shiftCombine_escape_le (params.vars i.succ)
      params.sOOD params.tShift ℓ_list (aFold i - 1) (params.sqEvalPt i) fFold w' σ' z y L
      (fun p hp => (mem_agreePolyList.mp hp).1) (hlist wNext) hsep
      (fun p hpdeg hpsum => Nat.le_sub_one_of_lt (hfold_far p hpdeg hpsum))

/-- **Per-round escape bound for the final WHIR query round (`3 * M`):** conditioned on a doomed
state before the final round, the prover escapes with probability at most
`((a M - 1) / domainSize M) ^ tFinal`. -/
theorem whirIOP_escape_final_round [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ) (stmt : WHIRStmt params)
    (pref : List (OracleTable params.dMax F × WHIRChalOf params))
    (π : OracleTable params.dMax F) (hlen : pref.length = 3 * params.M)
    (hdoomed : whirDoomed params a aFold stmt pref) :
    (PMF.uniformOfFintype (WHIRChalOf params)).toOuterMeasure
        {c | ¬ whirGoodStep params a aFold stmt pref π c} ≤
      (((a (Fin.last params.M) - 1 : ℕ) : ℝ≥0∞) /
        (params.domainSize (Fin.last params.M) : ℝ≥0∞)) ^ params.tFinal := by
  have hlt : pref.length < params.numRounds := by
    simp only [WHIRParams.numRounds, hlen]
    omega
  rw [whirDoomed_start_iff params a aFold stmt le_rfl hlen] at hdoomed
  set o := prefOracles params pref
  set ch := prefChals params pref
  set st := whirStateAt params stmt o ch params.M le_rfl
  set fM := whirWordAt params stmt o params.M le_rfl
  set cFin := whirRestrictTable params.dim_last_le_table π
  set fFin := polyOfCoeffs cFin
  rcases hdoomed with hfail | hfar
  · refine toOuterMeasure_zero_of_good params a aFold stmt pref π fun c => ?_
    rw [whirGoodStep, ite_eq_left hlt,
      whirDoomed_final_iff params a aFold stmt (by simp [hlen, WHIRParams.numRounds])]
    intro hacc
    have hfail' : whirSumcheckFailedBefore params stmt (pref ++ [(π, c)]) params.M :=
      (whirSumcheckFailedBefore_append params stmt pref π c
        (fun j _ => by have := j.isLt; omega)).mpr hfail
    obtain ⟨j, _, hne⟩ := hfail'
    exact hne (hacc.1 j)
  · by_cases hsum_fin : hypercubeWeightSum params.mFinal st.1 fFin = st.2
    · have hsub : {c : WHIRChalOf params | ¬ whirGoodStep params a aFold stmt pref π c} ⊆
          {c : WHIRChalOf params | ∀ t : Fin params.tFinal,
            fFin.eval (params.evalPt (Fin.last params.M) (params.finalIdx c t)) =
              fM (params.finalIdx c t)} := by
        intro c hc t
        rw [Set.mem_ofPred_eq, whirGoodStep, ite_eq_left hlt,
          whirDoomed_final_iff params a aFold stmt (by simp [hlen, WHIRParams.numRounds]),
          not_not] at hc
        have hw_eq := whirWordAt_append_of_le params stmt pref π c le_rfl (by omega)
        have ho_last := prefOracles_append_self params pref π c
          (j := Fin.last (3 * params.M)) (by simp [hlen])
        have hc_last := prefChals_append_self params pref π c
          (j := Fin.last (3 * params.M)) (by simp [hlen])
        have hfin_eq : whirFinalCoeffsAt params (prefOracles params (pref ++ [(π, c)])) = cFin := by
          simp only [whirFinalCoeffsAt, ho_last, cFin]
        simpa only [hw_eq, hc_last, hfin_eq, fM, fFin] using (hc.2.2 t).symm
      refine (MeasureTheory.measure_mono hsub).trans ?_
      simp only [WHIRParams.finalIdx]
      rw [toOuterMeasure_whirChal_finalIdxs (params.hdom_le (Fin.last params.M))
        (P := fun q => ∀ t : Fin params.tFinal,
          fFin.eval (params.evalPt (Fin.last params.M) (q t)) = fM (q t))]
      have hfar_fin : (Finset.univ.filter fun j =>
          fFin.eval (params.evalPt (Fin.last params.M) j) = fM j).card ≤
          a (Fin.last params.M) - 1 :=
        Nat.le_sub_one_of_lt (hfar fFin (degree_polyOfCoeffs_lt cFin) hsum_fin)
      simpa only [Fintype.card_fin] using
        toOuterMeasure_shiftQueryPass_le (params.evalPt (Fin.last params.M)) fM fFin hfar_fin
    · refine toOuterMeasure_zero_of_good params a aFold stmt pref π fun c => ?_
      rw [whirGoodStep, ite_eq_left hlt,
        whirDoomed_final_iff params a aFold stmt (by simp [hlen, WHIRParams.numRounds])]
      intro hacc
      have hst_eq := whirStateAt_append_of_le params stmt pref π c le_rfl (by omega)
      have ho_last := prefOracles_append_self params pref π c
        (j := Fin.last (3 * params.M)) (by simp [hlen])
      have hfin_eq : whirFinalCoeffsAt params (prefOracles params (pref ++ [(π, c)])) = cFin := by
        simp only [whirFinalCoeffsAt, ho_last, cFin]
      exact hsum_fin (by simpa only [hst_eq, hfin_eq, st, fFin] using hacc.2.1)

/-- **Unified per-round escape bound for `whirIOP`** under per-round affine-line MCA
(`HasRSLineMCA`) and list-size bounds `ℓ_list`. -/
theorem whirIOP_perRoundEscape_of_mca [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (B_mca ℓ_mca ℓ_list : Fin params.M → ℕ)
    (ha_fold : ∀ i : Fin params.M, a i.castSucc ≤ 2 * aFold i)
    (hmca : ∀ i : Fin params.M,
      HasRSLineMCA (params.sqEvalPt i) (params.dim i.succ) (aFold i) (B_mca i) (ℓ_mca i))
    (hlist : ∀ (i : Fin params.M) (w : Fin (params.domainSize i.succ) → F),
      (agreePolyList (params.evalPt i.succ) (params.dim i.succ) w (a i.succ)).card ≤ ℓ_list i) :
    ∀ stmt ∉ whirProximityLang params (a 0), ∀ (j : Fin params.numRounds) pref π,
      pref.length = j.val → whirDoomed params a aFold stmt pref →
      (PMF.uniformOfFintype (WHIRChalOf params)).toOuterMeasure
          {c | ¬ whirGoodStep params a aFold stmt pref π c} ≤
        whirRoundEscape params a aFold B_mca ℓ_mca ℓ_list j := by
  intro stmt _ j pref π hlen hdoomed
  by_cases hj : j.val = 3 * params.M
  · rw [whirRoundEscape, dite_eq_left hj]
    exact whirIOP_escape_final_round params a aFold stmt pref π (hlen.trans hj) hdoomed
  · rw [whirRoundEscape, dite_eq_right hj]
    let i : Fin params.M :=
      ⟨j.val / 3, by
        have := j.isLt
        simp only [WHIRParams.numRounds] at *
        omega⟩
    have hi : i.val = j.val / 3 := rfl
    by_cases hm0 : j.val % 3 = 0
    · rw [ite_eq_left hm0]
      exact whirIOP_escape_sumcheck_round params a aFold stmt i (B_mca i) (ℓ_mca i) (ha_fold i)
        (hmca i) pref π (by omega) hdoomed
    · rw [ite_eq_right hm0]
      by_cases hm1 : j.val % 3 = 1
      · rw [ite_eq_left hm1]
        exact whirIOP_escape_ood_round params a aFold stmt i (ℓ_list i) (hlist i) pref π
          (by omega) hdoomed
      · rw [ite_eq_right hm1]
        exact whirIOP_escape_shiftCombine_round params a aFold stmt i (ℓ_list i) (hlist i) pref π
          (by omega) hdoomed

end PerRoundEscape

/-! ### Section 4: End-to-End Interactive and BCS-ROM Soundness Theorems -/

section EndToEndSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- **End-to-end interactive WHIR IOP soundness (parametric MCA + list-size regime):**
for every false statement `stmt ∉ whirProximityLang params (a 0)` and arbitrary adaptive prover
`P`, `iopInteractiveGame (whirIOP params) stmt P true ≤ whirSumError ...`. -/
theorem whirIOP_interactiveGame_le_of_mca [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (B_mca ℓ_mca ℓ_list : Fin params.M → ℕ)
    (ha_fold : ∀ i : Fin params.M, a i.castSucc ≤ 2 * aFold i)
    (hmca : ∀ i : Fin params.M,
      HasRSLineMCA (params.sqEvalPt i) (params.dim i.succ) (aFold i) (B_mca i) (ℓ_mca i))
    (hlist : ∀ (i : Fin params.M) (w : Fin (params.domainSize i.succ) → F),
      (agreePolyList (params.evalPt i.succ) (params.dim i.succ) w (a i.succ)).card ≤ ℓ_list i)
    {stmt : WHIRStmt params} (hstmt : stmt ∉ whirProximityLang params (a 0))
    (P : InteractiveIOPProver params.dMax F (WHIRChalOf params)) :
    iopInteractiveGame (whirIOP params) stmt P true ≤
      whirSumError params a aFold B_mca ℓ_mca ℓ_list := by
  rw [← sum_whirRoundEscape_eq_whirSumError]
  exact iopInteractiveGame_le_sum (whirIOP_rbrSound params a aFold)
    (whirRoundEscape params a aFold B_mca ℓ_mca ℓ_list)
    (whirIOP_perRoundEscape_of_mca params a aFold B_mca ℓ_mca ℓ_list ha_fold hmca hlist)
    hstmt P

/-- **End-to-end adaptive two-channel BCS-ROM soundness for WHIR (parametric MCA regime):**
bounds `bcsSoundnessGame (whirIOP params)` against any prover making at most `t_FS` Fiat–Shamir
queries and `Q_MT` total Merkle hash queries. -/
theorem whirBCS_romSoundness_bound_of_mca [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (B_mca ℓ_mca ℓ_list : Fin params.M → ℕ)
    (ha_fold : ∀ i : Fin params.M, a i.castSucc ≤ 2 * aFold i)
    (hmca : ∀ i : Fin params.M,
      HasRSLineMCA (params.sqEvalPt i) (params.dim i.succ) (aFold i) (B_mca i) (ℓ_mca i))
    (hlist : ∀ (i : Fin params.M) (w : Fin (params.domainSize i.succ) → F),
      (agreePolyList (params.evalPt i.succ) (params.dim i.succ) w (a i.succ)).card ≤ ℓ_list i)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (WHIRStmt params) (WHIRChalOf params))
      (WHIRStmt params × BCSProof params.numRounds F)}
    {t_FS Q_MT : ℕ} (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (whirIOP params) encSym (whirProximityLang params (a 0)) P) Q_MT) :
    bcsSoundnessGame (whirIOP params) encSym (whirProximityLang params (a 0)) P σ true ≤
      ((t_FS + params.numRounds : ℕ) : ℝ≥0∞) *
          (whirSupRBRError params a aFold B_mca ℓ_mca ℓ_list +
            ((t_FS + params.numRounds : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (WHIRChalOf params))) +
        (Q_MT : ℝ≥0∞) *
          (((3 * Q_MT + params.numRounds * (t_FS + params.numRounds) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_bound (whirIOP_rbrSound params a aFold)
    (iopEscape_le_sup_of_perRound (whirRoundEscape params a aFold B_mca ℓ_mca ℓ_list)
      (whirIOP_perRoundEscape_of_mca params a aFold B_mca ℓ_mca ℓ_list ha_fold hmca hlist)
      (fun _ _ pref _ _ hge => by rw [whirGoodStep, ite_eq_right (not_lt.mpr hge)]; trivial))
    hdec 0 σ hFS hMT

/-- **End-to-end adaptive BCS-ROM soundness for WHIR using only prover budgets `(t_MT, t_FS)`:**
automatically plugs in WHIR's succinct verifier Merkle cost
`params.proofOracleQueries * (params.dMax + 1)`. -/
theorem whirBCS_romSoundness_bound_of_prover_mca [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (B_mca ℓ_mca ℓ_list : Fin params.M → ℕ)
    (ha_fold : ∀ i : Fin params.M, a i.castSucc ≤ 2 * aFold i)
    (hmca : ∀ i : Fin params.M,
      HasRSLineMCA (params.sqEvalPt i) (params.dim i.succ) (aFold i) (B_mca i) (ℓ_mca i))
    (hlist : ∀ (i : Fin params.M) (w : Fin (params.domainSize i.succ) → F),
      (agreePolyList (params.evalPt i.succ) (params.dim i.succ) w (a i.succ)).card ≤ ℓ_list i)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (WHIRStmt params) (WHIRChalOf params))
      (WHIRStmt params × BCSProof params.numRounds F)}
    {t_MT t_FS : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS) :
    let qV := params.proofOracleQueries * (params.dMax + 1)
    bcsSoundnessGame (whirIOP params) encSym (whirProximityLang params (a 0)) P σ true ≤
      ((t_FS + params.numRounds : ℕ) : ℝ≥0∞) *
          (whirSupRBRError params a aFold B_mca ℓ_mca ℓ_list +
            ((t_FS + params.numRounds : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (WHIRChalOf params))) +
        ((t_MT + qV : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + qV) + params.numRounds * (t_FS + params.numRounds) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_bound_of_prover_verifier (whirIOP_rbrSound params a aFold)
    (iopEscape_le_sup_of_perRound (whirRoundEscape params a aFold B_mca ℓ_mca ℓ_list)
      (whirIOP_perRoundEscape_of_mca params a aFold B_mca ℓ_mca ℓ_list ha_fold hmca hlist)
      (fun _ _ pref _ _ hge => by rw [whirGoodStep, ite_eq_right (not_lt.mpr hge)]; trivial))
    hdec 0 σ hMT hFS (fun x prf _ => isCostBounded_bcsMTCost_whirVerifyROM params encSym x prf)

/-! #### Unconditional Unique-Decoding Regime -/

private theorem whir_unique_mca_inst [Finite F] (params : WHIRParams F)
    (aFold : Fin params.M → ℕ)
    (huniq_fold : ∀ i : Fin params.M, params.halfDomainSize i + params.dim i.succ ≤ 2 * aFold i)
    (i : Fin params.M) :
    HasRSLineMCA (params.sqEvalPt i) (params.dim i.succ) (aFold i) (params.halfDomainSize i) 1 := by
  simpa only [Fintype.card_fin] using
    hasRSLineMCA_of_unique (params.sqEvalPt_injective i)
      (by simpa only [Fintype.card_fin] using huniq_fold i)

private theorem whir_unique_list_inst [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ)
    (huniq_next : ∀ i : Fin params.M, params.domainSize i.succ + params.dim i.succ ≤ 2 * a i.succ)
    (i : Fin params.M) (w : Fin (params.domainSize i.succ) → F) :
    (agreePolyList (params.evalPt i.succ) (params.dim i.succ) w (a i.succ)).card ≤ 1 :=
  card_agreePolyList_le_one_of_unique (params.evalPt_injective i.succ)
    (by simpa only [Fintype.card_fin] using huniq_next i) w

/-- **Unconditional unique-decoding interactive WHIR soundness:** whenever each folded domain and
next domain lie within unique decoding (`halfDomainSize i + dim i.succ ≤ 2 * aFold i` and
`domainSize i.succ + dim i.succ ≤ 2 * a i.succ`), OOD collisions vanish and `whirIOP` achieves
explicit unconditional soundness against all adaptive provers. -/
theorem whirIOP_interactiveGame_le_of_unique [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (ha_fold : ∀ i : Fin params.M, a i.castSucc ≤ 2 * aFold i)
    (huniq_fold : ∀ i : Fin params.M, params.halfDomainSize i + params.dim i.succ ≤ 2 * aFold i)
    (huniq_next : ∀ i : Fin params.M, params.domainSize i.succ + params.dim i.succ ≤ 2 * a i.succ)
    {stmt : WHIRStmt params} (hstmt : stmt ∉ whirProximityLang params (a 0))
    (P : InteractiveIOPProver params.dMax F (WHIRChalOf params)) :
    iopInteractiveGame (whirIOP params) stmt P true ≤
      whirSumError params a aFold params.halfDomainSize (fun _ => 1) (fun _ => 1) :=
  whirIOP_interactiveGame_le_of_mca params a aFold params.halfDomainSize (fun _ => 1) (fun _ => 1)
    ha_fold (whir_unique_mca_inst params aFold huniq_fold)
    (whir_unique_list_inst params a huniq_next) hstmt P

/-- **Unconditional unique-decoding adaptive two-channel BCS-ROM soundness for WHIR.** -/
theorem whirBCS_romSoundness_bound_of_unique [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (ha_fold : ∀ i : Fin params.M, a i.castSucc ≤ 2 * aFold i)
    (huniq_fold : ∀ i : Fin params.M, params.halfDomainSize i + params.dim i.succ ≤ 2 * aFold i)
    (huniq_next : ∀ i : Fin params.M, params.domainSize i.succ + params.dim i.succ ≤ 2 * a i.succ)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (WHIRStmt params) (WHIRChalOf params))
      (WHIRStmt params × BCSProof params.numRounds F)}
    {t_MT t_FS : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS) :
    let qV := params.proofOracleQueries * (params.dMax + 1)
    bcsSoundnessGame (whirIOP params) encSym (whirProximityLang params (a 0)) P σ true ≤
      ((t_FS + params.numRounds : ℕ) : ℝ≥0∞) *
          (whirSupRBRError params a aFold params.halfDomainSize (fun _ => 1) (fun _ => 1) +
            ((t_FS + params.numRounds : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (WHIRChalOf params))) +
        ((t_MT + qV : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + qV) + params.numRounds * (t_FS + params.numRounds) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  whirBCS_romSoundness_bound_of_prover_mca params a aFold params.halfDomainSize (fun _ => 1)
    (fun _ => 1) ha_fold (whir_unique_mca_inst params aFold huniq_fold)
    (whir_unique_list_inst params a huniq_next) hdec σ hMT hFS

/-! #### Unconditional Beyond-Unique-Decoding Regime (Cubic MCA + Johnson List Decoding) -/

/-- Explicit per-round MCA bad-challenge budget beyond unique decoding. -/
noncomputable def whirBeyondUniqueMCABound (params : WHIRParams F) (aFold : Fin params.M → ℕ)
    (i : Fin params.M) : ℕ :=
  ⌊curveMcaBound (params.halfDomainSize i)
    (params.halfDomainSize i - params.dim i.succ + 1) 1 1 (aFold i)⌋₊

/-- Explicit per-round MCA canonical list-size bound beyond unique decoding. -/
noncomputable def whirBeyondUniqueMCAList (params : WHIRParams F) (aFold : Fin params.M → ℕ)
    (i : Fin params.M) : ℕ :=
  ⌊johnsonListBound (params.halfDomainSize i)
    (params.halfDomainSize i - params.dim i.succ + 1) (params.halfDomainSize i - aFold i)⌋₊

/-- Explicit Johnson list-size bound on `L_{i+1}` for OOD list collapse. -/
def whirJohnsonList (params : WHIRParams F) (a : Fin (params.M + 1) → ℕ) (i : Fin params.M) : ℕ :=
  (params.domainSize i.succ * (a i.succ - (params.dim i.succ - 1))) /
    (a i.succ ^ 2 - params.domainSize i.succ * (params.dim i.succ - 1))

private theorem whir_beyond_unique_mca_inst [Finite F] (params : WHIRParams F)
    (aFold : Fin params.M → ℕ) (ha_le : ∀ i : Fin params.M, aFold i ≤ params.halfDomainSize i)
    (hgap : ∀ i : Fin params.M,
      0 < (1 - ((params.halfDomainSize i - aFold i : ℕ) : ℝ) / params.halfDomainSize i) ^ 3 -
        (1 - ((params.halfDomainSize i - params.dim i.succ + 1 : ℕ) : ℝ) /
          params.halfDomainSize i))
    (i : Fin params.M) :
    HasRSLineMCA (params.sqEvalPt i) (params.dim i.succ) (aFold i)
      (whirBeyondUniqueMCABound params aFold i) (whirBeyondUniqueMCAList params aFold i) := by
  have hdim_le : params.dim i.succ ≤ params.halfDomainSize i := by
    have h1 := params.domainSize_eq_two_mul_half i
    have h2 := params.dim_castSucc_eq_two_mul_succ i
    have h3 : params.dim i.castSucc ≤ params.domainSize i.castSucc :=
      Nat.pow_le_pow_right (by omega) (params.hdom_ge i.castSucc)
    omega
  simpa only [Fintype.card_fin, whirBeyondUniqueMCABound, whirBeyondUniqueMCAList] using
    hasRSLineMCA_beyond_unique (params.sqEvalPt_injective i) Nat.one_le_two_pow
      (by simpa only [Fintype.card_fin] using hdim_le)
      (by simpa only [Fintype.card_fin] using ha_le i)
      (by simpa only [Fintype.card_fin] using hgap i)

private theorem whir_beyond_unique_list_inst [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ)
    (hjohnson : ∀ i : Fin params.M,
      params.domainSize i.succ * (params.dim i.succ - 1) < a i.succ ^ 2)
    (i : Fin params.M) (w : Fin (params.domainSize i.succ) → F) :
    (agreePolyList (params.evalPt i.succ) (params.dim i.succ) w (a i.succ)).card ≤
      whirJohnsonList params a i := by
  simpa only [Fintype.card_fin, whirJohnsonList] using
    card_agreePolyList_le_of_johnson (params.evalPt_injective i.succ) Nat.one_le_two_pow
      (by simpa only [Fintype.card_fin] using hjohnson i) w

/-- **Unconditional beyond-unique-decoding interactive WHIR soundness:** holds under
`(1 - δ_fold) ^ 3 > ρ_fold` on every squared domain `L_i^{(2)}` (where
`ρ_fold = (dim_{i+1} - 1) / |L_i^{(2)}|`; this cubic threshold reaches strictly past the
unique-decoding radius `(1 - ρ_fold) / 2` only when `ρ_fold < √5 - 2 ≈ 0.2361`) together with the
Johnson condition `|L_{i+1}| * (dim_{i+1} - 1) < a_{i+1} ^ 2` on every next domain `L_{i+1}`. -/
theorem whirIOP_interactiveGame_le_beyond_unique [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (ha_fold : ∀ i : Fin params.M, a i.castSucc ≤ 2 * aFold i)
    (ha_le : ∀ i : Fin params.M, aFold i ≤ params.halfDomainSize i)
    (hgap : ∀ i : Fin params.M,
      0 < (1 - ((params.halfDomainSize i - aFold i : ℕ) : ℝ) / params.halfDomainSize i) ^ 3 -
        (1 - ((params.halfDomainSize i - params.dim i.succ + 1 : ℕ) : ℝ) /
          params.halfDomainSize i))
    (hjohnson : ∀ i : Fin params.M,
      params.domainSize i.succ * (params.dim i.succ - 1) < a i.succ ^ 2)
    {stmt : WHIRStmt params} (hstmt : stmt ∉ whirProximityLang params (a 0))
    (P : InteractiveIOPProver params.dMax F (WHIRChalOf params)) :
    iopInteractiveGame (whirIOP params) stmt P true ≤
      whirSumError params a aFold (whirBeyondUniqueMCABound params aFold)
        (whirBeyondUniqueMCAList params aFold) (whirJohnsonList params a) :=
  whirIOP_interactiveGame_le_of_mca params a aFold
    (whirBeyondUniqueMCABound params aFold) (whirBeyondUniqueMCAList params aFold)
    (whirJohnsonList params a) ha_fold
    (whir_beyond_unique_mca_inst params aFold ha_le hgap)
    (whir_beyond_unique_list_inst params a hjohnson) hstmt P

/-- **Unconditional beyond-unique-decoding adaptive two-channel BCS-ROM soundness for WHIR.** -/
theorem whirBCS_romSoundness_bound_beyond_unique [Fintype F] (params : WHIRParams F)
    (a : Fin (params.M + 1) → ℕ) (aFold : Fin params.M → ℕ)
    (ha_fold : ∀ i : Fin params.M, a i.castSucc ≤ 2 * aFold i)
    (ha_le : ∀ i : Fin params.M, aFold i ≤ params.halfDomainSize i)
    (hgap : ∀ i : Fin params.M,
      0 < (1 - ((params.halfDomainSize i - aFold i : ℕ) : ℝ) / params.halfDomainSize i) ^ 3 -
        (1 - ((params.halfDomainSize i - params.dim i.succ + 1 : ℕ) : ℝ) /
          params.halfDomainSize i))
    (hjohnson : ∀ i : Fin params.M,
      params.domainSize i.succ * (params.dim i.succ - 1) < a i.succ ^ 2)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (WHIRStmt params) (WHIRChalOf params))
      (WHIRStmt params × BCSProof params.numRounds F)}
    {t_MT t_FS : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS) :
    let qV := params.proofOracleQueries * (params.dMax + 1)
    bcsSoundnessGame (whirIOP params) encSym (whirProximityLang params (a 0)) P σ true ≤
      ((t_FS + params.numRounds : ℕ) : ℝ≥0∞) *
          (whirSupRBRError params a aFold (whirBeyondUniqueMCABound params aFold)
              (whirBeyondUniqueMCAList params aFold) (whirJohnsonList params a) +
            ((t_FS + params.numRounds : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (WHIRChalOf params))) +
        ((t_MT + qV : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + qV) + params.numRounds * (t_FS + params.numRounds) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  whirBCS_romSoundness_bound_of_prover_mca params a aFold
    (whirBeyondUniqueMCABound params aFold) (whirBeyondUniqueMCAList params aFold)
    (whirJohnsonList params a) ha_fold
    (whir_beyond_unique_mca_inst params aFold ha_le hgap)
    (whir_beyond_unique_list_inst params a hjohnson) hdec σ hMT hFS

end EndToEndSoundness

/-! ### Concrete Unique-Decoding (`ZMod 97`) & Beyond-Unique (`ZMod 1153`) Witnesses -/

private theorem zeroWord_powWeight_not_mem_whirProximityLang {F : Type} [Field F] [DecidableEq F]
    (p : WHIRParams F) {a0 : ℕ} (ha0 : p.dim 0 ≤ a0) (x : F) :
    (⟨fun _ => 0, powWeight (p.vars 0) x, 1⟩ : WHIRStmt p) ∉ whirProximityLang p a0 := by
  rintro ⟨f, hf_deg, hf_sum, hf_card⟩
  have hf_ev : f.eval x = 1 := (hypercubeWeightSum_powWeight (p.vars 0) x hf_deg).symm.trans hf_sum
  have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hf_ev
  have hle : ((rsAgreeSet (p.evalPt 0) (fun _ => (0 : F)) f).image (p.evalPt 0)).card ≤
      f.natDegree :=
    Polynomial.card_le_natDegree_of_forall_eval_eq_zero hf_ne fun y hy => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hj).2
  rw [Finset.card_image_of_injective _ (p.evalPt_injective 0)] at hle
  have hdeg_lt : f.natDegree < p.dim 0 :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_ne).mpr hf_deg
  have hcard_ge : a0 ≤ (rsAgreeSet (p.evalPt 0) (fun _ => (0 : F)) f).card := hf_card
  omega

private theorem whirSumError_one_lt_one {F : Type} [Field F] [Fintype F]
    (params : WHIRParams F) (hM : params.M = 1)
    (a : Fin (params.M + 1) → ℕ) (aFold B_mca ℓ_mca ℓ_list : Fin params.M → ℕ)
    (i0 : Fin params.M) {q : ℕ} (hq : Fintype.card F = q)
    (hreal : ((B_mca i0 + 2 * ℓ_mca i0 : ℕ) : ℝ) / q +
      ((ℓ_list i0).choose 2 : ℝ) * (((params.dim i0.succ - 1 : ℕ) : ℝ) / q) ^ params.sOOD +
      ((((aFold i0 - 1 : ℕ) : ℝ) / params.halfDomainSize i0) ^ params.tShift +
        ((ℓ_list i0 * (params.sOOD + params.tShift) : ℕ) : ℝ) / q) +
      (((a (Fin.last params.M) - 1 : ℕ) : ℝ) / params.domainSize (Fin.last params.M)) ^
        params.tFinal < 1) :
    whirSumError params a aFold B_mca ℓ_mca ℓ_list < 1 := by
  have huniq : (Finset.univ : Finset (Fin params.M)) = {i0} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    rw [← hq]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hhalf_pos : (0 : ℝ) < (params.halfDomainSize i0 : ℝ) := by
    rw [WHIRParams.halfDomainSize]
    positivity
  have hlast_pos : (0 : ℝ) < (params.domainSize (Fin.last params.M) : ℝ) := by
    rw [WHIRParams.domainSize]
    positivity
  rw [whirSumError, huniq, Finset.sum_singleton, hq, ← ENNReal.ofReal_one]
  refine (le_of_eq ?_).trans_lt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal)
  symm
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_div_of_pos hq_pos, ENNReal.ofReal_div_of_pos hq_pos,
    ENNReal.ofReal_div_of_pos hq_pos, ENNReal.ofReal_div_of_pos hhalf_pos,
    ENNReal.ofReal_div_of_pos hlast_pos]
  simp only [ENNReal.ofReal_natCast]

private example :
    ∃ (_ : Fact (Nat.Prime 97)) (h2 : (2 : ZMod 97) ≠ 0) (hprim : IsPrimitiveRoot (8 : ZMod 97) 16),
      let p := WHIRParams.constantDomain (F := ZMod 97) 1 2 4 1 2 2 1 8
        (by decide) (by decide) (by decide) (by decide) one_ne_zero h2 hprim
      let a : Fin 2 → ℕ := ![10, 9]
      let aFold : Fin 1 → ℕ := ![5]
      let stmtBad : WHIRStmt p := ⟨fun _ => 0, powWeight 2 5, 1⟩
      stmtBad ∉ whirProximityLang p (a 0) ∧
      whirSumError p a aFold p.halfDomainSize (fun _ => 1) (fun _ => 1) < 1 ∧
      (∀ P : InteractiveIOPProver p.dMax (ZMod 97) (WHIRChalOf p),
        iopInteractiveGame (whirIOP p) stmtBad P true ≤
          whirSumError p a aFold p.halfDomainSize (fun _ => 1) (fun _ => 1)) ∧
      (∀ {encSym : ZMod 97 → List Bool} {decSym : List Bool → ZMod 97},
        Function.LeftInverse decSym encSym → ∀ (σ t_MT t_FS : ℕ)
        (P : OracleComp (BCSROMSpec (WHIRStmt p) (WHIRChalOf p))
          (WHIRStmt p × BCSProof p.numRounds (ZMod 97))),
        IsCostBounded bcsMTCost P t_MT → IsCostBounded bcsFSCost P t_FS →
          let qV := p.proofOracleQueries * (p.dMax + 1)
          bcsSoundnessGame (whirIOP p) encSym (whirProximityLang p (a 0)) P σ true ≤
            ((t_FS + p.numRounds : ℕ) : ℝ≥0∞) *
                (whirSupRBRError p a aFold p.halfDomainSize (fun _ => 1) (fun _ => 1) +
                  ((t_FS + p.numRounds : ℕ) : ℝ≥0∞) *
                    ((1 : ℝ≥0∞) / Fintype.card (WHIRChalOf p))) +
              ((t_MT + qV : ℕ) : ℝ≥0∞) *
                (((3 * (t_MT + qV) + p.numRounds * (t_FS + p.numRounds) : ℕ) : ℝ≥0∞) *
                  ((1 : ℝ≥0∞) / 2 ^ σ))) := by
  have hprim16 : IsPrimitiveRoot (8 : ZMod 97) 16 :=
    IsPrimitiveRoot.mk_of_lt (8 : ZMod 97) (by decide) (by decide) fun l hl hlt => by
      interval_cases l <;> decide
  have h2_ne : (2 : ZMod 97) ≠ 0 := by decide
  have : Fact (Nat.Prime 97) := ⟨by decide⟩
  refine ⟨this, h2_ne, hprim16, ?_⟩
  intro p a aFold stmtBad
  have hnotmem : stmtBad ∉ whirProximityLang p (a 0) :=
    zeroWord_powWeight_not_mem_whirProximityLang p (show 4 ≤ 10 from by decide) 5
  have hlt1 : whirSumError p a aFold p.halfDomainSize (fun _ => 1) (fun _ => 1) < 1 :=
    whirSumError_one_lt_one p rfl a aFold p.halfDomainSize (fun _ => 1) (fun _ => 1)
      ⟨0, Nat.zero_lt_one⟩ (ZMod.card 97) (by
        change ((8 + 2 * 1 : ℕ) : ℝ) / 97 +
          ((1 : ℕ).choose 2 : ℝ) * (((2 - 1 : ℕ) : ℝ) / 97) ^ 1 +
          ((((5 - 1 : ℕ) : ℝ) / 8) ^ 2 + ((1 * (1 + 2) : ℕ) : ℝ) / 97) +
          (((9 - 1 : ℕ) : ℝ) / 16) ^ 2 < 1
        norm_num)
  have ha_fold : ∀ i : Fin p.M, a i.castSucc ≤ 2 * aFold i :=
    Fin.forall_fin_one.mpr (by
      change 10 ≤ 2 * 5
      decide)
  have huf : ∀ i : Fin p.M, p.halfDomainSize i + p.dim i.succ ≤ 2 * aFold i :=
    Fin.forall_fin_one.mpr (by
      change 8 + 2 ≤ 2 * 5
      decide)
  have hun : ∀ i : Fin p.M, p.domainSize i.succ + p.dim i.succ ≤ 2 * a i.succ :=
    Fin.forall_fin_one.mpr (by
      change 16 + 2 ≤ 2 * 9
      decide)
  refine ⟨hnotmem, hlt1,
    fun P => whirIOP_interactiveGame_le_of_unique p a aFold ha_fold huf hun hnotmem P,
    fun hdec σ _ _ P hMT hFS =>
      whirBCS_romSoundness_bound_of_unique p a aFold ha_fold huf hun hdec σ hMT hFS⟩

private example :
    ∃ (_ : Fact (Nat.Prime 1153)) (h2 : (2 : ZMod 1153) ≠ 0)
        (hprim : IsPrimitiveRoot (194 : ZMod 1153) 32),
      let p := WHIRParams.constantDomain (F := ZMod 1153) 1 2 5 2 3 2 1 194
        (by decide) (by decide) (by decide) (by decide) one_ne_zero h2 hprim
      let a : Fin 2 → ℕ := ![16, 6]
      let aFold : Fin 1 → ℕ := ![8]
      let stmtBad : WHIRStmt p := ⟨fun _ => 0, powWeight 2 5, 1⟩
      stmtBad ∉ whirProximityLang p (a 0) ∧
      2 * aFold 0 < p.halfDomainSize ⟨0, Nat.zero_lt_one⟩ + p.dim 1 ∧
      2 * a 1 < p.domainSize 1 + p.dim 1 ∧
      whirBeyondUniqueMCABound p aFold ⟨0, Nat.zero_lt_one⟩ = 464 ∧
      whirBeyondUniqueMCAList p aFold ⟨0, Nat.zero_lt_one⟩ = 5 ∧
      whirJohnsonList p a ⟨0, Nat.zero_lt_one⟩ = 40 ∧
      whirSumError p a aFold (whirBeyondUniqueMCABound p aFold)
        (whirBeyondUniqueMCAList p aFold) (whirJohnsonList p a) < 1 ∧
      (∀ P : InteractiveIOPProver p.dMax (ZMod 1153) (WHIRChalOf p),
        iopInteractiveGame (whirIOP p) stmtBad P true ≤
          whirSumError p a aFold (whirBeyondUniqueMCABound p aFold)
            (whirBeyondUniqueMCAList p aFold) (whirJohnsonList p a)) ∧
      (∀ {encSym : ZMod 1153 → List Bool} {decSym : List Bool → ZMod 1153},
        Function.LeftInverse decSym encSym → ∀ (σ t_MT t_FS : ℕ)
        (P : OracleComp (BCSROMSpec (WHIRStmt p) (WHIRChalOf p))
          (WHIRStmt p × BCSProof p.numRounds (ZMod 1153))),
        IsCostBounded bcsMTCost P t_MT → IsCostBounded bcsFSCost P t_FS →
          let qV := p.proofOracleQueries * (p.dMax + 1)
          bcsSoundnessGame (whirIOP p) encSym (whirProximityLang p (a 0)) P σ true ≤
            ((t_FS + p.numRounds : ℕ) : ℝ≥0∞) *
                (whirSupRBRError p a aFold (whirBeyondUniqueMCABound p aFold)
                    (whirBeyondUniqueMCAList p aFold) (whirJohnsonList p a) +
                  ((t_FS + p.numRounds : ℕ) : ℝ≥0∞) *
                    ((1 : ℝ≥0∞) / Fintype.card (WHIRChalOf p))) +
              ((t_MT + qV : ℕ) : ℝ≥0∞) *
                (((3 * (t_MT + qV) + p.numRounds * (t_FS + p.numRounds) : ℕ) : ℝ≥0∞) *
                  ((1 : ℝ≥0∞) / 2 ^ σ))) := by
  have hprim32 : IsPrimitiveRoot (194 : ZMod 1153) 32 :=
    IsPrimitiveRoot.mk_of_lt (194 : ZMod 1153) (by decide) (by decide) fun l hl hlt => by
      interval_cases l <;> decide
  have h2_ne : (2 : ZMod 1153) ≠ 0 := by decide
  have hprime : Nat.Prime 1153 := by norm_num
  have : Fact (Nat.Prime 1153) := ⟨hprime⟩
  refine ⟨this, h2_ne, hprim32, ?_⟩
  intro p a aFold stmtBad
  have hnotmem : stmtBad ∉ whirProximityLang p (a 0) :=
    zeroWord_powWeight_not_mem_whirProximityLang p (show 4 ≤ 16 from by decide) 5
  have hmca_val : whirBeyondUniqueMCABound p aFold ⟨0, Nat.zero_lt_one⟩ = 464 := by
    change ⌊curveMcaBound 16 15 1 1 8⌋₊ = 464
    rw [show curveMcaBound 16 15 1 1 8 = (464 : ℕ) from by
      unfold curveMcaBound
      norm_num, Nat.floor_natCast]
  have hlist_val : whirBeyondUniqueMCAList p aFold ⟨0, Nat.zero_lt_one⟩ = 5 := by
    change ⌊johnsonListBound 16 15 8⌋₊ = 5
    rw [show johnsonListBound 16 15 8 = (5 : ℕ) from by
      unfold johnsonListBound
      norm_num, Nat.floor_natCast]
  have hj_val : whirJohnsonList p a ⟨0, Nat.zero_lt_one⟩ = 40 :=
    show 32 * (6 - (2 - 1)) / (6 ^ 2 - 32 * (2 - 1)) = 40 from by decide
  have hlt1 : whirSumError p a aFold (whirBeyondUniqueMCABound p aFold)
      (whirBeyondUniqueMCAList p aFold) (whirJohnsonList p a) < 1 :=
    whirSumError_one_lt_one p rfl a aFold _ _ _ ⟨0, Nat.zero_lt_one⟩ (ZMod.card 1153) (by
      rw [hmca_val, hlist_val, hj_val]
      change ((464 + 2 * 5 : ℕ) : ℝ) / 1153 +
        ((40 : ℕ).choose 2 : ℝ) * (((2 - 1 : ℕ) : ℝ) / 1153) ^ 2 +
        ((((8 - 1 : ℕ) : ℝ) / 16) ^ 3 + ((40 * (2 + 3) : ℕ) : ℝ) / 1153) +
        (((6 - 1 : ℕ) : ℝ) / 32) ^ 2 < 1
      rw [show (40 : ℕ).choose 2 = 780 from by decide]
      norm_num)
  have ha_fold : ∀ i : Fin p.M, a i.castSucc ≤ 2 * aFold i :=
    Fin.forall_fin_one.mpr (show 16 ≤ 2 * 8 from by decide)
  have ha_le : ∀ i : Fin p.M, aFold i ≤ p.halfDomainSize i :=
    Fin.forall_fin_one.mpr (show 8 ≤ 16 from by decide)
  have hgap : ∀ i : Fin p.M,
      0 < (1 - ((p.halfDomainSize i - aFold i : ℕ) : ℝ) / p.halfDomainSize i) ^ 3 -
        (1 - ((p.halfDomainSize i - p.dim i.succ + 1 : ℕ) : ℝ) / p.halfDomainSize i) :=
    Fin.forall_fin_one.mpr (show 0 < (1 - ((16 - 8 : ℕ) : ℝ) / (16 : ℕ)) ^ 3 -
      (1 - ((16 - 2 + 1 : ℕ) : ℝ) / (16 : ℕ)) from by norm_num)
  have hjohnson : ∀ i : Fin p.M, p.domainSize i.succ * (p.dim i.succ - 1) < a i.succ ^ 2 :=
    Fin.forall_fin_one.mpr (show 32 * (2 - 1) < 6 ^ 2 from by decide)
  refine ⟨hnotmem, show 2 * 8 < 16 + 2 from by decide, show 2 * 6 < 32 + 2 from by decide,
    hmca_val, hlist_val, hj_val, hlt1,
    fun P =>
      whirIOP_interactiveGame_le_beyond_unique p a aFold ha_fold ha_le hgap hjohnson hnotmem P,
    fun hdec σ _ _ P hMT hFS =>
      whirBCS_romSoundness_bound_beyond_unique p a aFold ha_fold ha_le hgap hjohnson hdec σ hMT
        hFS⟩

end Cslib.Crypto.Protocols.WHIR
