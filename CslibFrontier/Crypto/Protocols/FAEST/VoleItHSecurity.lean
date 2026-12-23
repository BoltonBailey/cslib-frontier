/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness
public import CslibFrontier.Crypto.Protocols.FAEST.VoleHash
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.UniformBound

/-!
# 5-Move Ideal-Commitment VOLE-in-the-Head IOP: Grinding RBR and Classical-ROM Soundness

Formalizes the 5-move (2-round, depth-0) ideal-commitment VOLE-in-the-Head `PublicCoinIOP`
and its deterministic-extraction round-by-round (RBR) and classical-ROM BCS knowledge soundness
bounds (advancing #4987). A single parameterized construction `voleItHIdeal5MoveIOPWith` takes a
partial final-challenge decoder `decode : C → Option F`, unifying:

* `voleItHIdeal5MoveIOP`: baseline 5-move IOP over an injective challenge embedding `ι : C ↪ F`
  (`decode c = some (ι c)`), with round-1 QuickSilver escape `d_zk / |C|`.
* `voleItHIdeal5MoveGrindingIOP`: FAEST-style 5-move IOP over raw `λ`-bit challenges checking
  `grindingAccepted pChal` before decoding the `λ - w_grind` non-grinding bits via
  `grindingAcceptedEquiv`, with round-1 QuickSilver escape `d_zk / 2 ^ λ`.

Inline private examples at the end of the file check (1) strict non-vacuity `0 < LHS ≤ RHS < 1`
of `voleItHIdeal5Move_rom_knowledgeSoundness_bound` over `Cslib.BinaryField 4` (`|F| = 16`,
`σ = 16`, 2-query guessing prover on `X_0 = 0` with `w = 1`), (2) tightness of the `ε_vh` branch
of `voleItHIdeal5MoveIOP_rbr_escape_le` at `τ = 2` with inconsistent `uTrees` and a valid witness
`w = 0` (`LHS = 1 / 2 = ε_vh > 1 / 16 = |F|⁻¹`), and (3) the `w_grind > 0` grinding branch
(`λ = 6`, `w_grind = 2`, `nonGrindingBits = 4` over `Cslib.BinaryField 4`), verifying rejection on
`fun _ => true`, completeness on an accepted challenge, strict `0 < LHS ≤ RHS < 1` for round-1
`voleItHIdeal5MoveGrindingIOP_rbr_escape_le`, and `LHS ≤ RHS < 1` for
`voleItHIdeal5MoveGrinding_rom_knowledgeSoundness_bound`.

## Scope

* **Ideal-commitment model:** `VoleItHCommit` commits `(w, v, uTrees)` directly in a single
  depth-0 round-0 oracle leaf rather than parsing raw BAVC wire-format openings or deriving
  `(w, v)` from `uTrees`. Consequently, `uTrees` consistency is checked by `H_vh` in parallel
  with the QuickSilver check on `(w, v)`, not yet algebraically tied to `(w, v)` (tracked in
  #4987).
* **Consistency vs. witness-only bounds:** `voleItHDoomedWith` and `voleItHGoodStepWith` enforce
  *both* `uTrees` consistency (`∀ i j, com.uTrees i = com.uTrees j`) and `voleItHRel x com.w` on
  doomed accepting transcripts (`voleItHIdeal5MoveIOPWith_extract_consistent_of_doomed`), so
  `voleItHIdeal5MoveIOPWith_rbr_escape_le` and `voleItHIdeal5MoveGrinding_faest_rbr_escape_le`
  genuinely require `IsUniversalHash` for `H_vh` and yield `max (max ε_vh |F|⁻¹) ε_qs`. Because
  `voleItHRel` itself restricts only `com.w`, the classical-ROM BCS bounds
  `voleItHIdeal5Move_rom_knowledgeSoundness_bound` and
  `voleItHIdeal5MoveGrinding_rom_knowledgeSoundness_bound` drop the `IsUniversalHash` hypothesis and
  achieve the sharper `max |F|⁻¹ ε_qs`.
* **Knowledge-soundness predicate:** RBR extraction uses
  `IOPDeterministicRoundByRoundKnowledgeSoundness`, a strictly stronger deterministic-extraction
  special case than general probabilistic or state-restoration knowledge soundness (open in #6042
  and #5293).
* **Grinding:** `voleItHIdeal5MoveGrindingIOP` models single-shot verifier rejection of raw `λ`-bit
  challenges failing `grindingAccepted`, not Fiat–Shamir grinding amplification (tracked in #4987).
* **Batching schedule:** Move 2 samples `(vhKey, χ)` jointly with a full-randomness vector
  `χ : Fin t → F`; compact-seed `ZKHash` batching and separate-round `chall1`/`chall2` scheduling
  are not modeled here (tracked in #4987).
* **Single-type challenge packing:** `VoleItHChal` packs both rounds' challenges (`vhKey`, `chi`,
  `delta`) into one record because `PublicCoinIOP` uses a single `Chal` type across rounds; each
  round ignores its unused fields, while `Fintype.card (VoleItHChal ...)` reflects all three
  fields in the `(t_FS + 2)² / |Chal|` BCS challenge-collision term.
* **Source correspondence:** explicit-constant bounds in the style of [BaumEtAl2025FAEST]
  (Sections 2.1-2.3, 7.2-7.3, and 9.5.1-9.5.4) and [BaumBMRS2023] (locator not verified); exact
  theorem-number and constant equivalence is not claimed.

## Main definitions

* `Cslib.Crypto.FAEST.VoleItHStmt`, `voleItHRel`, `VoleItHCommit`, `VoleItHReply`, `VoleItHSym`,
  `VoleItHChal`, `voleItHChalEquiv`, `voleItHBatchPoly`.
* `Cslib.Crypto.FAEST.voleItHIdeal5MoveIOPWith`, `voleItHIdeal5MoveIOP`, `grindingDecode`,
  `voleItHIdeal5MoveGrindingIOP`, `voleItHIopExtract`.
* `Cslib.Crypto.FAEST.voleItHDoomedWith`, `voleItHGoodStepWith`, `voleItHDoomed`,
  `voleItHGoodStep`, `voleItHGrindingDoomed`, `voleItHGrindingGoodStep`.

## Main results

* `Cslib.Crypto.FAEST.natDegree_voleItHBatchPoly_le`, `coeff_voleItHBatchPoly`.
* `Cslib.Crypto.FAEST.voleItHIdeal5MoveIOPWith_complete`, `voleItHIdeal5MoveIOP_complete`,
  `voleItHIdeal5MoveGrindingIOP_complete`.
* `Cslib.Crypto.FAEST.voleItHIdeal5MoveIOPWith_extract_consistent_of_doomed`,
  `voleItHIdeal5MoveIOPWith_rbr_knowledgeSoundness`, `voleItHIdeal5MoveIOP_rbr_knowledgeSoundness`,
  `voleItHIdeal5MoveGrindingIOP_rbr_knowledgeSoundness`.
* `Cslib.Crypto.FAEST.voleItHIdeal5MoveIOPWith_rbr_escape_le`, `voleItHIdeal5MoveIOP_rbr_escape_le`,
  `voleItHIdeal5MoveGrindingIOP_rbr_escape_le`, `voleItHIdeal5MoveGrinding_faest_rbr_escape_le`,
  `voleItHIdeal5MoveGrinding_exists_witness_rbr`.
* `Cslib.Crypto.FAEST.voleItHIdeal5MoveWith_rom_knowledgeSoundness_bound`,
  `voleItHIdeal5Move_rom_knowledgeSoundness_bound`,
  `voleItHIdeal5MoveGrinding_rom_knowledgeSoundness_bound`.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head*][BaumBMRS2023], CRYPTO 2023 (locator not verified).
* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST], Version 2.0 (2025),
  Sections 2.1-2.3 (VOLEitH and QuickSilver overview, printed/PDF pp. 6-12), Sections 7.2-7.3
  (Signing and Verification, `w_grind` trailing-zero check on `chall_3`, printed/PDF pp. 56-59),
  and Sections 9.5.1-9.5.4 (FAEST IP/IOP and RBR soundness, printed/PDF pp. 83-92).
* [E. Ben-Sasson, A. Chiesa, and N. Spooner, *Interactive Oracle
  Proofs*][BenSassonChiesaSpooner2016], TCC 2016 (locator not verified).
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Statements, Messages, and Parameterized 5-Move Ideal-Commitment IOP -/

/-- Circuit statement for `t` multivariate polynomial constraints of total degree `≤ d_zk` over `n`
witness wires in `F`. -/
structure VoleItHStmt (F : Type) [CommSemiring F] (n t d_zk : ℕ) where
  /-- Constraint polynomials `F_0, ..., F_{t-1} ∈ F[X_0, ..., X_{n-1}]`. -/
  constraints : Fin t → MvPolynomial (Fin n) F
  /-- Uniform total-degree cap `deg(F_i) ≤ d_zk`. -/
  hdeg : ∀ i : Fin t, (constraints i).totalDegree ≤ d_zk

/-- Computable `DecidableEq` instance for `VoleItHStmt` derived from `[DecidableEq F]`. -/
instance instDecidableEqVoleItHStmt {F : Type} [CommSemiring F] [DecidableEq F]
    {n t d_zk : ℕ} : DecidableEq (VoleItHStmt F n t d_zk) := fun a b =>
  decidable_of_iff (∀ i, a.constraints i = b.constraints i)
    ⟨fun h => by cases a; cases b; congr; exact funext h, fun h i => by rw [h]⟩

/-- Witness relation for `VoleItHStmt`: all `t` constraint polynomials vanish on `w`. -/
@[expose] def voleItHRel {F : Type} [CommSemiring F] {n t d_zk : ℕ}
    (x : VoleItHStmt F n t d_zk) (w : Fin n → F) : Prop :=
  ∀ i : Fin t, MvPolynomial.eval w (x.constraints i) = 0

/-- Move-1 ideal-commitment prover tuple: witness `w`, VOLE masks `v`, and `τ` vectors `uTrees`. -/
structure VoleItHCommit (F X : Type) (n τ : ℕ) where
  /-- Committed witness vector extracted straight-line from the round-0 oracle. -/
  w : Fin n → F
  /-- VOLE mask vector `v` authenticating `w`. -/
  v : Fin n → F
  /-- Per-repetition VOLE vectors across the `τ` BAVC trees. -/
  uTrees : Fin τ → X

/-- Move-3 prover response: `voleHash` digest `uTilde` and degree-`< d_zk` QuickSilver reply. -/
structure VoleItHReply (F Y : Type) (d_zk : ℕ) where
  /-- Consistency-hash digest of the VOLE vector. -/
  uTilde : Y
  /-- Degree-`< d_zk` coefficients of the batched QuickSilver polynomial. -/
  qsReply : Fin d_zk → F

/-- Oracle alphabet for the 2-round (5-move) VOLEitH `PublicCoinIOP`. -/
abbrev VoleItHSym (F X Y : Type) (n τ d_zk : ℕ) : Type :=
  VoleItHCommit F X n τ ⊕ VoleItHReply F Y d_zk

/-- Verifier public-coin challenge record carrying the consistency-hash key `vhKey`, the
QuickSilver linear-batching vector `chi`, and the final VOLE challenge element `delta`. -/
@[ext]
structure VoleItHChal (F K_vh : Type) (t : ℕ) (C : Type) where
  /-- Consistency-hash key sampled in Move 2. -/
  vhKey : K_vh
  /-- QuickSilver linear-batching vector `χ` sampled in Move 2. -/
  chi : Fin t → F
  /-- Final VOLE challenge element sampled in Move 4. -/
  delta : C
  deriving DecidableEq

/-- Canonical equivalence between `VoleItHChal F K_vh t C` and `K_vh × (Fin t → F) × C`. -/
@[expose] def voleItHChalEquiv (F K_vh : Type) (t : ℕ) (C : Type) :
    VoleItHChal F K_vh t C ≃ K_vh × (Fin t → F) × C where
  toFun c := (c.vhKey, (c.chi, c.delta))
  invFun
    | (k, (χ, cd)) => ⟨k, χ, cd⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Fintype` instance for `VoleItHChal`. -/
instance instFintypeVoleItHChal {F K_vh C : Type} {t : ℕ}
    [Fintype F] [Fintype K_vh] [Fintype C] :
    Fintype (VoleItHChal F K_vh t C) :=
  Fintype.ofEquiv _ (voleItHChalEquiv F K_vh t C).symm

/-- `Nonempty` instance for `VoleItHChal`. -/
instance instNonemptyVoleItHChal {F K_vh C : Type} {t : ℕ}
    [Nonempty F] [Nonempty K_vh] [Nonempty C] :
    Nonempty (VoleItHChal F K_vh t C) :=
  Nonempty.map (voleItHChalEquiv F K_vh t C).symm inferInstance

section Algebra

variable {F : Type} [CommRing F]

/-- Batched QuickSilver homogenized polynomial `∑ i, C (χ i) * qsHomogPoly d_zk (F_i) w v`. -/
@[expose] noncomputable def voleItHBatchPoly {n t d_zk : ℕ} (x : VoleItHStmt F n t d_zk)
    (χ : Fin t → F) (w v : Fin n → F) : Polynomial F :=
  ∑ i : Fin t, Polynomial.C (χ i) * qsHomogPoly d_zk (x.constraints i) w v

/-- `voleItHBatchPoly` has degree at most `d_zk`. -/
theorem natDegree_voleItHBatchPoly_le {n t d_zk : ℕ} (x : VoleItHStmt F n t d_zk)
    (χ : Fin t → F) (w v : Fin n → F) : (voleItHBatchPoly x χ w v).natDegree ≤ d_zk := by
  unfold voleItHBatchPoly
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_qsHomogPoly_le (x.hdeg i) w v)

/-- The degree-`d_zk` coefficient of `voleItHBatchPoly` equals `∑ i, χ i * F_i(w)`. -/
theorem coeff_voleItHBatchPoly {n t d_zk : ℕ} (x : VoleItHStmt F n t d_zk)
    (χ : Fin t → F) (w v : Fin n → F) :
    (voleItHBatchPoly x χ w v).coeff d_zk =
      ∑ i : Fin t, χ i * MvPolynomial.eval w (x.constraints i) := by
  simp only [voleItHBatchPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    coeff_qsHomogPoly_eq_eval (x.hdeg _) w v]

/-- Parameterized 5-move ideal-commitment VOLEitH `PublicCoinIOP 2 0`: Move 1 commits
`(w, v, uTrees)`, Move 2 samples `(vhKey, χ)`, Move 3 sends `(uTilde, qsReply)`, Move 4 samples
`cDelta : C`, and Move 5 checks `H_vh` consistency across all `τ` trees and—when
`decode cDelta = some pt`—the batched QuickSilver identity at `pt` (rejecting on `none`). -/
@[expose] noncomputable def voleItHIdeal5MoveIOPWith [DecidableEq F] {X Y K_vh C : Type}
    [DecidableEq Y] {n t τ d_zk : ℕ} (H_vh : K_vh → X → Y) (decode : C → Option F)
    (v0 : Fin n → F) (u0 : X) :
    PublicCoinIOP 2 0 (VoleItHStmt F n t d_zk) (Fin n → F)
      (VoleItHSym F X Y n τ d_zk) (VoleItHChal F K_vh t C) where
  proveRound j x w pref _ :=
    if hj : j.val = 0 then Sum.inl { w := w, v := v0, uTrees := fun _ => u0 }
    else
      let c0 := pref ⟨0, by have := j.isLt; omega⟩
      let P := voleItHBatchPoly x c0.chi w v0
      Sum.inr { uTilde := H_vh c0.vhKey u0, qsReply := fun k => P.coeff k.val }
  queries _ _ := [(0, 0), (1, 0)]
  decide x chals answers :=
    match answers with
    | [Sum.inl com, Sum.inr rep] =>
      let c0 := chals 0
      decide (∀ i : Fin τ, H_vh c0.vhKey (com.uTrees i) = rep.uTilde) &&
      match decode (chals 1).delta with
      | some pt =>
        decide ((voleItHBatchPoly x c0.chi com.w com.v).eval pt =
          qsPolySum d_zk rep.qsReply pt)
      | none => false
    | _ => false

/-- Straight-line knowledge extractor reading `com.w` directly from the round-0 oracle leaf. -/
@[expose] def voleItHIopExtract {X Y : Type} {n t τ d_zk : ℕ} (_x : VoleItHStmt F n t d_zk)
    (oracles : Fin 2 → OracleTable 0 (VoleItHSym F X Y n τ d_zk)) : Fin n → F :=
  match oracles 0 0 with
  | Sum.inl com => com.w
  | Sum.inr _ => 0

/-- Completeness of `voleItHIdeal5MoveIOPWith` whenever `decode` accepts `(chals 1).delta`. -/
theorem voleItHIdeal5MoveIOPWith_complete [DecidableEq F] {X Y K_vh C : Type} [DecidableEq Y]
    {n t τ d_zk : ℕ} (H_vh : K_vh → X → Y) (decode : C → Option F) (v0 : Fin n → F) (u0 : X)
    {x : VoleItHStmt F n t d_zk} {w : Fin n → F} (hw : voleItHRel x w)
    (chals : Fin 2 → VoleItHChal F K_vh t C)
    (hdec : ∃ pt, decode (chals 1).delta = some pt) :
    iopVerify (voleItHIdeal5MoveIOPWith (t := t) (τ := τ) (d_zk := d_zk) H_vh decode v0 u0)
      x chals (iopProverOracles
        (voleItHIdeal5MoveIOPWith (t := t) (τ := τ) (d_zk := d_zk) H_vh decode v0 u0)
        x w chals) = true := by
  obtain ⟨pt, hpt⟩ := hdec
  simp only [iopVerify, iopAnswers, voleItHIdeal5MoveIOPWith, iopProverOracles, List.map_cons,
    List.map_nil, prefixChallenges, Fin.val_zero, Fin.val_one, ↓reduceDIte, Nat.one_ne_zero,
    Bool.and_eq_true, decide_eq_true_eq, hpt]
  refine ⟨fun _ => rfl, ?_⟩
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_voleItHBatchPoly_le ..)),
    Finset.sum_range_succ, coeff_voleItHBatchPoly,
    Finset.sum_eq_zero (s := Finset.univ) fun i _ => by rw [hw i, mul_zero],
    zero_mul, add_zero, qsPolySum, ← Fin.sum_univ_eq_sum_range]
  rfl

private def voleItHStep0Aux {X Y K_vh C : Type} {n t τ d_zk : ℕ} (checkTrees : Bool)
    (H_vh : K_vh → X → Y) (x : VoleItHStmt F n t d_zk)
    (π₀ : OracleTable 0 (VoleItHSym F X Y n τ d_zk)) (c₀ : VoleItHChal F K_vh t C) : Prop :=
  match π₀ 0 with
  | Sum.inr _ => True
  | Sum.inl com =>
    (∃ i j : Fin τ, H_vh c₀.vhKey (com.uTrees i) ≠ H_vh c₀.vhKey (com.uTrees j)) ∨
    ((checkTrees = true → ∀ i j : Fin τ, com.uTrees i = com.uTrees j) ∧
      (voleItHRel x com.w ∨
        ∑ i : Fin t, c₀.chi i * MvPolynomial.eval com.w (x.constraints i) ≠ 0))

private def voleItHStep1Aux {X Y K_vh C : Type} {n t τ d_zk : ℕ} (checkTrees : Bool)
    (H_vh : K_vh → X → Y) (decode : C → Option F) (x : VoleItHStmt F n t d_zk)
    (π₀ π₁ : OracleTable 0 (VoleItHSym F X Y n τ d_zk))
    (c₀ c₁ : VoleItHChal F K_vh t C) : Prop :=
  match π₀ 0, π₁ 0 with
  | Sum.inl com, Sum.inr rep =>
    (∃ i : Fin τ, H_vh c₀.vhKey (com.uTrees i) ≠ rep.uTilde) ∨
    ((checkTrees = true → ∀ i j : Fin τ, com.uTrees i = com.uTrees j) ∧
      (voleItHRel x com.w ∨
        ¬ ∃ pt, decode c₁.delta = some pt ∧
          (voleItHBatchPoly x c₀.chi com.w com.v).eval pt =
            qsPolySum d_zk rep.qsReply pt))
  | _, _ => True

private def voleItHDoomedAux {X Y K_vh C : Type} {n t τ d_zk : ℕ} (checkTrees : Bool)
    (H_vh : K_vh → X → Y) (decode : C → Option F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C)) : Prop :=
  match pref with
  | [] => True
  | [(π₀, c₀)] => voleItHStep0Aux checkTrees H_vh x π₀ c₀
  | (π₀, c₀) :: (π₁, c₁) :: _ => voleItHStep1Aux checkTrees H_vh decode x π₀ π₁ c₀ c₁

private def voleItHGoodStepAux {X Y K_vh C : Type} {n t τ d_zk : ℕ} (checkTrees : Bool)
    (H_vh : K_vh → X → Y) (decode : C → Option F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk)) (c : VoleItHChal F K_vh t C) : Prop :=
  match pref with
  | [] => voleItHStep0Aux checkTrees H_vh x π c
  | [(π₀, c₀)] => voleItHStep1Aux checkTrees H_vh decode x π₀ π c₀ c
  | _ :: _ :: _ => True

/-- Round-by-round doomed-prefix predicate for `voleItHIdeal5MoveIOPWith`, tracking both `uTrees`
consistency (via `H_vh`) and QuickSilver witness validity. -/
@[expose] def voleItHDoomedWith {X Y K_vh C : Type} {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (decode : C → Option F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C)) : Prop :=
  match pref with
  | [] => True
  | [(π₀, c₀)] =>
    match π₀ 0 with
    | Sum.inr _ => True
    | Sum.inl com =>
      (∃ i j : Fin τ, H_vh c₀.vhKey (com.uTrees i) ≠ H_vh c₀.vhKey (com.uTrees j)) ∨
      ((∀ i j : Fin τ, com.uTrees i = com.uTrees j) ∧
        (voleItHRel x com.w ∨
          ∑ i : Fin t, c₀.chi i * MvPolynomial.eval com.w (x.constraints i) ≠ 0))
  | (π₀, c₀) :: (π₁, c₁) :: _ =>
    match π₀ 0, π₁ 0 with
    | Sum.inl com, Sum.inr rep =>
      (∃ i : Fin τ, H_vh c₀.vhKey (com.uTrees i) ≠ rep.uTilde) ∨
      ((∀ i j : Fin τ, com.uTrees i = com.uTrees j) ∧
        (voleItHRel x com.w ∨
          ¬ ∃ pt, decode c₁.delta = some pt ∧
            (voleItHBatchPoly x c₀.chi com.w com.v).eval pt =
              qsPolySum d_zk rep.qsReply pt))
    | _, _ => True

/-- Round-by-round non-escaping step predicate for `voleItHIdeal5MoveIOPWith`, tracking both
`uTrees` consistency (via `H_vh`) and QuickSilver witness validity. -/
@[expose] def voleItHGoodStepWith {X Y K_vh C : Type} {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (decode : C → Option F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk)) (c : VoleItHChal F K_vh t C) : Prop :=
  match pref with
  | [] => voleItHDoomedWith H_vh decode x [(π, c)]
  | [(π₀, c₀)] => voleItHDoomedWith H_vh decode x [(π₀, c₀), (π, c)]
  | _ :: _ :: _ => True

private theorem voleItHDoomedWith_eq_aux {X Y K_vh C : Type} {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (decode : C → Option F) :
    voleItHDoomedWith (F := F) (n := n) (t := t) (τ := τ) (d_zk := d_zk) H_vh decode =
      voleItHDoomedAux true H_vh decode := by
  funext x pref
  rcases pref with _ | ⟨⟨π₀, c₀⟩, _ | ⟨⟨π₁, c₁⟩, _⟩⟩
  · rfl
  · cases h0 : π₀ 0 <;> simp [voleItHDoomedWith, voleItHDoomedAux, voleItHStep0Aux, h0]
  · cases h0 : π₀ 0 <;> cases h1 : π₁ 0 <;>
      simp [voleItHDoomedWith, voleItHDoomedAux, voleItHStep1Aux, h0, h1]

private theorem voleItHGoodStepWith_eq_aux {X Y K_vh C : Type} {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (decode : C → Option F) :
    voleItHGoodStepWith (F := F) (n := n) (t := t) (τ := τ) (d_zk := d_zk) H_vh decode =
      voleItHGoodStepAux true H_vh decode := by
  funext x pref π c
  rcases pref with _ | ⟨⟨π₀, c₀⟩, _ | _⟩ <;>
    simp [voleItHGoodStepWith, voleItHGoodStepAux, voleItHDoomedWith_eq_aux, voleItHDoomedAux]

/-- The empty transcript prefix satisfies `voleItHDoomedWith`. -/
@[simp] theorem voleItHDoomedWith_nil {X Y K_vh C : Type} {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (decode : C → Option F) (x : VoleItHStmt F n t d_zk) :
    voleItHDoomedWith (τ := τ) H_vh decode x [] :=
  trivial

/-- Appending a `voleItHGoodStepWith` round preserves `voleItHDoomedWith`. -/
theorem voleItHDoomedWith_step {X Y K_vh C : Type} {n t τ d_zk : ℕ}
    {H_vh : K_vh → X → Y} {decode : C → Option F} {x : VoleItHStmt F n t d_zk}
    {pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C)}
    {π : OracleTable 0 (VoleItHSym F X Y n τ d_zk)} {c : VoleItHChal F K_vh t C}
    (hdom : voleItHDoomedWith H_vh decode x pref)
    (hgood : voleItHGoodStepWith H_vh decode x pref π c) :
    voleItHDoomedWith H_vh decode x (pref ++ [(π, c)]) := by
  rcases pref with _ | ⟨_, _ | _⟩ <;> assumption

private theorem extract_of_doomed_aux [DecidableEq F] {X Y K_vh C : Type} [DecidableEq Y]
    {n t τ d_zk : ℕ} (checkTrees : Bool) (H_vh : K_vh → X → Y) (decode : C → Option F)
    (v0 : Fin n → F) (u0 : X) (x : VoleItHStmt F n t d_zk)
    (oracles : Fin 2 → OracleTable 0 (VoleItHSym F X Y n τ d_zk))
    (chals : Fin 2 → VoleItHChal F K_vh t C)
    (hdom : voleItHDoomedAux checkTrees H_vh decode x
      (List.ofFn fun j : Fin 2 => (oracles j, chals j)))
    (hacc : iopVerify (voleItHIdeal5MoveIOPWith (t := t) (τ := τ) (d_zk := d_zk) H_vh decode v0 u0)
      x chals oracles = true) :
    ∃ com, oracles 0 0 = Sum.inl com ∧
      (checkTrees = true → ∀ i j : Fin τ, com.uTrees i = com.uTrees j) ∧
      voleItHRel x com.w := by
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
    voleItHDoomedAux, voleItHStep1Aux] at hdom
  simp only [iopVerify, iopAnswers, voleItHIdeal5MoveIOPWith, List.map_cons, List.map_nil] at hacc
  cases h0 : oracles 0 0 <;> cases h1 : oracles 1 0 <;>
    simp only [h0, h1, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hacc hdom
  rcases hdom with ⟨i, hi⟩ | ⟨hcons, hrel | hbad⟩
  · exact absurd (hacc.1 i) hi
  · exact ⟨_, rfl, hcons, hrel⟩
  · cases hdec : decode (chals 1).delta with
    | none => simp [hdec] at hacc
    | some pt => exact (hbad ⟨pt, hdec, by simpa [hdec] using hacc.2⟩).elim

private theorem rbr_ks_aux [DecidableEq F] {X Y K_vh C : Type} [DecidableEq Y]
    {n t τ d_zk : ℕ} (checkTrees : Bool) (H_vh : K_vh → X → Y) (decode : C → Option F)
    (v0 : Fin n → F) (u0 : X) :
    IOPDeterministicRoundByRoundKnowledgeSoundness
      (voleItHIdeal5MoveIOPWith (t := t) (τ := τ) (d_zk := d_zk) H_vh decode v0 u0)
      voleItHRel voleItHIopExtract
      (voleItHDoomedAux checkTrees H_vh decode) (voleItHGoodStepAux checkTrees H_vh decode) :=
  ⟨fun _ => trivial, fun _ pref _ _ _ _ => by rcases pref with _ | ⟨_, _ | _⟩ <;> assumption,
    fun x oracles chals hdom hacc => by
      obtain ⟨com, h0, _, hrel⟩ :=
        extract_of_doomed_aux checkTrees H_vh decode v0 u0 x oracles chals hdom hacc
      simpa only [voleItHIopExtract, h0] using hrel⟩

/-- On any `voleItHDoomedWith` complete transcript accepted by `voleItHIdeal5MoveIOPWith`, the
round-0 commitment simultaneously has pairwise-equal `uTrees` and satisfies `voleItHRel`. -/
theorem voleItHIdeal5MoveIOPWith_extract_consistent_of_doomed [DecidableEq F]
    {X Y K_vh C : Type} [DecidableEq Y] {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (decode : C → Option F) (v0 : Fin n → F) (u0 : X)
    (x : VoleItHStmt F n t d_zk)
    (oracles : Fin 2 → OracleTable 0 (VoleItHSym F X Y n τ d_zk))
    (chals : Fin 2 → VoleItHChal F K_vh t C)
    (hdom : voleItHDoomedWith H_vh decode x (List.ofFn fun j : Fin 2 => (oracles j, chals j)))
    (hacc : iopVerify (voleItHIdeal5MoveIOPWith (t := t) (τ := τ) (d_zk := d_zk) H_vh decode v0 u0)
      x chals oracles = true) :
    ∃ com, oracles 0 0 = Sum.inl com ∧
      (∀ i j : Fin τ, com.uTrees i = com.uTrees j) ∧ voleItHRel x com.w := by
  obtain ⟨com, h0, hcons, hrel⟩ :=
    extract_of_doomed_aux true H_vh decode v0 u0 x oracles chals
      (voleItHDoomedWith_eq_aux H_vh decode ▸ hdom) hacc
  exact ⟨com, h0, hcons rfl, hrel⟩

/-- Deterministic-extraction RBR knowledge soundness for `voleItHIdeal5MoveIOPWith`. -/
theorem voleItHIdeal5MoveIOPWith_rbr_knowledgeSoundness [DecidableEq F]
    {X Y K_vh C : Type} [DecidableEq Y] {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (decode : C → Option F) (v0 : Fin n → F) (u0 : X) :
    IOPDeterministicRoundByRoundKnowledgeSoundness
      (voleItHIdeal5MoveIOPWith (t := t) (τ := τ) (d_zk := d_zk) H_vh decode v0 u0)
      voleItHRel voleItHIopExtract (voleItHDoomedWith H_vh decode)
        (voleItHGoodStepWith H_vh decode) := by
  rw [voleItHDoomedWith_eq_aux, voleItHGoodStepWith_eq_aux]
  exact rbr_ks_aux true H_vh decode v0 u0

/-- Baseline 5-move ideal-commitment VOLEitH `PublicCoinIOP 2 0` over an embedding `ι : C ↪ F`. -/
@[expose] noncomputable def voleItHIdeal5MoveIOP [DecidableEq F] {X Y K_vh C : Type} [DecidableEq Y]
    {n t τ d_zk : ℕ} (H_vh : K_vh → X → Y) (ι : C ↪ F) (v0 : Fin n → F) (u0 : X) :
    PublicCoinIOP 2 0 (VoleItHStmt F n t d_zk) (Fin n → F)
      (VoleItHSym F X Y n τ d_zk) (VoleItHChal F K_vh t C) :=
  voleItHIdeal5MoveIOPWith H_vh (fun c => some (ι c)) v0 u0

/-- RBR doomed-prefix predicate for `voleItHIdeal5MoveIOP`. -/
@[expose] def voleItHDoomed {X Y K_vh C : Type} {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (ι : C ↪ F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C)) : Prop :=
  voleItHDoomedWith H_vh (fun c => some (ι c)) x pref

/-- RBR non-escaping step predicate for `voleItHIdeal5MoveIOP`. -/
@[expose] def voleItHGoodStep {X Y K_vh C : Type} {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (ι : C ↪ F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk)) (c : VoleItHChal F K_vh t C) : Prop :=
  voleItHGoodStepWith H_vh (fun c => some (ι c)) x pref π c

/-- Perfect completeness of `voleItHIdeal5MoveIOP`. -/
theorem voleItHIdeal5MoveIOP_complete [DecidableEq F] {X Y K_vh C : Type} [DecidableEq Y]
    {n t τ d_zk : ℕ} (H_vh : K_vh → X → Y) (ι : C ↪ F) (v0 : Fin n → F) (u0 : X) :
    IOPCompleteness (voleItHIdeal5MoveIOP (t := t) (τ := τ) (d_zk := d_zk) H_vh ι v0 u0)
      voleItHRel :=
  fun _ _ hw chals => voleItHIdeal5MoveIOPWith_complete H_vh _ v0 u0 hw chals ⟨_, rfl⟩

/-- Deterministic-extraction RBR knowledge soundness for `voleItHIdeal5MoveIOP`. -/
theorem voleItHIdeal5MoveIOP_rbr_knowledgeSoundness [DecidableEq F] {X Y K_vh C : Type}
    [DecidableEq Y] {n t τ d_zk : ℕ} (H_vh : K_vh → X → Y) (ι : C ↪ F)
    (v0 : Fin n → F) (u0 : X) :
    IOPDeterministicRoundByRoundKnowledgeSoundness
      (voleItHIdeal5MoveIOP (t := t) (τ := τ) (d_zk := d_zk) H_vh ι v0 u0)
      voleItHRel voleItHIopExtract (voleItHDoomed H_vh ι) (voleItHGoodStep H_vh ι) :=
  voleItHIdeal5MoveIOPWith_rbr_knowledgeSoundness H_vh _ v0 u0

/-- Partial challenge decoder checking `grindingAccepted pChal` and embedding the `λ - w_grind`
non-grinding bits into `F` via `ι`. -/
@[expose] def grindingDecode (pChal : ChallengeParams) (ι : BitString pChal.nonGrindingBits ↪ F)
    (cΔ : BitString pChal.securityBits) : Option F :=
  if h : grindingAccepted pChal cΔ = true then
    some (ι (grindingAcceptedEquiv pChal ⟨cΔ, h⟩))
  else none

/-- 5-move ideal-commitment VOLEitH `PublicCoinIOP 2 0` with `w_grind`-bit FAEST grinding:
samples a raw `λ`-bit final challenge and rejects unless `grindingAccepted pChal` holds. -/
@[expose] noncomputable def voleItHIdeal5MoveGrindingIOP [DecidableEq F] {X Y K_vh : Type}
    [DecidableEq Y] {n t τ d_zk : ℕ} (pChal : ChallengeParams)
    (H_vh : K_vh → X → Y) (ι : BitString pChal.nonGrindingBits ↪ F)
    (v0 : Fin n → F) (u0 : X) :
    PublicCoinIOP 2 0 (VoleItHStmt F n t d_zk) (Fin n → F)
      (VoleItHSym F X Y n τ d_zk) (VoleItHChal F K_vh t (BitString pChal.securityBits)) :=
  voleItHIdeal5MoveIOPWith H_vh (grindingDecode pChal ι) v0 u0

/-- RBR doomed-prefix predicate for `voleItHIdeal5MoveGrindingIOP`. -/
@[expose] def voleItHGrindingDoomed {X Y K_vh : Type} {n t τ d_zk : ℕ} (pChal : ChallengeParams)
    (H_vh : K_vh → X → Y) (ι : BitString pChal.nonGrindingBits ↪ F)
    (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) ×
      VoleItHChal F K_vh t (BitString pChal.securityBits))) : Prop :=
  voleItHDoomedWith H_vh (grindingDecode pChal ι) x pref

/-- RBR non-escaping step predicate for `voleItHIdeal5MoveGrindingIOP`. -/
@[expose] def voleItHGrindingGoodStep {X Y K_vh : Type} {n t τ d_zk : ℕ}
    (pChal : ChallengeParams) (H_vh : K_vh → X → Y)
    (ι : BitString pChal.nonGrindingBits ↪ F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) ×
      VoleItHChal F K_vh t (BitString pChal.securityBits)))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk))
    (c : VoleItHChal F K_vh t (BitString pChal.securityBits)) : Prop :=
  voleItHGoodStepWith H_vh (grindingDecode pChal ι) x pref π c

/-- Completeness of `voleItHIdeal5MoveGrindingIOP` conditioned on `grindingAccepted` holding on
`(chals 1).delta`. -/
theorem voleItHIdeal5MoveGrindingIOP_complete [DecidableEq F] {X Y K_vh : Type} [DecidableEq Y]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams) (H_vh : K_vh → X → Y)
    (ι : BitString pChal.nonGrindingBits ↪ F) (v0 : Fin n → F) (u0 : X)
    {x : VoleItHStmt F n t d_zk} {w : Fin n → F} (hw : voleItHRel x w)
    (chals : Fin 2 → VoleItHChal F K_vh t (BitString pChal.securityBits))
    (hgrind : grindingAccepted pChal (chals 1).delta = true) :
    iopVerify (voleItHIdeal5MoveGrindingIOP (t := t) (τ := τ) (d_zk := d_zk) pChal H_vh ι v0 u0)
      x chals (iopProverOracles
        (voleItHIdeal5MoveGrindingIOP (t := t) (τ := τ) (d_zk := d_zk) pChal H_vh ι v0 u0)
        x w chals) = true :=
  voleItHIdeal5MoveIOPWith_complete H_vh _ v0 u0 hw chals
    ⟨_, by rw [grindingDecode, dite_eq_left hgrind]⟩

/-- Deterministic-extraction RBR knowledge soundness for `voleItHIdeal5MoveGrindingIOP`. -/
theorem voleItHIdeal5MoveGrindingIOP_rbr_knowledgeSoundness [DecidableEq F] {X Y K_vh : Type}
    [DecidableEq Y] {n t τ d_zk : ℕ} (pChal : ChallengeParams) (H_vh : K_vh → X → Y)
    (ι : BitString pChal.nonGrindingBits ↪ F) (v0 : Fin n → F) (u0 : X) :
    IOPDeterministicRoundByRoundKnowledgeSoundness
      (voleItHIdeal5MoveGrindingIOP (t := t) (τ := τ) (d_zk := d_zk) pChal H_vh ι v0 u0)
      voleItHRel voleItHIopExtract
      (voleItHGrindingDoomed pChal H_vh ι) (voleItHGrindingGoodStep pChal H_vh ι) :=
  voleItHIdeal5MoveIOPWith_rbr_knowledgeSoundness H_vh _ v0 u0

end Algebra

/-! ### 2. Per-Round RBR Escape Bounds and Classical-ROM BCS Knowledge Soundness -/

section Soundness

variable {F : Type} [Field F] [Fintype F]

private theorem rbr_escape_aux_le
    {X Y K_vh C : Type} [Fintype K_vh] [Nonempty K_vh] [Fintype C] [Nonempty C]
    {n t τ d_zk : ℕ} (checkTrees : Bool) {H_vh : K_vh → X → Y} {ε₀ ε_qs : ℝ≥0∞}
    (hU : checkTrees = true → IsUniversalHash (PMF.uniformOfFintype K_vh) H_vh ε₀)
    (hF : (Fintype.card F : ℝ≥0∞)⁻¹ ≤ ε₀) (decode : C → Option F)
    (hqs : ∀ {P : Polynomial F}, P.natDegree ≤ d_zk → P.coeff d_zk ≠ 0 → ∀ a : Fin d_zk → F,
      (PMF.uniformOfFintype C).toOuterMeasure
        {cd | ∃ pt, decode cd = some pt ∧ P.eval pt = qsPolySum d_zk a pt} ≤ ε_qs)
    (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk))
    (hdom : voleItHDoomedAux checkTrees H_vh decode x pref) :
    (PMF.uniformOfFintype (VoleItHChal F K_vh t C)).toOuterMeasure
        {c | ¬ voleItHGoodStepAux checkTrees H_vh decode x pref π c} ≤ max ε₀ ε_qs := by
  match pref with
  | [] =>
    dsimp only [voleItHGoodStepAux, voleItHStep0Aux]
    cases h0 : π 0 with
    | inr _ => simp
    | inl com =>
      by_cases hcons : checkTrees = true → ∀ i j : Fin τ, com.uTrees i = com.uTrees j
      · by_cases hrel : voleItHRel x com.w
        · simp [eq_true hcons, hrel]
        · obtain ⟨i₀, hi₀⟩ := not_forall.mp hrel
          exact (MeasureTheory.measure_mono fun c hc =>
              (by simpa [eq_true hcons] using hc : _ ∧ _ ∧ _).2.2).trans
            ((PMF.toOuterMeasure_uniformOfFintype_fst
              ⟨fun c => (c.chi, c.vhKey, c.delta), fun p => ⟨p.2.1, p.1, p.2.2⟩,
                fun _ => rfl, fun _ => rfl⟩
              (fun χ => ∑ i, χ i * MvPolynomial.eval com.w (x.constraints i) = 0)).trans_le
              ((show _ ≤ (Fintype.card F : ℝ≥0∞)⁻¹ by
                simpa only [one_div] using (toOuterMeasure_uniform_linearComb_eq_zero (F := F)
                  (d := fun i => MvPolynomial.eval com.w (x.constraints i)) hi₀).le).trans
                (hF.trans (le_max_left _ _))))
      · obtain ⟨ht, i₀, j₀, hne⟩ :
            ∃ _ : checkTrees = true, ∃ i₀ j₀, com.uTrees i₀ ≠ com.uTrees j₀ := by
          simpa only [not_forall] using hcons
        exact (MeasureTheory.measure_mono fun c hc =>
            (by simpa using hc :
              (∀ i j, H_vh c.vhKey (com.uTrees i) = H_vh c.vhKey (com.uTrees j)) ∧ _).1
              i₀ j₀).trans
          ((PMF.toOuterMeasure_uniformOfFintype_fst (voleItHChalEquiv F K_vh t C)
            (fun k => H_vh k (com.uTrees i₀) = H_vh k (com.uTrees j₀))).trans_le
            ((hU ht _ _ hne).trans (le_max_left _ _)))
  | [(π₀, c₀)] =>
    dsimp only [voleItHGoodStepAux, voleItHStep1Aux]
    cases h0 : π₀ 0 with
    | inr _ => simp
    | inl com =>
      cases h1 : π 0 with
      | inl _ => simp
      | inr rep =>
        simp only [voleItHDoomedAux, voleItHStep0Aux, h0] at hdom
        rcases hdom with ⟨i₀, j₀, hvhNe⟩ | ⟨hcons, hrel | hnz⟩
        · have : ∃ i, H_vh c₀.vhKey (com.uTrees i) ≠ rep.uTilde :=
            (em _).elim (fun hi => ⟨j₀, fun hj => hvhNe (hi.trans hj.symm)⟩) (⟨i₀, ·⟩)
          simp [this]
        · simp [eq_true hcons, hrel]
        · exact (MeasureTheory.measure_mono fun c hc =>
              (by simpa [eq_true hcons] using hc : _ ∧ _ ∧ _).2.2).trans
            ((PMF.toOuterMeasure_uniformOfFintype_fst
              ⟨fun c => (c.delta, c.vhKey, c.chi), fun p => ⟨p.2.1, p.2.2, p.1⟩,
                fun _ => rfl, fun _ => rfl⟩ _).trans_le
              ((hqs (natDegree_voleItHBatchPoly_le x c₀.chi com.w com.v)
                (by rwa [coeff_voleItHBatchPoly]) rep.qsReply).trans (le_max_right _ _)))
  | _ :: _ :: _ => simp [voleItHGoodStepAux]

/-- Per-round RBR escape bound for `voleItHIdeal5MoveIOPWith` (tracking both `uTrees` consistency
and `voleItHRel`): `max (max ε_vh |F|⁻¹) ε_qs`. -/
theorem voleItHIdeal5MoveIOPWith_rbr_escape_le
    {X Y K_vh C : Type} [Fintype K_vh] [Nonempty K_vh] [Fintype C] [Nonempty C]
    {n t τ d_zk : ℕ} {H_vh : K_vh → X → Y} {ε_vh ε_qs : ℝ≥0∞}
    (hU : IsUniversalHash (PMF.uniformOfFintype K_vh) H_vh ε_vh)
    (decode : C → Option F)
    (hqs : ∀ {P : Polynomial F}, P.natDegree ≤ d_zk → P.coeff d_zk ≠ 0 → ∀ a : Fin d_zk → F,
      (PMF.uniformOfFintype C).toOuterMeasure
        {cd | ∃ pt, decode cd = some pt ∧ P.eval pt = qsPolySum d_zk a pt} ≤ ε_qs)
    (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk))
    (hdom : voleItHDoomedWith H_vh decode x pref) :
    (PMF.uniformOfFintype (VoleItHChal F K_vh t C)).toOuterMeasure
        {c | ¬ voleItHGoodStepWith H_vh decode x pref π c} ≤
      max (max ε_vh (Fintype.card F : ℝ≥0∞)⁻¹) ε_qs :=   voleItHGoodStepWith_eq_aux H_vh decode ▸
    rbr_escape_aux_le true (fun _ _ _ h => (hU _ _ h).trans (le_max_left _ _))
      (le_max_right _ _) decode hqs x pref π (voleItHDoomedWith_eq_aux H_vh decode ▸ hdom)

omit [Fintype F] in
private theorem qs_bound_of_embedding {C : Type} [Fintype C] [Nonempty C] {d_zk : ℕ} (ι : C ↪ F)
    {P : Polynomial F} (hdeg : P.natDegree ≤ d_zk) (hne : P.coeff d_zk ≠ 0) (a : Fin d_zk → F) :
    (PMF.uniformOfFintype C).toOuterMeasure
        {cd | ∃ pt, some (ι cd) = some pt ∧ P.eval pt = qsPolySum d_zk a pt} ≤
      (d_zk : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
  simpa only [Option.some.injEq, exists_eq_left'] using
    toOuterMeasure_qsCheck_le_of_embedding ι hdeg hne a

omit [Fintype F] in
private theorem qs_bound_of_grinding (pChal : ChallengeParams) {d_zk : ℕ}
    (ι : BitString pChal.nonGrindingBits ↪ F)
    {P : Polynomial F} (hdeg : P.natDegree ≤ d_zk) (hne : P.coeff d_zk ≠ 0) (a : Fin d_zk → F) :
    (PMF.uniformOfFintype (BitString pChal.securityBits)).toOuterMeasure
        {cd | ∃ pt, grindingDecode pChal ι cd = some pt ∧ P.eval pt = qsPolySum d_zk a pt} ≤
      (d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ pChal.securityBits) :=
  (congrArg _ <| Set.ext fun cd => by
    by_cases h : grindingAccepted pChal cd = true <;> simp [grindingDecode, h]).trans_le
    (toOuterMeasure_qsCheck_grinding_raw_le pChal ι hdeg hne a)

/-- Per-round RBR escape bound for `voleItHIdeal5MoveIOP` (tracking both `uTrees` consistency and
`voleItHRel`): `max (max ε_vh |F|⁻¹) (d_zk / |C|)`. -/
theorem voleItHIdeal5MoveIOP_rbr_escape_le
    {X Y K_vh C : Type} [Fintype K_vh] [Nonempty K_vh] [Fintype C] [Nonempty C]
    {n t τ d_zk : ℕ} {H_vh : K_vh → X → Y} {ε_vh : ℝ≥0∞}
    (hU : IsUniversalHash (PMF.uniformOfFintype K_vh) H_vh ε_vh)
    (ι : C ↪ F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) × VoleItHChal F K_vh t C))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk)) (hdom : voleItHDoomed H_vh ι x pref) :
    (PMF.uniformOfFintype (VoleItHChal F K_vh t C)).toOuterMeasure
        {c | ¬ voleItHGoodStep H_vh ι x pref π c} ≤
      max (max ε_vh (Fintype.card F : ℝ≥0∞)⁻¹) ((d_zk : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) :=
  voleItHIdeal5MoveIOPWith_rbr_escape_le hU _ (qs_bound_of_embedding ι) x pref π hdom

/-- Per-round RBR escape bound for `voleItHIdeal5MoveGrindingIOP` (tracking both `uTrees`
consistency and `voleItHRel`): `max (max ε_vh |F|⁻¹) (d_zk / 2 ^ λ)`. -/
theorem voleItHIdeal5MoveGrindingIOP_rbr_escape_le
    {X Y K_vh : Type} [Fintype K_vh] [Nonempty K_vh]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams) {H_vh : K_vh → X → Y} {ε_vh : ℝ≥0∞}
    (hU : IsUniversalHash (PMF.uniformOfFintype K_vh) H_vh ε_vh)
    (ι : BitString pChal.nonGrindingBits ↪ F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) ×
      VoleItHChal F K_vh t (BitString pChal.securityBits)))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk))
    (hdom : voleItHGrindingDoomed pChal H_vh ι x pref) :
    (PMF.uniformOfFintype (VoleItHChal F K_vh t (BitString pChal.securityBits))).toOuterMeasure
        {c | ¬ voleItHGrindingGoodStep pChal H_vh ι x pref π c} ≤
      max (max ε_vh (Fintype.card F : ℝ≥0∞)⁻¹)
        ((d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ pChal.securityBits)) :=
  voleItHIdeal5MoveIOPWith_rbr_escape_le hU _ (qs_bound_of_grinding pChal ι) x pref π hdom

/-- Ideal-commitment 5-move grinding RBR escape bound (an intermediate step toward #4987, not full
BAVC-backed FAEST; tracks both `uTrees` consistency and `voleItHRel`): instantiates
`voleItHIdeal5MoveGrindingIOP_rbr_escape_le` with the block-scaled universality bound
`voleHash_isUniversalHash_scaled` under `pHash.Valid` (for the sharper
`2 ^ (-(λ + B)) + 2 ^ (-(λ + 51))` bound, pass `voleHash_isUniversalHash_spec` directly to
`voleItHIdeal5MoveGrindingIOP_rbr_escape_le`). -/
theorem voleItHIdeal5MoveGrinding_faest_rbr_escape_le
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    (pChal : ChallengeParams) {pHash : VoleHashParams} (hpHash : pHash.Valid)
    (hcardB : Fintype.card G_B = 2 ^ pHash.tailBitsB)
    (enc₁ : BitString pHash.lambdaBits ≃+ F₁) (enc₂ : BitString pHash.subFieldBits ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc)
    {n t τ d_zk : ℕ} (ι : BitString pChal.nonGrindingBits ↪ F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0
      (VoleItHSym F (BitString pHash.lHat × (F₁ × G_B)) (F₁ × G_B) n τ d_zk) ×
      VoleItHChal F (VoleHashKey F₁ F₂) t (BitString pChal.securityBits)))
    (π : OracleTable 0
      (VoleItHSym F (BitString pHash.lHat × (F₁ × G_B)) (F₁ × G_B) n τ d_zk))
    (hdom : voleItHGrindingDoomed pChal
      (voleHash (lHat := pHash.lHat) enc₁ enc₂ emb trunc) ι x pref) :
    (PMF.uniformOfFintype
        (VoleItHChal F (VoleHashKey F₁ F₂) t (BitString pChal.securityBits))).toOuterMeasure
        {c | ¬ voleItHGrindingGoodStep pChal
          (voleHash (lHat := pHash.lHat) enc₁ enc₂ emb trunc) ι x pref π c} ≤
      max (max ((ceilDiv pHash.lHat pHash.lambdaBits : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ (pHash.lambdaBits + pHash.tailBitsB))⁻¹) (Fintype.card F : ℝ≥0∞)⁻¹)
        ((d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ pChal.securityBits)) :=
  voleItHIdeal5MoveGrindingIOP_rbr_escape_le pChal
    (voleHash_isUniversalHash_scaled hpHash hcardB enc₁ enc₂ emb hemb trunc hsurj)
    ι x pref π hdom

/-- Witness-only deterministic-extraction RBR knowledge soundness and escape bound for
`voleItHIdeal5MoveGrindingIOP` (an ideal-commitment-model step toward #4987, not full BAVC-backed
FAEST). Because `voleItHRel` restricts only `com.w` and the ideal-commitment model does not couple
`com.uTrees` to `(com.w, com.v)`, this drops `IsUniversalHash` on `H_vh` and achieves the sharper
escape bound `max |F|⁻¹ (d_zk / 2 ^ λ)`. -/
theorem voleItHIdeal5MoveGrinding_exists_witness_rbr [DecidableEq F]
    {X Y K_vh : Type} [DecidableEq Y] [Fintype K_vh] [Nonempty K_vh]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams) (H_vh : K_vh → X → Y)
    (ι : BitString pChal.nonGrindingBits ↪ F) (v0 : Fin n → F) (u0 : X) :
    ∃ (doomed : VoleItHStmt F n t d_zk →
        List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) ×
          VoleItHChal F K_vh t (BitString pChal.securityBits)) → Prop)
      (goodStep : VoleItHStmt F n t d_zk →
        List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) ×
          VoleItHChal F K_vh t (BitString pChal.securityBits)) →
        OracleTable 0 (VoleItHSym F X Y n τ d_zk) →
        VoleItHChal F K_vh t (BitString pChal.securityBits) → Prop),
      IOPDeterministicRoundByRoundKnowledgeSoundness
        (voleItHIdeal5MoveGrindingIOP (t := t) (τ := τ) (d_zk := d_zk) pChal H_vh ι v0 u0)
        voleItHRel voleItHIopExtract doomed goodStep ∧
      ∀ x pref π, doomed x pref →
        (PMF.uniformOfFintype (VoleItHChal F K_vh t (BitString pChal.securityBits))).toOuterMeasure
            {c | ¬ goodStep x pref π c} ≤
          max (Fintype.card F : ℝ≥0∞)⁻¹ ((d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ pChal.securityBits)) :=
  ⟨voleItHDoomedAux false H_vh (grindingDecode pChal ι),
   voleItHGoodStepAux false H_vh (grindingDecode pChal ι),
   rbr_ks_aux false H_vh (grindingDecode pChal ι) v0 u0,
   rbr_escape_aux_le false (by simp) le_rfl _ (qs_bound_of_grinding pChal ι)⟩

/-- Ideal-commitment-model step (not full BAVC-backed VOLEitH or FAEST; #4987): parameterized
5-move classical-ROM BCS knowledge-soundness bound for `voleItHRel`, with verifier Merkle-query
cost `q_V = 2` discharged unconditionally via
`isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count` (depth `d = 0`, `2` IOP queries). Because
`voleItHRel` restricts only `com.w` and the ideal-commitment model does not couple `com.uTrees` to
`(com.w, com.v)`, no `IsUniversalHash` assumption on `H_vh` is needed here (see
`voleItHIdeal5MoveIOPWith_rbr_escape_le` and `voleItHIdeal5MoveIOPWith_extract_consistent_of_doomed`
for the `uTrees`-consistent RBR bound). -/
theorem voleItHIdeal5MoveWith_rom_knowledgeSoundness_bound [DecidableEq F]
    {X Y K_vh C : Type} [DecidableEq Y] [DecidableEq K_vh] [DecidableEq C]
    [Fintype K_vh] [Nonempty K_vh] [Fintype C] [Nonempty C]
    {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (decode : C → Option F) {ε_qs : ℝ≥0∞}
    (hqs : ∀ {P : Polynomial F}, P.natDegree ≤ d_zk → P.coeff d_zk ≠ 0 → ∀ a : Fin d_zk → F,
      (PMF.uniformOfFintype C).toOuterMeasure
        {cd | ∃ pt, decode cd = some pt ∧ P.eval pt = qsPolySum d_zk a pt} ≤ ε_qs)
    (v0 : Fin n → F) (u0 : X) {encSym : VoleItHSym F X Y n τ d_zk → List Bool}
    {decSym : List Bool → VoleItHSym F X Y n τ d_zk} (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : VoleItHSym F X Y n τ d_zk) (σ : ℕ)
    {P : Cslib.OracleComp (BCSROMSpec (VoleItHStmt F n t d_zk) (VoleItHChal F K_vh t C))
      (VoleItHStmt F n t d_zk × BCSProof 2 (VoleItHSym F X Y n τ d_zk))}
    {t_MT t_FS : ℕ} (hMT : Cslib.OracleComp.IsCostBounded bcsMTCost P t_MT)
    (hFS : Cslib.OracleComp.IsCostBounded bcsFSCost P t_FS) :
    let ε_rbr : ℝ≥0∞ := max (Fintype.card F : ℝ≥0∞)⁻¹ ε_qs
    bcsKnowledgeSoundnessGame
        (voleItHIdeal5MoveIOPWith (t := t) (τ := τ) (d_zk := d_zk) H_vh decode v0 u0)
        voleItHRel voleItHIopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) * (ε_rbr + ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / Fintype.card (VoleItHChal F K_vh t C))) +
        ((t_MT + 2 : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + 2) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMKnowledgeSoundness_bound_of_prover_verifier
    (rbr_ks_aux false H_vh decode v0 u0)
    (rbr_escape_aux_le false (by simp) le_rfl decode hqs)
    hdec defaultSym σ hMT hFS fun x prf _ =>
      isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count _ encSym x prf
        (q_iop := 2) (fun _ => le_rfl)

/-- Ideal-commitment-model step (not full BAVC-backed VOLEitH or FAEST; #4987): 5-move
classical-ROM BCS knowledge-soundness bound for `voleItHIdeal5MoveIOP`
(`ε_rbr = max |F|⁻¹ (d_zk / |C|)`, verifier Merkle-query cost `q_V = 2`). -/
theorem voleItHIdeal5Move_rom_knowledgeSoundness_bound [DecidableEq F]
    {X Y K_vh C : Type} [DecidableEq Y] [DecidableEq K_vh] [DecidableEq C]
    [Fintype K_vh] [Nonempty K_vh] [Fintype C] [Nonempty C]
    {n t τ d_zk : ℕ}
    (H_vh : K_vh → X → Y) (ι : C ↪ F)
    (v0 : Fin n → F) (u0 : X) {encSym : VoleItHSym F X Y n τ d_zk → List Bool}
    {decSym : List Bool → VoleItHSym F X Y n τ d_zk} (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : VoleItHSym F X Y n τ d_zk) (σ : ℕ)
    {P : Cslib.OracleComp (BCSROMSpec (VoleItHStmt F n t d_zk) (VoleItHChal F K_vh t C))
      (VoleItHStmt F n t d_zk × BCSProof 2 (VoleItHSym F X Y n τ d_zk))}
    {t_MT t_FS : ℕ} (hMT : Cslib.OracleComp.IsCostBounded bcsMTCost P t_MT)
    (hFS : Cslib.OracleComp.IsCostBounded bcsFSCost P t_FS) :
    let ε_rbr : ℝ≥0∞ := max (Fintype.card F : ℝ≥0∞)⁻¹ ((d_zk : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞))
    bcsKnowledgeSoundnessGame
        (voleItHIdeal5MoveIOP (t := t) (τ := τ) (d_zk := d_zk) H_vh ι v0 u0)
        voleItHRel voleItHIopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) * (ε_rbr + ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / Fintype.card (VoleItHChal F K_vh t C))) +
        ((t_MT + 2 : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + 2) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  voleItHIdeal5MoveWith_rom_knowledgeSoundness_bound H_vh _ (qs_bound_of_embedding ι) v0 u0
    hdec defaultSym σ hMT hFS

/-- Ideal-commitment-model step (not full BAVC-backed VOLEitH or FAEST; #4987): grinding-aware
5-move classical-ROM BCS knowledge-soundness bound for `voleItHIdeal5MoveGrindingIOP`
(`ε_rbr = max |F|⁻¹ (d_zk / 2 ^ λ)`, verifier Merkle-query cost `q_V = 2`). -/
theorem voleItHIdeal5MoveGrinding_rom_knowledgeSoundness_bound [DecidableEq F]
    {X Y K_vh : Type} [DecidableEq Y] [DecidableEq K_vh] [Fintype K_vh] [Nonempty K_vh]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams)
    (H_vh : K_vh → X → Y) (ι : BitString pChal.nonGrindingBits ↪ F)
    (v0 : Fin n → F) (u0 : X) {encSym : VoleItHSym F X Y n τ d_zk → List Bool}
    {decSym : List Bool → VoleItHSym F X Y n τ d_zk} (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : VoleItHSym F X Y n τ d_zk) (σ : ℕ)
    {P : Cslib.OracleComp
      (BCSROMSpec (VoleItHStmt F n t d_zk) (VoleItHChal F K_vh t (BitString pChal.securityBits)))
      (VoleItHStmt F n t d_zk × BCSProof 2 (VoleItHSym F X Y n τ d_zk))}
    {t_MT t_FS : ℕ} (hMT : Cslib.OracleComp.IsCostBounded bcsMTCost P t_MT)
    (hFS : Cslib.OracleComp.IsCostBounded bcsFSCost P t_FS) :
    let ε_rbr : ℝ≥0∞ :=
      max (Fintype.card F : ℝ≥0∞)⁻¹ ((d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ pChal.securityBits))
    bcsKnowledgeSoundnessGame
        (voleItHIdeal5MoveGrindingIOP (t := t) (τ := τ) (d_zk := d_zk) pChal H_vh ι v0 u0)
        voleItHRel voleItHIopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) * (ε_rbr + ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / Fintype.card (VoleItHChal F K_vh t (BitString pChal.securityBits)))) +
        ((t_MT + 2 : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + 2) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  voleItHIdeal5MoveWith_rom_knowledgeSoundness_bound H_vh _ (qs_bound_of_grinding pChal ι) v0 u0
    hdec defaultSym σ hMT hFS

end Soundness

/-! ### 3. Concrete Non-Vacuity Witnesses over `BinaryField 4` -/

section NonVacuity

private abbrev BF4 : Type := BinaryField 4

private theorem bf4_card : Fintype.card BF4 = 16 := by
  simp [BinaryField.card]

private noncomputable def bf4Bits : BF4 ≃+ BitString 4 :=
  BinaryField.equivBits (by decide)

private noncomputable def bf4EncSym : VoleItHSym BF4 Unit Unit 1 1 1 → List Bool
  | Sum.inl c => false :: (List.ofFn (bf4Bits (c.w 0)) ++ List.ofFn (bf4Bits (c.v 0)))
  | Sum.inr r => true :: List.ofFn (bf4Bits (r.qsReply 0))

private noncomputable def bf4DecSym : List Bool → VoleItHSym BF4 Unit Unit 1 1 1
  | false :: bs =>
    Sum.inl ⟨fun _ => bf4Bits.symm (BitString.ofList 4 bs),
      fun _ => bf4Bits.symm (BitString.ofList 4 (bs.drop 4)), fun _ => ()⟩
  | true :: bs => Sum.inr ⟨(), fun _ => bf4Bits.symm (BitString.ofList 4 bs)⟩
  | [] => Sum.inr ⟨(), 0⟩

private theorem bf4DecSym_leftInv : Function.LeftInverse bf4DecSym bf4EncSym := by
  rintro (⟨cw, cv, cu⟩ | ⟨⟨⟩, rq⟩) <;>
    simp only [bf4EncSym, bf4DecSym, BitString.ofList_ofFn_append,
      List.drop_left' List.length_ofFn, BitString.ofList_ofFn, AddEquiv.symm_apply_apply] <;>
    simp [funext_iff, Fin.forall_fin_one]

private noncomputable def bf4Stmt : VoleItHStmt BF4 1 1 1 :=
  ⟨fun _ => MvPolynomial.X 0, fun _ => by simp only [MvPolynomial.totalDegree_X, le_refl]⟩

private noncomputable def bf4FakeCom : VoleItHCommit BF4 Unit 1 1 := ⟨fun _ => 1, 0, fun _ => ()⟩
private noncomputable def bf4FakeRep : VoleItHReply BF4 Unit 1 := ⟨(), 0⟩
private def bf4R0 : List Bool := List.replicate 16 false
private def bf4R1 : List Bool := List.replicate 16 true
private noncomputable def bf4Enc0 : List Bool := bf4EncSym (Sum.inl bf4FakeCom)
private noncomputable def bf4Enc1 : List Bool := bf4EncSym (Sum.inr bf4FakeRep)
private noncomputable def bf4Tr2 : List (List Bool × List Bool) :=
  [(bf4Enc1, bf4R1), (bf4Enc0, bf4R0)]

private noncomputable def bf4FakePrf : BCSProof 2 (VoleItHSym BF4 Unit Unit 1 1 1) :=
  { roots := ![bf4R0, bf4R1]
    openings := [⟨Sum.inl bf4FakeCom, []⟩, ⟨Sum.inr bf4FakeRep, []⟩] }

private noncomputable def bf4IOP :
    PublicCoinIOP 2 0 (VoleItHStmt BF4 1 1 1) (Fin 1 → BF4)
      (VoleItHSym BF4 Unit Unit 1 1 1) (VoleItHChal BF4 Unit 1 BF4) :=
  voleItHIdeal5MoveIOP (F := BF4) (t := 1) (τ := 1) (d_zk := 1)
    (fun _ _ => ()) (Function.Embedding.refl BF4) 0 ()

private theorem bf4Enc_ne : bf4Enc1 ≠ bf4Enc0 := by
  simp [bf4Enc0, bf4Enc1, bf4EncSym]

private noncomputable def bf4FakeProver :
    OracleComp (BCSROMSpec (VoleItHStmt BF4 1 1 1) (VoleItHChal BF4 Unit 1 BF4))
      (VoleItHStmt BF4 1 1 1 × BCSProof 2 (VoleItHSym BF4 Unit Unit 1 1 1)) := do
  let r0 ← OracleComp.query (Sum.inl bf4Enc0)
  let r1 ← OracleComp.query (Sum.inl bf4Enc1)
  return (bf4Stmt,
    { roots := ![r0, r1]
      openings := [⟨Sum.inl bf4FakeCom, []⟩, ⟨Sum.inr bf4FakeRep, []⟩] })

private theorem bf4FakeProver_mem_support :
    ((bf4Stmt, bf4FakePrf), (bf4Tr2, ([] : List (BCSFSQuery (VoleItHStmt BF4 1 1 1)
      (VoleItHChal BF4 Unit 1 BF4) × VoleItHChal BF4 Unit 1 BF4)))) ∈
      ((OracleComp.interpret (bcsMemoize 16) bf4FakeProver).run ([], [])).support := by
  simp only [bf4FakeProver, interp_norm, pmf_norm, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  refine ⟨(bf4R0, [(bf4Enc0, bf4R0)], []), ?_, (bf4R1, bf4Tr2, []), ?_, rfl⟩ <;>
    rw [StateT.run, RandomOracle.mem_support_memoizeSum_inl]
  · exact ⟨_, (RandomOracle.mem_support_memoize_iff ..).mpr
      (Or.inr ⟨rfl, BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩), rfl⟩
  · exact ⟨_, (RandomOracle.mem_support_memoize_iff ..).mpr
      (Or.inr ⟨by simp [List.lookup, beq_eq_false_iff_ne.mpr bf4Enc_ne],
        BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩), rfl⟩

private theorem bf4FakeChals_mem_support (c0 : VoleItHChal BF4 Unit 1 BF4) :
    ((![c0, c0] : Fin 2 → VoleItHChal BF4 Unit 1 BF4),
        [((bf4Stmt, [bf4R0, bf4R1], [c0]), c0), ((bf4Stmt, [bf4R0], []), c0)]) ∈
      ((OracleComp.interpret (Cslib.memoize (fun _ => PMF.uniformOfFintype _))
        (bcsChallengesProg bf4Stmt bf4FakePrf.roots)).run []).support := by
  simp only [bcsChallengesProg_succ, bcsChallengesProg_zero, interp_norm, pmf_norm,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, List.ofFn_succ, List.ofFn_zero,
    bf4FakePrf, Fin.init, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨(c0, [((bf4Stmt, [bf4R0], []), c0)]), ?_, (c0, _), ?_,
    Prod.ext (funext fun j => by fin_cases j <;> rfl) rfl⟩ <;>
    simp only [StateT.run, Fin.snoc_zero, RandomOracle.mem_support_memoize_iff] <;>
    exact Or.inr ⟨by simp, PMF.mem_support_uniformOfFintype c0, trivial⟩

private theorem merkleVerifyProg_zero_mem_support (e r : List Bool)
    (hlk : bf4Tr2.lookup e = some r) :
    (true, bf4Tr2) ∈
      ((OracleComp.interpret (Cslib.memoize (fun _ => BitString.uniformList 16))
        (merkleVerifyProg 0 r 0 e [])).run bf4Tr2).support := by
  simp only [merkleVerifyProg, List.length_nil, Nat.pow_zero, Nat.zero_lt_one, and_self,
    ↓reduceIte, show merkleRootOfPathProg e 0 [] = OracleComp.query e by
      simp [merkleRootOfPathProg, merkleInputsProg], List.all_nil, interp_norm, pmf_norm,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨(r, bf4Tr2), (RandomOracle.mem_support_memoize_iff ..).mpr (Or.inl ⟨hlk, rfl⟩), by simp⟩

private theorem bf4FakeVerify_mem_support :
    let c0 : VoleItHChal BF4 Unit 1 BF4 := ⟨(), 0, 0⟩
    (true, (bf4Tr2, [((bf4Stmt, [bf4R0, bf4R1], [c0]), c0), ((bf4Stmt, [bf4R0], []), c0)])) ∈
      ((OracleComp.interpret (bcsMemoize 16)
        (bcsVerifyROM bf4IOP bf4EncSym bf4Stmt bf4FakePrf)).run (bf4Tr2, [])).support := by
  intro c0
  simp only [bcsVerifyROM, interp_norm, RandomOracle.run_interpret_memoizeSum_liftRight,
    RandomOracle.run_interpret_memoizeSum_liftLeft, pmf_norm, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff]
  refine ⟨(![c0, c0], _), bf4FakeChals_mem_support c0, (true, bf4Tr2), ?_, rfl⟩
  simp only [bcsVerifyOpeningsProg, bf4IOP, voleItHIdeal5MoveIOP, voleItHIdeal5MoveIOPWith,
    bf4FakePrf, List.length_cons, List.length_nil, ↓reduceIte, List.zip_cons_cons,
    List.zip_nil_left, List.mapM_cons, List.mapM_nil, interp_norm, pmf_norm,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨(true, bf4Tr2), merkleVerifyProg_zero_mem_support bf4Enc0 bf4R0
      (by simp [bf4Tr2, List.lookup, beq_eq_false_iff_ne.mpr bf4Enc_ne.symm]),
    (true, bf4Tr2), merkleVerifyProg_zero_mem_support bf4Enc1 bf4R1 (by simp [bf4Tr2]),
    by simp [c0, qsPolySum, bf4FakeRep, voleItHBatchPoly]⟩

-- Strict non-vacuity (`0 < LHS ≤ RHS < 1`) for `voleItHIdeal5Move_rom_knowledgeSoundness_bound`
-- over `BinaryField 4` (`|F| = 16`, `σ = 16`, `t_MT = 2`, `t_FS = 0`, discharged `q_V = 2`).
private example :
    let ε_rbr : ℝ≥0∞ :=
      max (Fintype.card BF4 : ℝ≥0∞)⁻¹ ((1 : ℝ≥0∞) / (Fintype.card BF4 : ℝ≥0∞))
    let lhs := bcsKnowledgeSoundnessGame bf4IOP voleItHRel voleItHIopExtract bf4EncSym
      bf4DecSym (Sum.inl bf4FakeCom) bf4FakeProver 16 true
    let rhs := ((0 + 2 : ℕ) : ℝ≥0∞) * (ε_rbr + ((0 + 2 : ℕ) : ℝ≥0∞) *
        ((1 : ℝ≥0∞) / Fintype.card (VoleItHChal BF4 Unit 1 BF4))) +
      ((2 + 2 : ℕ) : ℝ≥0∞) * (((3 * (2 + 2) + 2 * (0 + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ 16))
    0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  have hMT : OracleComp.IsCostBounded bcsMTCost bf4FakeProver 2 :=
    (OracleComp.IsCostBounded.query (cost := bcsMTCost) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := bcsMTCost) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hFS : OracleComp.IsCostBounded bcsFSCost bf4FakeProver 0 :=
    (OracleComp.IsCostBounded.query (cost := bcsFSCost) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := bcsFSCost) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hle := voleItHIdeal5Move_rom_knowledgeSoundness_bound (F := BF4) (fun _ _ => ())
    (Function.Embedding.refl BF4) 0 () bf4DecSym_leftInv (Sum.inl bf4FakeCom) 16 hMT hFS
  simp only [Nat.cast_one] at hle
  refine ⟨?_, hle, ?_⟩
  · have hfind : findQueryInTrace bf4Tr2 bf4R0 = some bf4Enc0 := by
      simp [findQueryInTrace, bf4Tr2, beq_eq_false_iff_ne.mpr (by decide : bf4R1 ≠ bf4R0)]
    have hex : bcsExtractWitness voleItHIopExtract bf4DecSym (Sum.inl bf4FakeCom)
        bf4Tr2 bf4Stmt bf4FakePrf.roots = bf4FakeCom.w := by
      simp only [bcsExtractWitness, voleItHIopExtract, bcsExtractOracles, bcsExtractTable,
        extractLeafFromTrace, extractNodeFromTrace_zero, Option.bind_some, bf4FakePrf,
        Matrix.cons_val_zero, hfind, bf4Enc0, bf4DecSym_leftInv (Sum.inl bf4FakeCom)]
    have hnot : ¬ voleItHRel bf4Stmt bf4FakeCom.w := fun h =>
      one_ne_zero (α := BF4) (by simpa [bf4Stmt, bf4FakeCom] using h 0)
    refine pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp ?_)
    dsimp only [bcsKnowledgeSoundnessGame, StateT.run']
    refine (PMF.mem_support_map_iff Prod.fst (StateT.run _ ([], [])) true).mpr ?_
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pmf_norm,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨(true, (bf4Tr2, _)), ⟨((bf4Stmt, bf4FakePrf), (bf4Tr2, [])), bf4FakeProver_mem_support,
      (true, (bf4Tr2, _)), bf4FakeVerify_mem_support, Prod.ext (by simp [hex, hnot]) rfl⟩, rfl⟩
  · have hchal : Fintype.card (VoleItHChal BF4 Unit 1 BF4) = 256 := by
      rw [Fintype.card_congr (voleItHChalEquiv BF4 Unit 1 BF4)]
      simp [bf4_card]
    have hnn : (2 : NNReal) * (16⁻¹ + 2 * 256⁻¹) + 4 * (16 * (2 ^ 16)⁻¹) < 1 := by
      norm_num
    simp only [bf4_card, hchal, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat,
      one_div, max_self]
    simpa only [ENNReal.coe_add, ENNReal.coe_mul,
      ENNReal.coe_inv (by norm_num : (16 : NNReal) ≠ 0),
      ENNReal.coe_inv (by norm_num : (256 : NNReal) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : NNReal) ^ 16 ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_one, ENNReal.coe_pow] using
      ENNReal.coe_lt_coe.mpr hnn

-- Tightness of the `ε_vh` branch of `voleItHIdeal5MoveIOP_rbr_escape_le`: at `τ = 2` with valid
-- witness `w = 0` and inconsistent `uTrees = ![false, true]`, `H_vh k x = k && x` gives
-- `LHS = 1 / 2 = ε_vh > 1 / 16 = |BF4|⁻¹`, confirming `IsUniversalHash` is genuinely used.
private example :
    let H : Bool → Bool → Bool := fun k x => k && x
    let π : OracleTable 0 (VoleItHSym BF4 Bool Bool 1 2 1) :=
      fun _ => Sum.inl ⟨0, 0, ![false, true]⟩
    let lhs := (PMF.uniformOfFintype (VoleItHChal BF4 Bool 1 BF4)).toOuterMeasure
      {c | ¬ voleItHGoodStep H (Function.Embedding.refl BF4) bf4Stmt [] π c}
    lhs = (1 / 2 : ℝ≥0∞) ∧
      lhs ≤ max (max (1 / 2 : ℝ≥0∞) (Fintype.card BF4 : ℝ≥0∞)⁻¹)
        ((1 : ℝ≥0∞) / (Fintype.card BF4 : ℝ≥0∞)) := by
  intro H π lhs
  have hfalse_prob : (PMF.uniformOfFintype Bool).toOuterMeasure {false} = 1 / 2 := by
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, one_div]
  have hU : IsUniversalHash (PMF.uniformOfFintype Bool) H (1 / 2) := by
    intro x y hne
    have hs : {k : Bool | H k x = H k y} = {false} := by
      cases x <;> cases y
      · exact (hne rfl).elim
      · ext k; cases k <;> decide
      · ext k; cases k <;> decide
      · exact (hne rfl).elim
    exact (hs ▸ hfalse_prob).le
  refine ⟨?_, by
    simpa only [Nat.cast_one] using voleItHIdeal5MoveIOP_rbr_escape_le (F := BF4) hU
      (Function.Embedding.refl BF4) bf4Stmt [] π (voleItHDoomedWith_nil _ _ _)⟩
  have hset : {c : VoleItHChal BF4 Bool 1 BF4 |
        ¬ voleItHGoodStep H (Function.Embedding.refl BF4) bf4Stmt [] π c} =
      {c | c.vhKey = false} := by
    ext ⟨k, χ, cd⟩
    cases k
    · simp [voleItHGoodStep, voleItHGoodStepWith, voleItHDoomedWith, π, H]
    · simp only [Set.mem_ofPred_eq, voleItHGoodStep, voleItHGoodStepWith, voleItHDoomedWith,
        π, H, Bool.true_and, Bool.true_eq_false, iff_false, not_not]
      exact Or.inl ⟨0, 1, by decide⟩
  dsimp only [lhs]
  rw [hset]
  exact (PMF.toOuterMeasure_uniformOfFintype_fst
    (voleItHChalEquiv BF4 Bool 1 BF4) (fun k => k = false)).trans hfalse_prob

-- Non-vacuity witness for the `w_grind > 0` grinding branch (`λ = 6`, `w_grind = 2`,
-- `nonGrindingBits = 4` over `BinaryField 4`): checks rejection of an un-grinded challenge,
-- completeness on an accepted challenge, strict `0 < LHS ≤ RHS < 1` for round-1
-- `voleItHIdeal5MoveGrindingIOP_rbr_escape_le`, and `LHS ≤ RHS < 1` for
-- `voleItHIdeal5MoveGrinding_rom_knowledgeSoundness_bound`.
private example :
    let pChal : ChallengeParams := ⟨6, 1, 2, by decide, by decide, by decide⟩
    let ι : BitString pChal.nonGrindingBits ↪ BF4 := bf4Bits.symm.toEquiv.toEmbedding
    let H : Unit → Unit → Unit := fun _ _ => ()
    let π₀ : OracleTable 0 (VoleItHSym BF4 Unit Unit 1 1 1) := fun _ => Sum.inl bf4FakeCom
    let π₁ : OracleTable 0 (VoleItHSym BF4 Unit Unit 1 1 1) := fun _ => Sum.inr bf4FakeRep
    let c₀ : VoleItHChal BF4 Unit 1 (BitString pChal.securityBits) := ⟨(), fun _ => 1, 0⟩
    let c₁ : VoleItHChal BF4 Unit 1 (BitString pChal.securityBits) := ⟨(), 0, 0⟩
    let lhs := (PMF.uniformOfFintype
        (VoleItHChal BF4 Unit 1 (BitString pChal.securityBits))).toOuterMeasure
      {c | ¬ voleItHGrindingGoodStep pChal H ι bf4Stmt [(π₀, c₀)] π₁ c}
    let rhs : ℝ≥0∞ := max (max 0 (Fintype.card BF4 : ℝ≥0∞)⁻¹)
      ((1 : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ pChal.securityBits))
    let iop := voleItHIdeal5MoveGrindingIOP (F := BF4) (t := 1) (τ := 1) (d_zk := 1) pChal H ι 0 ()
    let P : OracleComp (BCSROMSpec (VoleItHStmt BF4 1 1 1)
        (VoleItHChal BF4 Unit 1 (BitString pChal.securityBits)))
        (VoleItHStmt BF4 1 1 1 × BCSProof 2 (VoleItHSym BF4 Unit Unit 1 1 1)) :=
      pure (bf4Stmt, bf4FakePrf)
    let ε_rom : ℝ≥0∞ := max (Fintype.card BF4 : ℝ≥0∞)⁻¹
      ((1 : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ pChal.securityBits))
    let rhs_rom : ℝ≥0∞ := ((0 + 2 : ℕ) : ℝ≥0∞) * (ε_rom + ((0 + 2 : ℕ) : ℝ≥0∞) *
        ((1 : ℝ≥0∞) / Fintype.card (VoleItHChal BF4 Unit 1 (BitString pChal.securityBits)))) +
      ((0 + 2 : ℕ) : ℝ≥0∞) * (((3 * (0 + 2) + 2 * (0 + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ 16))
    0 < pChal.grindingBits ∧
      grindingDecode pChal ι (fun _ => true) = none ∧
      iopVerify iop bf4Stmt ![c₀, c₁] (iopProverOracles iop bf4Stmt 0 ![c₀, c₁]) = true ∧
      0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 ∧
      bcsKnowledgeSoundnessGame iop voleItHRel voleItHIopExtract bf4EncSym bf4DecSym
        (Sum.inl bf4FakeCom) P 16 true ≤ rhs_rom ∧ rhs_rom < 1 := by
  intro pChal ι H π₀ π₁ c₀ c₁ lhs rhs iop P ε_rom rhs_rom
  have hacc0 : grindingAccepted pChal 0 = true := by decide
  have hdec0 : grindingDecode pChal ι 0 = some 0 := by
    rw [grindingDecode, dite_eq_left hacc0]
    exact congrArg some (show bf4Bits.symm 0 = 0 from map_zero _)
  have hU : IsUniversalHash (PMF.uniformOfFintype Unit) H 0 := fun x y hne =>
    (hne (Subsingleton.elim x y)).elim
  have hdom : voleItHGrindingDoomed pChal H ι bf4Stmt [(π₀, c₀)] := by
    simp only [voleItHGrindingDoomed, voleItHDoomedWith, π₀, c₀, bf4Stmt, bf4FakeCom,
      Fin.sum_univ_one, one_mul, MvPolynomial.eval_X]
    exact Or.inr ⟨fun _ _ => trivial, Or.inr one_ne_zero⟩
  have hc1_esc : ¬ voleItHGrindingGoodStep pChal H ι bf4Stmt [(π₀, c₀)] π₁ c₁ := by
    simp only [voleItHGrindingGoodStep, voleItHGoodStepWith, voleItHDoomedWith, π₀, π₁, H,
      ne_eq, not_true_eq_false, exists_const, false_or, implies_true, true_and, not_or, not_not]
    refine ⟨fun h => one_ne_zero (α := BF4) (by simpa [bf4Stmt, bf4FakeCom] using h 0),
      0, hdec0, ?_⟩
    simp [voleItHBatchPoly, c₀, bf4Stmt, bf4FakeCom, bf4FakeRep, qsPolySum,
      eval_qsHomogPoly, qsHomogVerifierValue, MvPolynomial.support_X]
  have hlhs_pos : 0 < lhs := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hc1_esc))
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hε_eq : ε_rom = (16 : ℝ≥0∞)⁻¹ := by
    dsimp only [ε_rom, pChal]
    rw [bf4_card, Nat.cast_ofNat, one_div, max_eq_left]
    exact ENNReal.inv_le_inv.mpr (by norm_num)
  refine ⟨by decide, by rw [grindingDecode, dite_eq_right (by decide)],
    voleItHIdeal5MoveGrindingIOP_complete pChal H ι 0 ()
      (fun _ => by simp [bf4Stmt]) ![c₀, c₁] hacc0,
    hlhs_pos, by
      simpa only [Nat.cast_one] using
        voleItHIdeal5MoveGrindingIOP_rbr_escape_le (F := BF4) pChal hU ι bf4Stmt [(π₀, c₀)] π₁ hdom,
    by
      dsimp only [rhs]; rw [max_eq_right zero_le]
      exact show ε_rom < 1 by rw [hε_eq]; exact ENNReal.inv_lt_one.mpr (by norm_num),
    by
      simpa only [Nat.cast_one] using
        voleItHIdeal5MoveGrinding_rom_knowledgeSoundness_bound (F := BF4) pChal H ι 0 ()
          bf4DecSym_leftInv (Sum.inl bf4FakeCom) 16
          (OracleComp.IsCostBounded.pure _ 0) (OracleComp.IsCostBounded.pure _ 0), ?_⟩
  have hchal : Fintype.card (VoleItHChal BF4 Unit 1 (BitString pChal.securityBits)) = 1024 := by
    rw [Fintype.card_congr (voleItHChalEquiv BF4 Unit 1 (BitString pChal.securityBits))]
    simp [bf4_card, pChal, BitString]
  have hnn : (2 : NNReal) * (16⁻¹ + 2 * 1024⁻¹) + 2 * (10 * (2 ^ 16)⁻¹) < 1 := by norm_num
  dsimp only [rhs_rom]
  rw [hε_eq, hchal]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat, one_div]
  simpa only [ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_inv (by norm_num : (16 : NNReal) ≠ 0),
    ENNReal.coe_inv (by norm_num : (1024 : NNReal) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : NNReal) ^ 16 ≠ 0),
    ENNReal.coe_ofNat, ENNReal.coe_one, ENNReal.coe_pow] using ENNReal.coe_lt_coe.mpr hnn

end NonVacuity

end Cslib.Crypto.FAEST
