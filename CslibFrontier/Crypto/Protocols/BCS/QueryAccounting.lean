/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.Basic
public import CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds
import CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal
import Mathlib.Tactic.NormNum

/-!
# Per-Round and Total Query Accounting for Canonical `BCS.PublicCoinIOP`

Extends `Cslib.Crypto.Protocols.BCS.PublicCoinIOP` directly with per-round oracle query lists
(`roundQueries`), per-round query counts (`roundQueryCount`), total verifier query complexity
(`queryComplexity`), uniform round and total query bounds (`HasRoundQueryBound`, `HasQueryBound`),
and direct bridges to the Merkle hash query budget of `bcsVerifyROM`
([BenSassonChiesaSpooner2016], locator not verified; [ChiesaYogev2024], Version 1.2 (2026-03-25),
Chapter 25, Construction 25.1.1, printed pp. 274–275 / PDF pp. 290–291).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.PublicCoinIOP.roundQueries`,
  `Cslib.Crypto.Protocols.BCS.PublicCoinIOP.roundQueryCount`,
  `Cslib.Crypto.Protocols.BCS.PublicCoinIOP.queryComplexity`: per-round query lists, per-round
  query counts, and total query complexity of a `PublicCoinIOP`.
* `Cslib.Crypto.Protocols.BCS.PublicCoinIOP.HasRoundQueryBound`,
  `Cslib.Crypto.Protocols.BCS.PublicCoinIOP.HasQueryBound`: uniform per-round and total query
  bounds across all statements and challenge vectors.

## Main results

* `Cslib.Crypto.Protocols.BCS.PublicCoinIOP.sum_roundQueryCount_eq_queryComplexity`: per-round
  query counts partition total query complexity across all `r` rounds.
* `Cslib.Crypto.Protocols.BCS.PublicCoinIOP.HasRoundQueryBound.hasQueryBound`,
  `Cslib.Crypto.Protocols.BCS.PublicCoinIOP.HasQueryBound.hasRoundQueryBound`: conversions between
  per-round and total query bounds.
* `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsMTCost_bcsVerifyROM_of_hasQueryBound`,
  `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsMTCost_bcsVerifyROM_of_hasRoundQueryBound`: direct
  Merkle hash query-cost bounds for `bcsVerifyROM` from `HasQueryBound` and `HasRoundQueryBound`.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 23 (Definitions 23.2.1–23.2.2, printed pp. 261–262 / PDF
  pp. 277–278), Chapter 25 (Construction 25.1.1, Remark 25.1.3, and Theorem 25.2.1, printed
  pp. 274–278 / PDF pp. 290–294), and Chapter 31 (Theorem 31.2.1, printed p. 388 / PDF p. 404).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal NNReal

namespace PublicCoinIOP

variable {r d : ℕ} {Stmt Wit Sym Chal : Type} (iop : PublicCoinIOP r d Stmt Wit Sym Chal)

/-! ### Per-round and total oracle query accounting -/

/-- Verifier oracle queries directed specifically to round `j : Fin r` on `(x, chals)`. -/
def roundQueries (x : Stmt) (chals : Fin r → Chal) (j : Fin r) :
    List (Fin r × Fin (2 ^ d)) :=
  (iop.queries x chals).filter fun q => q.1 == j

/-- Number of verifier oracle queries directed to round `j : Fin r` on `(x, chals)`. -/
def roundQueryCount (x : Stmt) (chals : Fin r → Chal) (j : Fin r) : ℕ :=
  (iop.roundQueries x chals j).length

/-- Total number of verifier oracle queries issued on `(x, chals)`. -/
def queryComplexity (x : Stmt) (chals : Fin r → Chal) : ℕ :=
  (iop.queries x chals).length

/-- Defining equation for `PublicCoinIOP.roundQueryCount`. -/
@[scoped grind =]
theorem roundQueryCount_eq (x : Stmt) (chals : Fin r → Chal) (j : Fin r) :
    iop.roundQueryCount x chals j =
      ((iop.queries x chals).filter fun q => q.1 == j).length := rfl

/-- Defining equation for `PublicCoinIOP.queryComplexity`. -/
@[scoped grind =]
theorem queryComplexity_eq (x : Stmt) (chals : Fin r → Chal) :
    iop.queryComplexity x chals = (iop.queries x chals).length := rfl

/-- Per-round query count never exceeds total query complexity. -/
theorem roundQueryCount_le_queryComplexity (x : Stmt) (chals : Fin r → Chal) (j : Fin r) :
    iop.roundQueryCount x chals j ≤ iop.queryComplexity x chals :=
  List.length_filter_le _ _

scoped grind_pattern roundQueryCount_le_queryComplexity => iop.roundQueryCount x chals j

/-- Summing per-round query counts across all `r` rounds equals the exact total query complexity. -/
theorem sum_roundQueryCount_eq_queryComplexity (x : Stmt) (chals : Fin r → Chal) :
    ∑ j : Fin r, iop.roundQueryCount x chals j = iop.queryComplexity x chals := by
  simp only [roundQueryCount_eq, queryComplexity_eq]
  induction iop.queries x chals with
  | nil => simp only [List.filter_nil, List.length_nil, Finset.sum_const_zero]
  | cons q qs ih =>
    simp only [List.filter_cons, List.length_cons]
    have hsplit : ∀ j : Fin r,
        (if (q.1 == j) = true then q :: qs.filter (fun q' => q'.1 == j)
          else qs.filter (fun q' => q'.1 == j)).length =
        (if q.1 = j then 1 else 0) + (qs.filter (fun q' => q'.1 == j)).length := by
      intro j
      by_cases h : q.1 = j
      · simp only [h, beq_self_eq_true, ↓reduceIte, List.length_cons, Nat.add_comm]
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, h, Nat.zero_add]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Nat.add_comm]

/-- Uniform per-round verifier query bound `q : Fin r → ℕ` across all statements and challenges. -/
def HasRoundQueryBound (q : Fin r → ℕ) : Prop :=
  ∀ x chals j, iop.roundQueryCount x chals j ≤ q j

/-- Uniform total verifier query bound `Q : ℕ` across all statements and challenges. -/
def HasQueryBound (Q : ℕ) : Prop :=
  ∀ x chals, iop.queryComplexity x chals ≤ Q

/-- A per-round query bound `q` implies a total query bound `∑ j, q j`. -/
theorem HasRoundQueryBound.hasQueryBound {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {q : Fin r → ℕ} (hq : iop.HasRoundQueryBound q) :
    iop.HasQueryBound (∑ j : Fin r, q j) := by
  intro x chals
  rw [← iop.sum_roundQueryCount_eq_queryComplexity x chals]
  exact Finset.sum_le_sum fun j _ => hq x chals j

/-- A total query bound `Q` implies the uniform per-round query bound `fun _ => Q`. -/
theorem HasQueryBound.hasRoundQueryBound {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {Q : ℕ} (hQ : iop.HasQueryBound Q) :
    iop.HasRoundQueryBound (fun _ => Q) :=
  fun x chals j => (iop.roundQueryCount_le_queryComplexity x chals j).trans (hQ x chals)

end PublicCoinIOP

/-! ### Merkle hash query-cost bounds for `bcsVerifyROM` -/

section MerkleVerifyBounds

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- A total query bound `HasQueryBound Q` bounds `bcsVerifyROM` by `Q * (d + 1)` Merkle hash
queries for every statement `x` and proof `prf`. -/
theorem isCostBounded_bcsMTCost_bcsVerifyROM_of_hasQueryBound
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {Q : ℕ} (hQ : iop.HasQueryBound Q)
    (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) :
    IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) (Q * (d + 1)) :=
  isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count iop encSym x prf (hQ x)

/-- A per-round query bound `HasRoundQueryBound q` bounds `bcsVerifyROM` by
`(∑ j, q j) * (d + 1)` Merkle hash queries for every statement `x` and proof `prf`. -/
theorem isCostBounded_bcsMTCost_bcsVerifyROM_of_hasRoundQueryBound
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {q : Fin r → ℕ} (hq : iop.HasRoundQueryBound q)
    (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) :
    IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) ((∑ j : Fin r, q j) * (d + 1)) :=
  isCostBounded_bcsMTCost_bcsVerifyROM_of_hasQueryBound hq.hasQueryBound encSym x prf

end MerkleVerifyBounds

-- Defensive arithmetically nontrivial (`< 1`) non-vacuity check directly on canonical
-- `BCS.PublicCoinIOP`, `stateRestorationSoundness_of_roundByRound`, and
-- `bcsROMSoundness_of_stateRestoration`: for `r = 1`, `d = 0`, `Chal = Fin 16`, `σ = 8`, and a
-- prover with `t_FS = 0`, `t_MT = 0`, `q_V = 1`, the concrete ROM soundness bound is `9 / 64 < 1`.
private example :
    let iop : PublicCoinIOP 1 0 Bool Unit (Fin 16) (Fin 16) :=
      { proveRound := fun _ _ _ _ _ => 0
        queries := fun _ _ => [(0, 0)]
        decide := fun x chals ans =>
          x || match ans with
            | [s] => s == chals 0
            | _ => false }
    let encSym : Fin 16 → List Bool := fun s => List.replicate s.val true
    let P : OracleComp (BCSROMSpec Bool (Fin 16)) (Bool × BCSProof 1 (Fin 16)) :=
      pure (false, ⟨fun _ => [], [⟨0, []⟩]⟩)
    iop.HasRoundQueryBound ![1] ∧
      (bcsSoundnessGame iop encSym {true} P 8 true).toNNReal ≤ (9 : ℝ≥0) / 64 ∧
      ((9 : ℝ≥0) / 64 : ℝ≥0) < 1 := by
  intro iop encSym P
  let decSym : List Bool → Fin 16 := fun l => if h : l.length < 16 then ⟨l.length, h⟩ else 0
  have hdec : Function.LeftInverse decSym encSym := fun s => by
    simp only [encSym, decSym, List.length_replicate, s.isLt, ↓reduceDIte, Fin.eta]
  have hrb : iop.HasRoundQueryBound ![1] := by
    intro x chals j
    fin_cases j
    simp only [PublicCoinIOP.roundQueryCount_eq, iop]
    decide
  let doomed : Bool → List (OracleTable 0 (Fin 16) × Fin 16) → Prop :=
    fun x pref => x = false ∧ ∀ e ∈ pref, e.1 0 ≠ e.2
  let goodStep : Bool → List (OracleTable 0 (Fin 16) × Fin 16) →
      OracleTable 0 (Fin 16) → Fin 16 → Prop :=
    fun _ _ π c => π 0 ≠ c
  have hrbr : IOPRoundByRoundSoundness iop {true} doomed goodStep :=
    { init_doomed := fun x hx =>
        ⟨Bool.eq_false_iff.mpr fun ht => hx (Set.mem_singleton_iff.mpr ht), fun _ h => by cases h⟩
      step_doomed := fun _ _ _ _ ⟨hx, hpref⟩ hgood =>
        ⟨hx, fun e he => (List.mem_append.mp he).elim (hpref e) fun h2 =>
          (List.mem_singleton.mp h2).symm ▸ hgood⟩
      reject_of_doomed := fun x oracles chals ⟨hx, hall⟩ => by
        simp only [iopVerify, iopAnswers, iop, hx, List.map_cons, List.map_nil, Bool.false_or,
          beq_eq_false_iff_ne]
        exact hall (oracles 0, chals 0) (by simp) }
  have hsr : IOPStateRestorationSoundness iop {true} (fun b => (b : ℝ≥0∞) * (1 / 16)) := by
    refine stateRestorationSoundness_of_roundByRound hrbr fun _ _ _ π _ => ?_
    classical
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin]
    have hfilt : (Finset.univ.filter fun c : Fin 16 => ¬ goodStep false [] π c) = {π 0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodStep, not_not,
        Finset.mem_singleton, eq_comm]
    rw [show (Finset.univ.filter (· ∈ {c : Fin 16 | ¬ goodStep false [] π c})) = {π 0} from hfilt]
    simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat, one_mul, one_div, le_rfl]
  have hMT : IsCostBounded bcsMTCost (bcsSoundnessProg iop encSym {true} P) 1 := by
    refine isCostBounded_bcsMTCost_bcsSoundnessProg iop encSym {true} (t_MT := 0) (q_V := 1)
      (.pure _ 0) fun x prf _ => ?_
    simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, zero_add, mul_one] using
      isCostBounded_bcsMTCost_bcsVerifyROM_of_hasRoundQueryBound hrb encSym x prf
  have hrom := bcsROMSoundness_of_stateRestoration hsr hdec 0 8 (t_FS := 0) (Q_MT := 1)
    (.pure _ 0) hMT
  rw [Fintype.card_fin] at hrom
  ennreal_to_nnreal at hrom
  exact ⟨hrb, hrom.trans_eq (by norm_num), by norm_num⟩

end Cslib.Crypto.Protocols.BCS
