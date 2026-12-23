/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian.MicaliSoundness
public import CslibFrontier.Crypto.Computational.Kilian.MicaliRaw
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete query-bounded ROM soundness and tradeoffs for Micali's CS proofs

Unregistered `Game.SuccWithin` packaging and `(m, σ)` parameter calibration on top of
`MicaliSoundness` and `MicaliRaw` (the unsalted two-channel ROM adaptation of `[Micali2000]` and
`[ChiesaYogev2024]`, Construction 21.1.1 and Theorem 21.2.1, printed pp. 239–242) over
`MicaliBudget`, achieving `(2⁻¹) ^ κ` soundness error, together with the `fsGrindProver`
(`1 - (1 / 2) ^ (t_FS + 1)`) Fiat–Shamir grinding break for all `t_FS : ℕ`.

## Main definitions

* `Cslib.Crypto.MicaliBudget`, `Cslib.Crypto.micaliSoundnessErr`, `Cslib.Crypto.WithinMicali`,
  `Cslib.Crypto.WithinMicaliRaw`: query budgets, explicit concrete ROM soundness error surface,
  and prover admissibility predicates for structured and raw-byte Micali proofs.
* `Cslib.Crypto.micaliCalibratedReps`, `Cslib.Crypto.micaliCalibratedDigest`: explicit
  `(m, σ)` calibration achieving `(2⁻¹) ^ κ` concrete ROM soundness error.
* `Cslib.Crypto.grindVerifier`, `Cslib.Crypto.fsGrindProver`: 1-coin PCP verifier and adaptive
  Fiat–Shamir grinding prover achieving exact `1 - (1 / 2) ^ (t_FS + 1)` success at `m = 1`.

## Main results

* `Cslib.Crypto.succWithin_micaliSoundnessGame`,
  `Cslib.Crypto.succWithin_micaliRawSoundnessGame`,
  `Cslib.Crypto.micaliSoundnessErr_calibrated_le`,
  `Cslib.Crypto.succWithin_micaliSoundnessGame_calibrated`,
  `Cslib.Crypto.succWithin_micaliRawSoundnessGame_calibrated`: concrete and calibrated
  `Game.SuccWithin` two-channel ROM soundness bounds.
* `Cslib.Crypto.grindVerifier_sound`, `Cslib.Crypto.isCostBounded_fsGrindProver`,
  `Cslib.Crypto.withinMicali_fsGrindProver`, `Cslib.Crypto.succProbability_micali_grinding`,
  `Cslib.Crypto.not_succWithin_micali_grinding`: exact Fiat–Shamir grinding attack and
  `¬ Game.SuccWithin` refutation for all `t_FS : ℕ`.

## References

* [S. Micali, *Computationally Sound Proofs*][Micali2000].
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 21.1.1 and Theorem 21.2.1, printed pp. 239–242.
-/

public section

namespace Cslib.Crypto

open Cslib Complexity Probability OracleComp
open scoped NNReal ENNReal

/-! ### Query budgets and `Game.SuccWithin` ROM bounds -/

/-- Query budget for concrete Micali ROM security theorems: bounds the prover's Merkle-tree hash
calls, Fiat–Shamir oracle calls, and verifier Merkle-tree hash calls. -/
@[ext]
structure MicaliBudget where
  /-- Maximum Merkle-tree hash oracle queries made by the cheating prover. -/
  mtProver : ℕ
  /-- Maximum Fiat–Shamir oracle queries made by the cheating prover. -/
  fsProver : ℕ
  /-- Maximum Merkle-tree hash oracle queries made by `micaliVerify` on prover outputs. -/
  mtVerifier : ℕ
  deriving DecidableEq, Repr

/-- Explicit `ℝ≥0` concrete ROM soundness error against `r : MicaliBudget` with `σ n`-bit
Merkle digests and `m n` Fiat–Shamir repetitions. -/
@[expose] noncomputable def micaliSoundnessErr (σ m : ℕ → ℕ) (n : ℕ)
    (r : MicaliBudget) : ℝ≥0 :=
  ((r.fsProver + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ m n +
    ((r.mtProver + r.mtVerifier : ℕ) : ℝ≥0) *
      (((3 * (r.mtProver + r.mtVerifier) + (r.fsProver + 1) : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0)⁻¹) ^ σ n)

/-- Admissibility predicate for randomized structured Micali ROM cheating provers under
`MicaliBudget`. -/
@[expose] def WithinMicali {α : Type} (V : PCPVerifier α) (n : ℕ) (r : MicaliBudget)
    (P : ℕ → ProbOracleComp (MicaliSpec α) (α × MicaliProof)) : Prop :=
  (P n).IsCostBounded micaliProbMTCost r.mtProver ∧
    (P n).IsCostBounded micaliProbFSCost r.fsProver ∧
    ∀ x proof, (x, proof) ∈ (P n).support →
      OracleComp.IsCostBounded micaliMTCost (micaliVerify V x proof) r.mtVerifier

/-- Admissibility predicate for randomized bounded-prefix raw-byte Micali ROM cheating provers
under `MicaliBudget` when verifier queries per repetition are at most `d`. -/
@[expose] def WithinMicaliRaw {α : Type} (V : PCPVerifier α) (m : ℕ → ℕ) (d n : ℕ)
    (r : MicaliBudget) (P : ℕ → ProbOracleComp (MicaliSpec α) (α × List Bool)) : Prop :=
  (P n).IsCostBounded micaliProbMTCost r.mtProver ∧
    (P n).IsCostBounded micaliProbFSCost r.fsProver ∧
    ∀ x rawProof, (x, rawProof) ∈ (P n).support →
      m n * d * (kilianDepth V x + 1) ≤ r.mtVerifier

/-- Unregistered `Game.SuccWithin` packaging of `micaliSoundness_bound_of_prover_verifier` (the
unsalted two-channel ROM soundness bound for structured Micali proofs). -/
theorem succWithin_micaliSoundnessGame {α : Type} [DecidableEq α] (V : PCPVerifier α)
    (L : Set α) (σ m : ℕ → ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x) :
    Game.SuccWithin (fun P n => micaliSoundnessGame V L (P n) (σ n) (m n))
      (WithinMicali V) (micaliSoundnessErr σ m) := by
  intro n r P ⟨hMT, hFS, hV⟩
  ennreal_to_nnreal [Game.succProbability, micaliSoundnessErr, one_div, inv_pow] using
    micaliSoundness_bound_of_prover_verifier V L (σ n) (m n) hsound hMT hFS hV

/-- Unregistered `Game.SuccWithin` packaging of `micaliRawSoundness_bound` (the unsalted
two-channel ROM soundness bound for bounded-prefix raw Micali proofs). -/
theorem succWithin_micaliRawSoundnessGame {α : Type} [DecidableEq α] (V : PCPVerifier α)
    (L : Set α) (σ m : ℕ → ℕ) (d : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    Game.SuccWithin (fun P n => micaliRawSoundnessGame V L (P n) (σ n) (m n))
      (WithinMicaliRaw V m d) (micaliSoundnessErr σ m) := by
  intro n r P ⟨hMT, hFS, hdepth⟩
  ennreal_to_nnreal [Game.succProbability, micaliSoundnessErr, one_div, inv_pow] using
    micaliRawSoundness_bound V L (σ n) (m n) d hsound hq hMT hFS hdepth

/-! ### Concrete `(m, σ)` calibration -/

/-- Repetition count calibrated so `(fsProver + 1) * 2⁻ᵐ ≤ (1 / 2) * (2⁻¹) ^ κ`. -/
@[expose] def micaliCalibratedReps (κ fsProver : ℕ) : ℕ := κ + Nat.clog 2 (fsProver + 1) + 1

/-- Merkle digest length calibrated so the Merkle bad-event term is at most `(1 / 2) * 2⁻ᵏ`. -/
@[expose] def micaliCalibratedDigest (κ mtProver fsProver mtVerifier : ℕ) : ℕ :=
  κ + Nat.clog 2
    ((mtProver + mtVerifier) * (3 * (mtProver + mtVerifier) + fsProver + 1)) + 1

private theorem mul_inv_pow_clog_add_le {a b κ : ℕ} (ha : a ≤ 2 ^ Nat.clog 2 b) :
    (a : ℝ≥0) * ((2 : ℝ≥0) ^ (κ + Nat.clog 2 b + 1))⁻¹ ≤
      (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
  set c := Nat.clog 2 b
  have hpow : ((2 : ℝ≥0) ^ c) ≠ 0 := by positivity
  have hpow_eq : ((2 : ℝ≥0) ^ (κ + c + 1))⁻¹ =
      ((2 : ℝ≥0) ^ c)⁻¹ * ((1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ) := by
    rw [one_div, inv_pow, ← mul_inv, ← mul_inv, ← pow_succ', ← pow_add,
      show c + (κ + 1) = κ + c + 1 by omega]
  calc (a : ℝ≥0) * ((2 : ℝ≥0) ^ (κ + c + 1))⁻¹
      ≤ ((2 : ℝ≥0) ^ c) * (((2 : ℝ≥0) ^ c)⁻¹ * ((1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ)) := by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    _ = (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
        rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]

/-- Explicit parameter calibration gives concrete ROM soundness error at most `(2⁻¹) ^ κ`. -/
theorem micaliSoundnessErr_calibrated_le (κ : ℕ) (r : MicaliBudget) :
    micaliSoundnessErr (fun _ => micaliCalibratedDigest κ r.mtProver r.fsProver r.mtVerifier)
      (fun _ => micaliCalibratedReps κ r.fsProver) 0 r ≤ ((2 : ℝ≥0)⁻¹) ^ κ := by
  unfold micaliSoundnessErr micaliCalibratedDigest micaliCalibratedReps
  have hfs_le : ((r.fsProver + 1 : ℕ) : ℝ≥0) *
      ((2 : ℝ≥0)⁻¹) ^ (κ + Nat.clog 2 (r.fsProver + 1) + 1) ≤
      (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
    rw [inv_pow]
    exact mul_inv_pow_clog_add_le (Nat.le_pow_clog (by decide) (r.fsProver + 1))
  have hmt_le :
      ((r.mtProver + r.mtVerifier : ℕ) : ℝ≥0) *
          (((3 * (r.mtProver + r.mtVerifier) + (r.fsProver + 1) : ℕ) : ℝ≥0) *
            ((2 : ℝ≥0)⁻¹) ^ (κ + Nat.clog 2
              ((r.mtProver + r.mtVerifier) *
                (3 * (r.mtProver + r.mtVerifier) + r.fsProver + 1)) + 1)) ≤
        (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
    have hlog := Nat.le_pow_clog (by decide : 1 < 2)
      ((r.mtProver + r.mtVerifier) * (3 * (r.mtProver + r.mtVerifier) + r.fsProver + 1))
    rw [← mul_assoc, ← Nat.cast_mul, inv_pow]
    exact mul_inv_pow_clog_add_le (by simpa only [Nat.add_assoc] using hlog)
  have hhalf : (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ + (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ =
      ((2 : ℝ≥0)⁻¹) ^ κ := by
    rw [← add_mul]
    norm_num
  exact (add_le_add hfs_le hmt_le).trans_eq hhalf

/-- **Calibrated concrete ROM soundness (`Game.SuccWithin`)** achieving `(2⁻¹) ^ κ n` error under
`(micaliCalibratedDigest, micaliCalibratedReps)`. -/
theorem succWithin_micaliSoundnessGame_calibrated {α : Type} [DecidableEq α]
    (V : PCPVerifier α) (L : Set α) (κ : ℕ → ℕ) (B : ℕ → MicaliBudget)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x) :
    Game.SuccWithin
      (fun P n => micaliSoundnessGame V L (P n)
        (micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
        (micaliCalibratedReps (κ n) (B n).fsProver))
      (fun n _ P => WithinMicali V n (B n) P) (fun n (_ : Unit) => ((2 : ℝ≥0)⁻¹) ^ κ n) :=
  fun n _ P hP => (succWithin_micaliSoundnessGame V L
    (fun n => micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
    (fun n => micaliCalibratedReps (κ n) (B n).fsProver) hsound n (B n) P hP).trans
    (micaliSoundnessErr_calibrated_le (κ n) (B n))

/-- Raw-prover calibrated `2⁻ᵏ` ROM soundness counterpart. -/
theorem succWithin_micaliRawSoundnessGame_calibrated {α : Type} [DecidableEq α]
    (V : PCPVerifier α) (L : Set α) (κ : ℕ → ℕ) (B : ℕ → MicaliBudget) (d : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    Game.SuccWithin
      (fun P n => micaliRawSoundnessGame V L (P n)
        (micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
        (micaliCalibratedReps (κ n) (B n).fsProver))
      (fun n _ P => WithinMicaliRaw V (fun k => micaliCalibratedReps (κ k) (B k).fsProver)
        d n (B n) P)
      (fun n (_ : Unit) => ((2 : ℝ≥0)⁻¹) ^ κ n) :=
  fun n _ P hP => (succWithin_micaliRawSoundnessGame V L
    (fun n => micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
    (fun n => micaliCalibratedReps (κ n) (B n).fsProver) d hsound hq n (B n) P hP).trans
    (micaliSoundnessErr_calibrated_le (κ n) (B n))

/-! ### Concrete parameter-threshold attack (Fiat–Shamir grinding) -/

section Attacks

/-- Minimal 1-coin PCP verifier over `Bool` accepting `ρ = [true]` regardless of proof bits: every
fixed proof passes half the coins on `true ∉ ({false} : Set Bool)`, modeling PCP soundness `1 / 2`
while isolating Fiat–Shamir repetition and grinding behavior. -/
@[expose] def grindVerifier : PCPVerifier Bool where
  coins _ := 1
  queries _ := []
  verdict := fun x => decide (x.random = [true])

/-- `grindVerifier` has PCP soundness error `1 / 2` outside `{false}`. -/
theorem grindVerifier_sound :
    ∀ x ∉ ({false} : Set Bool), ∀ π : List Bool,
      2 * grindVerifier.acceptCount x π ≤ 2 ^ grindVerifier.coins x := by
  intro x hx π
  have hx' : x = true := by cases x <;> simp_all
  subst hx'
  have hcard : grindVerifier.acceptCount true π ≤ 1 := by
    unfold PCPVerifier.acceptCount acceptCount grindVerifier PCPVerifier.accepts PCPVerifier.answers
    simp only [decide_eq_true_eq]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha0 : a 0 = true := by simpa using congrArg List.head? ha
    have hb0 : b 0 = true := by simpa using congrArg List.head? hb
    exact funext fun i => by rw [Fin.eq_zero i, ha0, hb0]
  simpa [grindVerifier] using Nat.mul_le_mul_left 2 hcard

private def fsGrindLoop (fallback : List Bool) :
    ℕ → ProbOracleComp (MicaliSpec Bool) (Bool × MicaliProof)
  | 0 => pure (true, { root := fallback, response := [[]] })
  | k + 1 => do
    let ρs ← ProbOracleComp.query (spec := MicaliSpec Bool) (.inr (true, List.replicate k true))
    if ρs = [[true]] then
      pure (true, { root := List.replicate k true, response := [[]] })
    else
      fsGrindLoop fallback k

/-- Adaptive Fiat-Shamir grinding loop querying `t` distinct roots `List.replicate i true`
(`i = 0, ..., t - 1`) in `m = 1` repetition; on receiving `[[true]]`, it stops and returns that
winning root. If all `t` queries miss, it returns the fresh unqueried root `List.replicate t true`,
yielding `t + 1` independent trials (matching `fsProver + 1` in `micaliSoundnessErr`). Because
structured `micaliVerify` does not enforce `proof.root.length = σ`, `List.replicate i true` stays
distinct for every `σ : ℕ` even when `t + 1 > 2 ^ σ`. -/
def fsGrindProver (t : ℕ) : ProbOracleComp (MicaliSpec Bool) (Bool × MicaliProof) :=
  fsGrindLoop (List.replicate t true) t

private theorem isCostBounded_fsGrindLoop (fallback : List Bool) (k : ℕ) :
    (fsGrindLoop fallback k).IsCostBounded micaliProbMTCost 0 ∧
      (fsGrindLoop fallback k).IsCostBounded micaliProbFSCost k := by
  induction k with
  | zero => exact ⟨.pure _ 0, .pure _ 0⟩
  | succ k ih =>
    dsimp [fsGrindLoop]
    refine ⟨?_, ?_⟩
    · refine (ProbOracleComp.isCostBounded_query (spec := MicaliSpec Bool) micaliMTCost
        (.inr (true, List.replicate k true))).bind (m := 0) fun ρs => ?_
      split_ifs
      · exact .pure _ 0
      · exact ih.1
    · rw [Nat.add_comm k 1]
      refine (ProbOracleComp.isCostBounded_query (spec := MicaliSpec Bool) micaliFSCost
        (.inr (true, List.replicate k true))).bind (m := k) fun ρs => ?_
      split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · exact ih.2

/-- `fsGrindProver t` makes `0` Merkle queries and at most `t` Fiat-Shamir queries. -/
theorem isCostBounded_fsGrindProver (t : ℕ) :
    (fsGrindProver t).IsCostBounded micaliProbMTCost 0 ∧
      (fsGrindProver t).IsCostBounded micaliProbFSCost t :=
  isCostBounded_fsGrindLoop (List.replicate t true) t

/-- Any family running `fsGrindProver t` with `t ≤ r.fsProver` satisfies `WithinMicali` for
`grindVerifier` (since `grindVerifier` makes `0` Merkle queries). -/
theorem withinMicali_fsGrindProver (n : ℕ) (r : MicaliBudget) {t : ℕ} (ht : t ≤ r.fsProver) :
    WithinMicali grindVerifier n r (fun _ => fsGrindProver t) := by
  have hbd := isCostBounded_fsGrindProver t
  refine ⟨hbd.1.mono (Nat.zero_le _), hbd.2.mono ht, fun x prf _ => ?_⟩
  rw [← Nat.zero_add r.mtVerifier]
  refine (OracleComp.IsCostBounded.query (spec := MicaliSpec Bool) (cost := micaliMTCost)
    (.inr _)).bind fun ρs =>
      (OracleComp.IsCostBounded.liftLeft ?_ fun _ => le_rfl).mono (Nat.zero_le _)
  unfold kilianVerifyProg
  have hmapM : ∀ xs : List (List Bool × List (MerkleOpening Bool)),
      OracleComp.IsCostBounded (fun x => micaliMTCost (α := Bool) (.inl x))
        (xs.mapM fun p => kilianCheckProg grindVerifier x prf.root p.1 p.2) 0 := by
    intro xs
    induction xs with
    | nil => simpa using OracleComp.IsCostBounded.pure [] 0
    | cons hd tl ih =>
      have hhd : OracleComp.IsCostBounded (fun x => micaliMTCost (α := Bool) (.inl x))
          (kilianCheckProg grindVerifier x prf.root hd.1 hd.2) 0 := by
        simp only [kilianCheckProg, grindVerifier, List.zip_nil_left, List.mapM_nil, pure_bind]
        exact OracleComp.IsCostBounded.pure _ 0
      simpa [List.mapM_cons] using hhd.bind (m := 0) fun y =>
        ih.bind (m := 0) fun ys => OracleComp.IsCostBounded.pure (y :: ys) 0
  exact (hmapM (ρs.zip prf.response)).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem kilianChallenges_one_grind_eq :
    ProbComp.eval (kilianChallenges grindVerifier 1 true) =
      (PMF.uniformOfFintype Bool).map fun b => [[b]] := by
  simp only [kilianChallenges, OracleComp.replicate, grindVerifier, BitString.sampleList]
  simp

private theorem map_fst_runWith_grind_fs (σ : ℕ) (root : List Bool)
    (c : RandomOracle.Cache (MicaliSpec Bool)) (hc : c (.inr (true, root)) = none)
    (k : List (List Bool) → ProbOracleComp (MicaliSpec Bool) Bool) :
    (ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (ProbOracleComp.query (spec := MicaliSpec Bool) (.inr (true, root)) >>= k) c).map
        Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
          (k [[b]]) (Function.update c (.inr (true, root)) (some [[b]]))).map Prod.fst := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    RandomOracle.answer_of_none _ _ _ hc]
  simp only [micaliOracleDist, kilianChallenges_one_grind_eq, PMF.map_bind, PMF.bind_map,
    Function.comp_def]

private theorem verify_grind_singleton (σ : ℕ) (root : List Bool) (b : Bool)
    (c : RandomOracle.Cache (MicaliSpec Bool)) (hc : c (.inr (true, root)) = some [[b]]) :
    ((OracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliVerify grindVerifier true { root := root, response := [[]] }) c).map Prod.fst) =
      PMF.pure b := by
  have hkv : kilianVerifyProg grindVerifier true root [[b]] [[]] = pure b := by
    cases b <;> simp [kilianVerifyProg, kilianCheckProg, grindVerifier]
  simp only [micaliVerify, OracleComp.runWith_bind, OracleComp.liftRight_query,
    OracleComp.runWith_query, RandomOracle.answer_of_some _ _ _ _ hc, PMF.pure_bind,
    hkv, OracleComp.liftLeft_pure, OracleComp.runWith_pure, PMF.pure_map]

private theorem verify_grind_soundness_leaf (σ : ℕ) (L : Set Bool) (hL : (true : Bool) ∉ L)
    (c : RandomOracle.Cache (MicaliSpec Bool)) (root : List Bool) (b : Bool) :
    ((ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliSoundnessProg grindVerifier L (pure (true, { root := root, response := [[]] })))
        (Function.update c (.inr (true, root)) (some [[b]]))).map Prod.fst) = PMF.pure b := by
  have hup : Function.update c (.inr (true, root)) (some [[b]]) (.inr (true, root)) =
      some [[b]] := Function.update_self _ _ _
  rw [micaliSoundnessProg, pure_bind]
  dsimp only
  have hd : ∀ inst, @decide ((true : Bool) ∉ L) inst = true := fun _ => decide_eq_true hL
  rw [hd]
  simp only [Bool.true_and, bind_pure, ProbOracleComp.runWith_liftRight]
  exact verify_grind_singleton σ root b _ hup

private theorem runWith_fsGrindLoop_false (σ : ℕ) (fallback : List Bool) (m : ℕ)
    (hfb_len : m ≤ fallback.length) (c : RandomOracle.Cache (MicaliSpec Bool))
    (hfb : c (.inr (true, fallback)) = none)
    (hc : ∀ i < m, c (.inr (true, List.replicate i true)) = none) :
    ((ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliSoundnessProg grindVerifier {false} (fsGrindLoop fallback m)) c).map Prod.fst)
      false = (1 / 2 : ℝ≥0∞) ^ (m + 1) := by
  induction m generalizing c with
  | zero =>
    have hstep : micaliSoundnessProg grindVerifier {false} (fsGrindLoop fallback 0) =
        (ProbOracleComp.query (spec := MicaliSpec Bool) (.inr (true, fallback)) >>= fun ρs =>
          OracleComp.liftRight (spec₁ := unifSpec) (OracleComp.liftLeft (spec₂ := MicaliFSSpec Bool)
            (kilianVerifyProg grindVerifier true fallback ρs [[]]))) := by
      simp [micaliSoundnessProg, fsGrindLoop, micaliVerify, ProbOracleComp.query,
        show true.and = id from funext Bool.true_and]
    rw [hstep, map_fst_runWith_grind_fs σ fallback c hfb, PMF.uniformOfFintype_bool_bind_apply]
    have hres : ∀ b : Bool,
        ((ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
          (OracleComp.liftRight (spec₁ := unifSpec)
            (OracleComp.liftLeft (spec₂ := MicaliFSSpec Bool)
              (kilianVerifyProg grindVerifier true fallback [[b]] [[]])))
          (Function.update c (.inr (true, fallback)) (some [[b]]))).map Prod.fst) = PMF.pure b :=
      fun b => by
        have hkv : kilianVerifyProg grindVerifier true fallback [[b]] [[]] = pure b := by
          cases b <;> simp [kilianVerifyProg, kilianCheckProg, grindVerifier]
        simp [hkv, OracleComp.liftLeft_pure, PMF.pure_map]
    simp [hres, PMF.pure_apply]
  | succ k ih =>
    have hk := hc k (Nat.lt_succ_self k)
    have hstep : fsGrindLoop fallback (k + 1) = (do
        let ρs ← ProbOracleComp.query (spec := MicaliSpec Bool) (.inr (true, List.replicate k true))
        if ρs = [[true]] then
          pure (true, { root := List.replicate k true, response := [[]] })
        else fsGrindLoop fallback k) := rfl
    rw [micaliSoundnessProg, hstep, bind_assoc, map_fst_runWith_grind_fs σ _ c hk,
      PMF.uniformOfFintype_bool_bind_apply]
    have hne_len : ∀ (r : List Bool), r.length ≠ k →
        (.inr (true, r) : List Bool ⊕ Bool × List Bool) ≠ .inr (true, List.replicate k true) :=
      fun r hr heq => hr (by
        have := congrArg (fun q : List Bool ⊕ (Bool × List Bool) => match q with
          | .inl _ => 0 | .inr (_, l) => l.length) heq
        simpa only [List.length_replicate] using this)
    have hup_fb : Function.update c (.inr (true, List.replicate k true)) (some [[false]])
        (.inr (true, fallback)) = none := by
      rw [Function.update_of_ne (hne_len fallback (by omega)), hfb]
    have hup_none : ∀ i < k,
        Function.update c (.inr (true, List.replicate k true)) (some [[false]])
          (.inr (true, List.replicate i true)) = none := fun i hi => by
      rw [Function.update_of_ne (hne_len _ (by simp; omega)), hc i (Nat.lt_succ_of_lt hi)]
    have hbt := verify_grind_soundness_leaf σ {false} (by simp) c (List.replicate k true) true
    rw [micaliSoundnessProg] at hbt
    dsimp only
    rw [ite_eq_right (fun h : ([[false]] : List (List Bool)) = [[true]] => by cases h),
      ite_eq_left rfl, hbt, ← micaliSoundnessProg, ih (by omega) _ hup_fb hup_none]
    simp only [PMF.pure_apply, Bool.false_eq_true, ↓reduceIte, pow_succ', one_div]
    ring

/-- **Adaptive Fiat–Shamir grinding bound (`m = 1`)**: for every `σ t_FS : ℕ`, `fsGrindProver t_FS`
makes `0` Merkle queries and at most `t_FS` Fiat–Shamir queries while breaking `micaliSoundnessGame`
on `grindVerifier` with exact probability `1 - (1 / 2) ^ (t_FS + 1)` (structured `micaliVerify`
does not enforce `proof.root.length = σ`, so `List.replicate i true` stays distinct even when
`t_FS + 1 > 2 ^ σ`). -/
theorem succProbability_micali_grinding (σ t_FS : ℕ) :
    Game.succProbability (micaliSoundnessGame grindVerifier {false} (fsGrindProver t_FS) σ 1) =
      1 - (1 / 2 : ℝ≥0) ^ (t_FS + 1) := by
  have hfalse :
      micaliSoundnessGame grindVerifier {false} (fsGrindProver t_FS) σ 1 false =
        (1 / 2 : ℝ≥0∞) ^ (t_FS + 1) :=
    runWith_fsGrindLoop_false σ (List.replicate t_FS true) t_FS (by simp)
      (fun _ => none) rfl fun _ _ => rfl
  have hprob : (Game.succProbability
      (micaliSoundnessGame grindVerifier {false} (fsGrindProver t_FS) σ 1) : ℝ) =
        1 - (1 / 2 : ℝ) ^ (t_FS + 1) := by
    change ((micaliSoundnessGame grindVerifier {false} (fsGrindProver t_FS) σ 1 true).toNNReal :
      ℝ) = _
    rw [ENNReal.coe_toNNReal_eq_toReal, Cslib.Probability.PMF.toReal_true_eq_one_sub, hfalse,
      ENNReal.toReal_pow]
    simp
  rw [← NNReal.coe_inj]
  have hsub : ((1 / 2 : ℝ≥0) ^ (t_FS + 1)) ≤ 1 :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans_eq (one_pow _)
  simpa only [NNReal.coe_sub hsub, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_ofNat] using hprob

/-- **Refutation of sub-grinding error at `m = 1`**: for every `r : MicaliBudget`, any concrete
error surface smaller than `1 - (1 / 2) ^ (r.fsProver + 1)` fails `Game.SuccWithin`. -/
theorem not_succWithin_micali_grinding (σ : ℕ → ℕ) {ε : ℕ → MicaliBudget → ℝ≥0}
    {n₀ : ℕ} {r : MicaliBudget}
    (hε : ε n₀ r < 1 - (1 / 2 : ℝ≥0) ^ (r.fsProver + 1)) :
    ¬ Game.SuccWithin (fun P n => micaliSoundnessGame grindVerifier {false} (P n) (σ n) 1)
      (WithinMicali grindVerifier) ε := by
  intro h
  have hwithin := withinMicali_fsGrindProver n₀ r (t := r.fsProver) le_rfl
  exact not_lt_of_ge ((succProbability_micali_grinding (σ n₀) r.fsProver) ▸
    h n₀ r (fun _ => fsGrindProver r.fsProver) hwithin) hε

end Attacks

end Cslib.Crypto
