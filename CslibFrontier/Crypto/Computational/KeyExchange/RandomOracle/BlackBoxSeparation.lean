/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Impossibilities.BlackBoxSeparation.Framework
public import CslibFrontier.Crypto.Impossibilities.BlackBoxSeparation.Simon
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.Model
import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BarakMahmoody
import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.HeavyQuery
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Black-Box Separation Bridge: Random-Oracle `OWF ↛ Seminormal Key Exchange`

This module instantiates the Reingold–Trevisan–Vadhan (`[ReingoldTrevisanVadhan2004]`) black-box
separation framework (`BlackBoxSeparation.Framework`) on the random-oracle key-exchange separation
(`[ImpagliazzoRudich1989]`, `[BarakMahmoody2009]`): combining `rom_owf_secure_of_simon`
(`BlackBoxSeparation.Simon`) with `ROMKeyAgreement.barakMahmoody_seminormal_attack`
(`KeyExchange.RandomOracle.BarakMahmoody`), we rule out relativizing reductions from a
random-oracle OWF to seminormal key agreement (`not_exists_relativizing_owf_to_seminormal_ke_rom`).

**Intermediate scope (`#13735`):** This bridge inherits `BarakMahmoody.lean`'s seminormal-form
restriction (`∀ r, protocol.stepBound r ≤ 1`, i.e. `ROMKeyAgreement.IsSeminormal`), tracked as an
open milestone toward arbitrary interactive ROM key-exchange protocols in issue `#13735`.

## Main definitions

* `Cslib.Crypto.BlackBoxSeparation.FiniteSeminormalROMKA`: finite seminormal `ROMKeyAgreement`
  protocol with positive honest query budget `≤ q_honest` and agreement probability `≥ α`.
* `Cslib.Crypto.BlackBoxSeparation.romKeyRecoveryGame`: eavesdropper key-recovery game over
  `fullPrefixLaw` and `alicePosteriorKeyProb`.
* `Cslib.Crypto.BlackBoxSeparation.romOWFPrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.romSeminormalKEPrimitive`: RTV primitives over the uniform
  random-oracle world `Unit`.

## Main results

* `Cslib.Crypto.BlackBoxSeparation.not_exists_relativizing_owf_to_seminormal_ke_rom`: rules out
  relativizing reductions from a random-oracle OWF to seminormal key agreement whenever
  `loss Q_max ((mapBudget Q_max + 2) / N) < α - ε` at `Q_max = ⌈48 * q_honest ^ 2 / ε ^ 2⌉`.

## References

Citations use bibliographic metadata only (`references.bib`); paywalled proceedings texts were not
locally inspected and no paper-internal numbering is claimed:

* [O. Reingold, L. Trevisan, S. Vadhan, *Notions of Reducibility between Cryptographic
  Primitives*][ReingoldTrevisanVadhan2004], TCC 2004, LNCS 2951, 1–20.
* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.BlackBoxSeparation

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.KeyExchange.RandomOracle
open scoped NNReal ENNReal

/-- A finite seminormal ROM key-agreement protocol over oracle `Fin N → Fin (N * N)` with honest
query budget at most `q_honest` (and positive) and key-agreement probability at least `α`.
The seminormal condition `∀ r, protocol.stepBound r ≤ 1` matches `ROMKeyAgreement.IsSeminormal`
(extension to arbitrary non-seminormal ROM protocols is tracked in `#13735`). -/
structure FiniteSeminormalROMKA (N : ℕ) [NeZero N] (Msg Key : Type) [DecidableEq Key]
    (q_honest : ℕ) (α : ℝ≥0) where
  /-- Underlying interactive ROM key-agreement protocol. -/
  protocol : ROMKeyAgreement (Fin N) (Fin (N * N)) Msg Key
  /-- Finiteness of Alice's local state space. -/
  fintypeA : Fintype protocol.StateA
  /-- Decidable equality on Alice's local state space. -/
  decEqA : DecidableEq protocol.StateA
  /-- Finiteness of Bob's local state space. -/
  fintypeB : Fintype protocol.StateB
  /-- Every turn makes at most one oracle query (`ROMKeyAgreement.IsSeminormal`, `#13735`). -/
  isSeminormal : ∀ r : Fin protocol.rounds, protocol.stepBound r ≤ 1
  /-- The protocol makes at least one honest oracle query. -/
  budget_pos : 0 < protocol.totalBudget
  /-- Total honest query budget is at most `q_honest`. -/
  budget_le : protocol.totalBudget ≤ q_honest
  /-- Honest agreement probability is at least `α`. -/
  agree_ge : (α : ℝ) ≤ protocol.agreementProb

/-- Key-recovery game for a finite seminormal ROM key-agreement protocol `K` against a
transcript-observing cache-producing eavesdropper `eve`: draws an execution from `fullPrefixLaw`,
runs `eve T` against the oracle to produce a cache `E'`, and accepts with probability
`alicePosteriorKeyProb K.protocol E' T k_B`. -/
@[expose] noncomputable def romKeyRecoveryGame {N q_honest : ℕ} {Msg Key : Type}
    [NeZero N] [DecidableEq Msg] [DecidableEq Key] {α : ℝ≥0}
    (K : FiniteSeminormalROMKA N Msg Key q_honest α)
    (eve : (Fin K.protocol.rounds → Msg) →
      ProbOracleComp (ROSpec (Fin N) (Fin (N * N))) (ROCache (Fin N) (Fin (N * N)))) : Game :=
  letI := K.fintypeA
  letI := K.decEqA
  letI := K.fintypeB
  (K.protocol.fullPrefixLaw K.protocol.rounds le_rfl).bind fun x =>
    match x with
    | (H, T, _, vB) =>
      ((ProbComp.eval ((eve T).runLog fun q => pure (H q))).map Prod.fst).bind fun E' =>
        let kB := K.protocol.bobKey vB.lastState (List.ofFn T)
        let p := K.protocol.alicePosteriorKeyProb E' T kB
        PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal p else 1 - ENNReal.ofReal p) (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr
            (K.protocol.alicePosteriorKeyProb_bounds E' T kB).2))

/-- Exact real-valued expansion of `Game.succProbability (romKeyRecoveryGame K eve)` as an
expectation over `fullPrefixLaw` and the eavesdropper's output cache distribution. -/
private theorem coe_succProbability_romKeyRecoveryGame {N q_honest : ℕ} {Msg Key : Type}
    [NeZero N] [Fintype Msg] [DecidableEq Msg] [DecidableEq Key] {α : ℝ≥0}
    (K : FiniteSeminormalROMKA N Msg Key q_honest α)
    (eve : (Fin K.protocol.rounds → Msg) →
      ProbOracleComp (ROSpec (Fin N) (Fin (N * N))) (ROCache (Fin N) (Fin (N * N)))) :
    letI := K.fintypeA
    letI := K.decEqA
    letI := K.fintypeB
    (Game.succProbability (romKeyRecoveryGame K eve) : ℝ) =
      ∑ x : (Fin N → Fin (N * N)) × (Fin K.protocol.rounds → Msg) ×
          K.protocol.PartyRun false K.protocol.rounds le_rfl ×
          K.protocol.PartyRun true K.protocol.rounds le_rfl,
        match x with
        | (H, T, _, vB) =>
          (K.protocol.fullPrefixLaw K.protocol.rounds le_rfl x).toReal *
            ∑ E' : ROCache (Fin N) (Fin (N * N)),
              (((ProbComp.eval ((eve T).runLog fun q => pure (H q))).map Prod.fst) E').toReal *
                K.protocol.alicePosteriorKeyProb E' T
                  (K.protocol.bobKey vB.lastState (List.ofFn T)) := by
  let _ := K.fintypeA
  let _ := K.decEqA
  let _ := K.fintypeB
  rw [Game.coe_succProbability, romKeyRecoveryGame, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with ⟨H, T, vA, vB⟩
  rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun E' _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  congr 1
  refine Finset.sum_congr rfl fun E' _ => ?_
  have hp0 := (K.protocol.alicePosteriorKeyProb_bounds E' T
    (K.protocol.bobKey vB.lastState (List.ofFn T))).1
  rw [PMF.ofFintype_apply]
  simp only [↓reduceIte]
  ennreal_to_real

/-- Plain random-oracle OWF primitive on `f : Fin N → Fin (N * N)` (no `Coll` queries allowed),
viewed over the canonical uniform random-oracle world `Unit`. -/
@[expose] noncomputable def romOWFPrimitive (N : ℕ) [NeZero N] : OraclePrimitive Unit :=
  OraclePrimitive.oneSided Unit
    (Fin (N * N) → ProbOracleComp (SimonSpec N (N * N)) (Fin N))
    ℕ
    (fun _ _ => True)
    (fun q A => ∀ y, IsSimonQueryBounded q 0 0 (A y))
    (fun _ _ A => simonInversionGame N (N * N) A)

/-- Seminormal ROM key-agreement primitive over oracle `Fin N → Fin (N * N)` with honest budget at
most `q_honest` and agreement at least `α`, viewed over the canonical random-oracle world `Unit`. -/
@[expose] noncomputable def romSeminormalKEPrimitive (N : ℕ) [NeZero N]
    (Msg Key : Type) [DecidableEq Msg] [DecidableEq Key]
    (q_honest : ℕ) (α : ℝ≥0) : OraclePrimitive Unit :=
  OraclePrimitive.oneSided (FiniteSeminormalROMKA N Msg Key q_honest α)
    ((K : FiniteSeminormalROMKA N Msg Key q_honest α) →
      (Fin K.protocol.rounds → Msg) →
      ProbOracleComp (ROSpec (Fin N) (Fin (N * N))) (ROCache (Fin N) (Fin (N * N))))
    ℕ
    (fun _ _ => True)
    (fun Q eve => ∀ K T, (eve K T).IsQueryBounded Q)
    (fun _ K eve => romKeyRecoveryGame K (eve K))

/-- **Random-Oracle RTV Separation Bridge (`OWF ↛ Seminormal Key Exchange`, `#13735`)**:
intermediate step combining `rom_owf_secure_of_simon` with
`ROMKeyAgreement.barakMahmoody_seminormal_attack` inside the RTV framework to rule out any
relativizing reduction from a random-oracle OWF to `α`-agreeing seminormal key agreement of honest
budget `≤ q_honest` whenever `loss Q_max ((mapBudget Q_max + 2) / N) < α - ε` at
`Q_max = ⌈48 * q_honest ^ 2 / ε ^ 2⌉`. Removing the `IsSeminormal` restriction is tracked in
issue `#13735`. -/
theorem not_exists_relativizing_owf_to_seminormal_ke_rom (N q_honest : ℕ) [NeZero N]
    (Msg Key : Type) [Finite Msg] [DecidableEq Msg] [DecidableEq Key]
    (α ε : ℝ≥0) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (mapBudget : ℕ → ℕ) (loss : ℕ → ℝ≥0 → ℝ≥0)
    (hlt : loss (Nat.ceil (48 * (q_honest : ℝ) ^ 2 / (ε : ℝ) ^ 2))
        (((mapBudget (Nat.ceil (48 * (q_honest : ℝ) ^ 2 / (ε : ℝ) ^ 2)) + 2 : ℕ) : ℝ≥0) /
          (N : ℝ≥0)) < α - ε) :
    ¬ RelativizingReduction (romOWFPrimitive N)
        (romSeminormalKEPrimitive N Msg Key q_honest α) mapBudget loss := by
  let _ := Fintype.ofFinite Msg
  let Q_max := Nat.ceil (48 * (q_honest : ℝ) ^ 2 / (ε : ℝ) ^ 2)
  refine not_relativizingReduction_of_separating_oracle () Q_max
    (((mapBudget Q_max + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0)) (α - ε) () trivial ?_ ?_ hlt
  · intro A hA
    exact (OraclePrimitive.oneSided_advantage () () A).trans_le
      (rom_owf_secure_of_simon A hA)
  · intro K _
    let eve : (K' : FiniteSeminormalROMKA N Msg Key q_honest α) →
        (Fin K'.protocol.rounds → Msg) →
        ProbOracleComp (ROSpec (Fin N) (Fin (N * N))) (ROCache (Fin N) (Fin (N * N))) :=
      fun K' T =>
        letI := K'.fintypeA
        letI := K'.fintypeB
        let δ := (ε : ℝ) / (12 * (K'.protocol.totalBudget : ℝ))
        K'.protocol.bmTruncatedOracleComp δ T (Nat.ceil (48 * (K'.protocol.totalBudget : ℝ) ^ 2 /
          (ε : ℝ) ^ 2))
    have hadm : (romSeminormalKEPrimitive N Msg Key q_honest α).Admissible Q_max eve := by
      intro K' T
      let _ := K'.fintypeA
      let _ := K'.fintypeB
      have hQle : Nat.ceil (48 * (K'.protocol.totalBudget : ℝ) ^ 2 / (ε : ℝ) ^ 2) ≤ Q_max := by
        refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (by positivity))
        have hb : (K'.protocol.totalBudget : ℝ) ≤ (q_honest : ℝ) := Nat.cast_le.mpr K'.budget_le
        nlinarith [Nat.cast_nonneg (α := ℝ) K'.protocol.totalBudget]
      exact (K'.protocol.bmTruncatedOracleComp_isQueryBounded _ T _).mono hQle
    refine ⟨eve, hadm, ?_⟩
    have hEq : (romSeminormalKEPrimitive N Msg Key q_honest α).advantage () K eve =
        Game.succProbability (romKeyRecoveryGame K (eve K)) :=
      OraclePrimitive.oneSided_advantage () K eve
    have hrec := coe_succProbability_romKeyRecoveryGame K (eve K)
    rw [hEq, ← NNReal.coe_le_coe, hrec]
    let _ := K.fintypeA
    let _ := K.decEqA
    let _ := K.fintypeB
    have hbm := (K.protocol.barakMahmoody_seminormal_attack K.isSeminormal K.budget_pos
      (ε : ℝ) (NNReal.coe_pos.mpr hε0) (NNReal.coe_le_coe.mpr hε1)).2
    have hle : ε ≤ α := le_of_lt (tsub_pos_iff_lt.mp (lt_of_le_of_lt zero_le hlt))
    rw [NNReal.coe_sub hle]
    linarith [K.agree_ge, hbm]

/-! ### Private Checked Negative Attack and Non-Vacuity Witnesses -/

/-- Concrete 2-turn seminormal ROM key-agreement protocol over `Fin N → Fin (N * N)`: Alice
queries `0` and broadcasts `H(0) mod 2 == 0`, Bob queries `1 mod N` and broadcasts
`H(1 mod N) mod 2 == 0`, and both parties output the XOR of the two transcript bits. -/
private def publicTranscriptROMKA (N : ℕ) [NeZero N] :
    ROMKeyAgreement (Fin N) (Fin (N * N)) Bool Bool where
  rounds := 2
  speaker r := r.val == 1
  StateA := Unit
  StateB := Unit
  initA := ()
  initB := ()
  aliceStep _ _ _ := do
    let y ← ProbOracleComp.query (⟨0, NeZero.pos N⟩ : Fin N)
    pure (y.val % 2 == 0, ())
  bobStep _ _ _ := do
    let y ← ProbOracleComp.query (⟨1 % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N)
    pure (y.val % 2 == 0, ())
  aliceKey _ T := T.foldl xor false
  bobKey _ T := T.foldl xor false
  stepBound _ := 1
  aliceStep_bounded _ _ _ _ :=
    OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
  bobStep_bounded _ _ _ _ :=
    OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `publicTranscriptROMKA N` has exact honest agreement probability `1`. -/
private theorem publicTranscriptROMKA_agreementProb (N : ℕ) [NeZero N] :
    (publicTranscriptROMKA N).agreementProb = 1 := by
  let _ : Fintype (publicTranscriptROMKA N).StateA := inferInstanceAs (Fintype Unit)
  let _ : Fintype (publicTranscriptROMKA N).StateB := inferInstanceAs (Fintype Unit)
  rw [ROMKeyAgreement.agreementProb_eq_fullPrefixLaw_sum]
  trans ∑ x, ((publicTranscriptROMKA N).fullPrefixLaw (publicTranscriptROMKA N).rounds le_rfl
      x).toReal
  · refine Finset.sum_congr rfl fun ⟨_, T, vA, vB⟩ _ => ?_
    dsimp only
    have heq : (publicTranscriptROMKA N).aliceKey vA.lastState (List.ofFn T) =
        (publicTranscriptROMKA N).bobKey vB.lastState (List.ofFn T) := rfl
    rw [ite_eq_left heq, mul_one]
  · exact Probability.PMF.sum_toReal _

/-- Checked non-degenerate inhabitant of `FiniteSeminormalROMKA` with `totalBudget = 2`, `α = 1`. -/
private def publicTranscriptFiniteSeminormalROMKA (N : ℕ) [NeZero N] :
    FiniteSeminormalROMKA N Bool Bool 2 1 where
  protocol := publicTranscriptROMKA N
  fintypeA := inferInstanceAs (Fintype Unit)
  decEqA := inferInstanceAs (DecidableEq Unit)
  fintypeB := inferInstanceAs (Fintype Unit)
  isSeminormal _ := le_rfl
  budget_pos := by
    change 0 < ∑ _ : Fin 2, 1
    simp
  budget_le := by
    change (∑ _ : Fin 2, 1) ≤ 2
    simp
  agree_ge := by
    rw [publicTranscriptROMKA_agreementProb]
    norm_num

/-- **Negative Key-Recovery Attack Witness (`romKeyRecoveryGame`)**: the `0`-query eavesdropper
returning the empty cache breaks `publicTranscriptFiniteSeminormalROMKA N` with
`Game.succProbability = 1`. -/
private theorem publicTranscriptROMKA_broken_zero_queries (N : ℕ) [NeZero N] :
    (∀ T, ((fun _ : Fin (publicTranscriptROMKA N).rounds → Bool =>
      (pure (fun _ : Fin N => (none : Option (Fin (N * N)))) :
        ProbOracleComp (ROSpec (Fin N) (Fin (N * N)))
          (ROCache (Fin N) (Fin (N * N))))) T).IsQueryBounded 0) ∧
    Game.succProbability
      (romKeyRecoveryGame (publicTranscriptFiniteSeminormalROMKA N)
        (fun _ => pure (fun _ => none))) = 1 := by
  classical
  refine ⟨fun _ => OracleComp.IsCostBounded.pure _ 0, ?_⟩
  let _ := (publicTranscriptFiniteSeminormalROMKA N).fintypeA
  let _ := (publicTranscriptFiniteSeminormalROMKA N).decEqA
  let _ := (publicTranscriptFiniteSeminormalROMKA N).fintypeB
  let P := (publicTranscriptFiniteSeminormalROMKA N).protocol
  let emptyCache : ROCache (Fin N) (Fin (N * N)) := fun _ => none
  rw [← NNReal.coe_inj, NNReal.coe_one, coe_succProbability_romKeyRecoveryGame]
  trans ∑ x, (P.fullPrefixLaw P.rounds le_rfl x).toReal
  · refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    dsimp only
    rw [show (ProbComp.eval ((pure emptyCache : ProbOracleComp _ _).runLog
        fun q => pure (H q))).map Prod.fst = PMF.pure emptyCache by simp [ProbOracleComp.runLog],
      Finset.sum_eq_single emptyCache (fun _ _ hne => by simp [PMF.pure_apply, hne])
        (fun h => absurd (Finset.mem_univ _) h)]
    simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    by_cases h0 : P.fullPrefixLaw P.rounds le_rfl (H, T, vA, vB) = 0
    · simp [P, h0]
    · have hexec : P.execPrefix P.rounds le_rfl H (T, vA, vB) ≠ 0 := fun hz => h0 (by
        simp only [ROMKeyAgreement.fullPrefixLaw, PMF.bind_apply, PMF.map_apply, tsum_fintype,
          Prod.mk.injEq]
        exact Finset.sum_eq_zero fun H' _ => by
          by_cases hH : H' = H
          · subst hH
            simp [hz]
          · simp [Ne.symm hH])
      have hnt : P.execPrefix P.rounds le_rfl H (T, vA, vB) ≠ ⊤ := PMF.apply_ne_top _ _
      rw [P.execPrefix_apply] at hexec hnt
      have hag : roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog :=
        by_contra fun hnot => hexec (by simp [hnot])
      simp only [hag, and_self, ↓reduceIte, one_mul] at hexec hnt
      have hwA_pos : 0 < (P.partyRunWeight false P.rounds le_rfl T vA).toReal :=
        ENNReal.toReal_pos (left_ne_zero_of_mul hexec)
          (fun htop => hnt (by rw [htop, ENNReal.top_mul (right_ne_zero_of_mul hexec)]))
      have hmeas_pos : 0 < ((Cslib.RandomOracle.complete
          (Function.const (Fin N) (PMF.uniformOfFintype (Fin (N * N)))) emptyCache).toOuterMeasure
          {H' | roAgreesLog H' vA.allLog}).toReal := by
        let E : ROCache (Fin N) (Fin (N * N)) := fun x =>
          if x ∈ roLogQueries vA.allLog then some (H x) else none
        have hsub : {H' | roAgreesCache H' E} ⊆ {H' | roAgreesLog H' vA.allLog} :=
          fun H' hH' e he =>
            (hH' e.1 (H e.1) (by
              simp only [E, roLogQueries, List.mem_toFinset, List.mem_map]
              rw [ite_eq_left ⟨e, he, rfl⟩])).trans (hag.1 e he)
        have hpi : PMF.pi (Function.const (Fin N) (PMF.uniformOfFintype (Fin (N * N)))) =
            PMF.uniformOfFintype (Fin N → Fin (N * N)) := by
          ext H'
          simp [PMF.pi_apply, PMF.uniformOfFintype_apply, ENNReal.inv_pow]
        rw [Cslib.RandomOracle.complete_empty, hpi]
        exact (roAgreesCache_prob_toReal_pos E).trans_le (ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
          ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub))
      have hatot_pos : 0 < P.aliceIndepTotal emptyCache T :=
        lt_of_lt_of_le (mul_pos hwA_pos hmeas_pos) (Finset.single_le_sum
          (f := fun v' => P.partyIndepWeight false P.rounds le_rfl emptyCache T v')
          (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ vA))
      rw [show P.alicePosteriorKeyProb emptyCache T (P.bobKey vB.lastState (List.ofFn T)) = 1 by
        simp only [ROMKeyAgreement.alicePosteriorKeyProb, hatot_pos.ne', ↓reduceIte]
        rw [Finset.sum_congr rfl (fun v' _ => ite_eq_left
            (rfl : P.aliceKey v'.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)))]
        exact div_self hatot_pos.ne', mul_one]
  · exact Probability.PMF.sum_toReal _

/-- **Concrete Non-Vacuity Witness (ROM Key-Exchange RTV Bridge)**: at `N = 8192`, `q_honest = 2`,
`α = 1`, `ε = 1 / 4`, `Q_max = 3072`, `FiniteSeminormalROMKA 8192 Bool Bool 2 1` is inhabited
(and broken in `0` queries with `Game.succProbability = 1`) and `3074 / 8192 < 3 / 4 = α - ε`
fires `not_exists_relativizing_owf_to_seminormal_ke_rom` cleanly. -/
private example :
    Nonempty (FiniteSeminormalROMKA 8192 Bool Bool 2 1) ∧
    Game.succProbability
      (romKeyRecoveryGame (publicTranscriptFiniteSeminormalROMKA 8192)
        (fun _ => pure (fun _ => none))) = 1 ∧
    Nat.ceil (48 * ((2 : ℕ) : ℝ) ^ 2 / ((1 / 4 : ℝ≥0) : ℝ) ^ 2) = 3072 ∧
    ¬ RelativizingReduction (romOWFPrimitive 8192)
        (romSeminormalKEPrimitive 8192 Bool Bool 2 1) id (fun _ x => x) := by
  have hQ : Nat.ceil (48 * ((2 : ℕ) : ℝ) ^ 2 / ((1 / 4 : ℝ≥0) : ℝ) ^ 2) = 3072 := by
    norm_num
  have hle1 : (1 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  refine ⟨⟨publicTranscriptFiniteSeminormalROMKA 8192⟩,
    (publicTranscriptROMKA_broken_zero_queries 8192).2, hQ,
    not_exists_relativizing_owf_to_seminormal_ke_rom 8192 2 Bool Bool 1 (1 / 4)
      (by positivity) hle1 id (fun _ x => x) ?_⟩
  rw [hQ, ← NNReal.coe_lt_coe, NNReal.coe_sub hle1]
  norm_num

end Cslib.Crypto.BlackBoxSeparation
