/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.RomExtractDefs
import CslibFrontier.Crypto.Protocols.TreeSpecialSound.ExpectedRuns
import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Probability
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Constructive 1-Round `Q`-Query Classical-ROM Extractor: Expected Runs & Extraction Probability

Couples each named-query branch of `romTreeExtract1` to `detExtract` via
`bind_branchStep_eq_detExtract` and reuses `detExtract_expected_runs_ennreal_le`,
`le_detExtract_pi_succ_prob`, and `markov_truncation_half_loss` (step toward #12979), proving:

* Unconditional expected prover-execution bound `≤ 1 + Q * (k - 1)`
  (`romTreeExtract1_expected_runs_le`).
* `Q`-query Bellare–Neven tape extraction probability lower bound
  `romNamedAcceptProb - Q * (k - 1) / |H| ≤ Pr[Extracted]` (`romTreeExtract1_prob_ge`) and its
  worst-case Markov-truncated half-loss corollary (`romTreeExtract1_truncated_half_loss`).

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_expected_runs_le`:
  expected prover executions bounded by `1 + Q * (k - 1)`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_prob_ge`:
  `romNamedAcceptProb - Q * (k - 1) / |H| ≤ Pr[Extracted]`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_truncated_half_loss`:
  worst-case `maxRuns`-truncated half-loss bound `ε' / 2 ≤ Pr[Extracted ∧ cost ≤ maxRuns]`.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version of TCC 2022 (LNCS
  13747, pp. 113-142), Section 3 (printed/PDF pp. 16-21; Figure 2 and Lemma 2 on pp. 17-19, and
  Lemma 3 `P <= Q + 1` bound on pp. 20-21) and Section 4 (printed/PDF pp. 21-23; Figure 3 on p. 22,
  Lemma 4 1-round ROM extractor bounds on pp. 22-23, and Theorem 1 on p. 23).
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Section 3, Lemma 1 (General Forking Lemma, 10-page author PDF pp. 4-5;
  ACM CCS 2006 printed pp. 393-394).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ## 1. Expected Oracle Runs (`≤ 1 + Q * (k - 1)`) -/

private theorem le_detScan_cost {C : Type} {M : ℕ} (ω : C → Bool × Fin (M + 1)) :
    ∀ (need : ℕ) (cs : List C) (cost : ℕ), cost ≤ (detScan ω need cs cost).2
  | 0, _, _ => by simp only [detScan, le_rfl]
  | _ + 1, [], _ => by simp only [detScan, le_rfl]
  | need' + 1, c :: cs', cost => by
    simp only [detScan]
    split_ifs <;> exact (Nat.le_add_right _ _).trans (le_detScan_cost ω _ cs' _)

private theorem one_le_detExtract_cost {H : Type} [Fintype H] [Nonempty H]
    (k' : ℕ) (ω : H → Bool × Fin 2) (hCost1 : ∀ c, (ω c).2.val = 1)
    (π : Fin (Fintype.card H) ≃ H) : 1 ≤ (detExtract (k' + 1) ω π).2 := by
  simp only [detExtract, hCost1]
  split_ifs
  · exact le_detScan_cost ω k' _ 1
  · exact le_rfl

private theorem detExtract_extraCost_ennreal_le {H : Type} [Fintype H] [Nonempty H]
    [DecidableEq H] (k' : ℕ) (ω : H → Bool × Fin 2) (hCost1 : ∀ c, (ω c).2.val = 1) :
    (∑ π : Fin (Fintype.card H) ≃ H,
      (@PMF.uniformOfFintype (Fin (Fintype.card H) ≃ H) _
        ⟨(Fintype.equivFin H).symm⟩ π) * (((detExtract (k' + 1) ω π).2 - 1 : ℕ) : ℝ≥0∞)) ≤
      (k' : ℝ≥0∞) := by
  let hNon : Nonempty (Fin (Fintype.card H) ≃ H) := ⟨(Fintype.equivFin H).symm⟩
  let uPerm := @PMF.uniformOfFintype (Fin (Fintype.card H) ≃ H) _ hNon
  have hAdd : (∑ π, uPerm π * (((detExtract (k' + 1) ω π).2 - 1 : ℕ) : ℝ≥0∞)) + 1 =
      ∑ π, uPerm π * ((detExtract (k' + 1) ω π).2 : ℝ≥0∞) := by
    rw [← (tsum_fintype _).symm.trans uPerm.tsum_coe, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← mul_add_one, ← Nat.cast_add_one,
      Nat.sub_add_cancel (one_le_detExtract_cost k' ω hCost1 π)]
  have hLe := detExtract_expected_runs_ennreal_le (k' + 1) ω
  simp only [hCost1, Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), Nat.cast_add] at hLe
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp (hAdd.trans_le hLe)

private theorem branchStep_extraCost_le {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) :
    (∑' x : Bool × ℕ, ((PMF.uniformOfFintype (Fin Q → H)).bind
      (branchStep default Q k' P accept s j) x) * ((x.2 - 1 : ℕ) : ℝ≥0∞)) ≤ (k' : ℝ≥0∞) := by
  classical
  rw [bind_branchStep_eq_detExtract, tsum_bind_mul]
  refine tsum_mul_le_of_support _ fun b _ => ?_
  rw [tsum_bind_mul]
  refine tsum_mul_le_of_support _ fun ω hω => ?_
  rw [tsum_map_mul, tsum_fintype]
  refine detExtract_extraCost_ennreal_le k' ω fun c => ?_
  have hc := (mem_support_pi_iff _ _).mp hω c
  rw [PMF.mem_support_map_iff] at hc
  obtain ⟨⟨_, _⟩, hMem, hEq⟩ := hc
  rw [← hEq, summary, romSub_cost_eq_one hMem]
  rfl

private theorem romTreeExtract1_succ_extra_step {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (ans : Fin Q → H) :
    (∑' out : Option (RomExtractedWitness Query H S β Q (k' + 1)) × ℕ,
      (match namedAccept default Q P accept s ans with
      | none => PMF.pure (none, 1)
      | some (j, q, b₀) => romScanTail default Q k' P accept s j q ans b₀) out *
        ((out.2 - 1 : ℕ) : ℝ≥0∞)) =
      ∑ j : Fin Q, ∑' x : Bool × ℕ,
        branchStep default Q k' P accept s j ans x * ((x.2 - 1 : ℕ) : ℝ≥0∞) := by
  cases hN : namedAccept default Q P accept s ans with
  | none =>
    simp only [branchStep, hN, tsum_pure_mul, Nat.sub_self, Nat.cast_zero, Finset.sum_const_zero]
  | some jqb =>
    rcases jqb with ⟨j', q, b₀⟩
    simp only [branchStep, hN]
    rw [Finset.sum_eq_single j']
    · simp only [↓reduceIte, tsum_map_mul]
    · intro j _ hne
      simp only [hne.symm, ↓reduceIte, tsum_pure_mul, Nat.sub_self, Nat.cast_zero]
    · intro hAbs
      exact absurd (Finset.mem_univ j') hAbs

private theorem romTreeExtract1_succ_extra_le {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) :
    (∑' out : Option (RomExtractedWitness Query H S β Q (k' + 1)) × ℕ,
      (romTreeExtract1 default Q (k' + 1) first P accept out) * ((out.2 - 1 : ℕ) : ℝ≥0∞)) ≤
      (Q : ℝ≥0∞) * (k' : ℝ≥0∞) := by
  let uAns := PMF.uniformOfFintype (Fin Q → H)
  have hUnfold : (∑' out : Option (RomExtractedWitness Query H S β Q (k' + 1)) × ℕ,
        (romTreeExtract1 default Q (k' + 1) first P accept out) * ((out.2 - 1 : ℕ) : ℝ≥0∞)) =
      ∑' s : S, first s * ∑' ans : Fin Q → H, uAns ans *
        (∑' out : Option (RomExtractedWitness Query H S β Q (k' + 1)) × ℕ,
          (match namedAccept default Q P accept s ans with
          | none => PMF.pure (none, 1)
          | some (j, q, b₀) => romScanTail default Q k' P accept s j q ans b₀) out *
            ((out.2 - 1 : ℕ) : ℝ≥0∞)) := by
    dsimp only [romTreeExtract1]
    simp only [monad_bind_eq_bind, tsum_bind_mul]
    rfl
  rw [hUnfold]
  refine tsum_mul_le_of_support first fun s _ => ?_
  simp_rw [romTreeExtract1_succ_extra_step default Q k' P accept s, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ j : Fin Q, ∑ ans : Fin Q → H, uAns ans * ∑' x : Bool × ℕ,
          branchStep default Q k' P accept s j ans x * ((x.2 - 1 : ℕ) : ℝ≥0∞)
      = ∑ j : Fin Q, ∑' x : Bool × ℕ,
          (uAns.bind (branchStep default Q k' P accept s j)) x * ((x.2 - 1 : ℕ) : ℝ≥0∞) :=
        Finset.sum_congr rfl fun j _ =>
          (tsum_fintype _).symm.trans (tsum_bind_mul uAns
            (branchStep default Q k' P accept s j) fun x => ((x.2 - 1 : ℕ) : ℝ≥0∞)).symm
    _ ≤ ∑ _ : Fin Q, (k' : ℝ≥0∞) :=
        Finset.sum_le_sum fun j _ => branchStep_extraCost_le default Q k' P accept s j
    _ = (Q : ℝ≥0∞) * (k' : ℝ≥0∞) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Unconditional expected-run bound for 1-round `Q`-query classical-ROM extraction**:
the expected number of oracle executions made by `romTreeExtract1` is at most
`1 + Q * (k - 1)`. -/
theorem romTreeExtract1_expected_runs_le {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) :
    ∑' out : Option (RomExtractedWitness Query H S β Q k) × ℕ,
      (romTreeExtract1 default Q k first P accept out).toReal * (out.2 : ℝ) ≤
        1 + (Q : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  cases k with
  | zero =>
    simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, add_zero]
    exact tsum_toReal_mul_le_of_support _
      (summable_romTreeExtract1_runs default Q 0 first P accept) fun out h => by
        exact_mod_cast (romTreeExtract1_zero_cost_eq_one h).le
  | succ k' =>
    let q := romTreeExtract1 default Q (k' + 1) first P accept
    have hSummExtra : Summable fun out => (q out).toReal * ((out.2 - 1 : ℕ) : ℝ) :=
      (summable_romTreeExtract1_runs default Q (k' + 1) first P accept).of_nonneg_of_le
        (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) fun out =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le out.2 1) ENNReal.toReal_nonneg
    have hSplit : (∑' out, (q out).toReal * (out.2 : ℝ)) =
        1 + ∑' out, (q out).toReal * ((out.2 - 1 : ℕ) : ℝ) := by
      have hTerm (out : Option (RomExtractedWitness Query H S β Q (k' + 1)) × ℕ) :
          (q out).toReal * (out.2 : ℝ) =
            (q out).toReal * 1 + (q out).toReal * ((out.2 - 1 : ℕ) : ℝ) := by
        by_cases hMem : out ∈ q.support
        · have hNat : (out.2 : ℝ) = 1 + ((out.2 - 1 : ℕ) : ℝ) := by
            exact_mod_cast (Nat.add_sub_of_le (romTreeExtract1_cost_le hMem).1).symm
          rw [hNat, mul_add]
        · rw [(q.apply_eq_zero_iff out).mpr hMem, ENNReal.toReal_zero, zero_mul, zero_mul,
            zero_mul, add_zero]
      rw [tsum_congr hTerm, ((summable_toReal q).mul_right 1).tsum_add hSummExtra]
      simp only [mul_one, tsum_toReal]
    have hExtraLe : (∑' out, (q out).toReal * ((out.2 - 1 : ℕ) : ℝ)) ≤ (Q : ℝ) * (k' : ℝ) := by
      have hOf : ENNReal.ofReal (∑' out, (q out).toReal * ((out.2 - 1 : ℕ) : ℝ)) ≤
          ENNReal.ofReal ((Q : ℝ) * (k' : ℝ)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hSummExtra,
          ENNReal.ofReal_mul (Nat.cast_nonneg Q), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        refine (le_of_eq (tsum_congr fun out => ?_)).trans
          (romTreeExtract1_succ_extra_le default Q k' first P accept)
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp
        hOf
    rw [hSplit, Nat.add_sub_cancel]
    linarith

/-! ## 2. Classical-ROM Extraction Probability Lower Bound -/

private theorem romNamedAccept_split {Query H S β : Type} [Fintype H] [Nonempty H]
    (default : H) (Q : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) :
    ((PMF.uniformOfFintype (Fin Q → H)).map (fun ans =>
      (namedAccept default Q P accept s ans).isSome) true).toReal =
      ∑ j : Fin Q, ((PMF.uniformOfFintype (Fin Q → H)).map (fun ans =>
        decide ((namedAccept default Q P accept s ans).map Prod.fst = some j)) true).toReal := by
  simp_rw [map_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ans _ => ?_
  cases hN : namedAccept default Q P accept s ans with
  | none =>
    simp only [Option.isSome_none, Bool.true_eq_false, ↓reduceIte, Option.map_none,
      reduceCtorEq, decide_false, Finset.sum_const_zero]
  | some jqb =>
    rcases jqb with ⟨j', _, _⟩
    simp only [Option.isSome_some, ↓reduceIte, Option.map_some, Option.some.injEq]
    symm
    rw [Finset.sum_eq_single j']
    · simp only [decide_true, ↓reduceIte]
    · intro j _ hne
      simp only [hne.symm, decide_false, Bool.true_eq_false, ↓reduceIte]
    · intro hAbs
      exact absurd (Finset.mem_univ j') hAbs

private theorem romTreeExtract1_body_succ_sum {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) :
    (((PMF.uniformOfFintype (Fin Q → H)).bind fun ans =>
        match namedAccept default Q P accept s ans with
        | none => PMF.pure (none, 1)
        | some (j, q, b₀) => romScanTail default Q k' P accept s j q ans b₀).map
      (fun x => x.1.isSome) true).toReal =
      ∑ j : Fin Q, (((PMF.uniformOfFintype (Fin Q → H)).bind
        (branchStep default Q k' P accept s j)).map Prod.fst true).toReal := by
  simp_rw [PMF.map_bind, bind_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ans _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  cases hN : namedAccept default Q P accept s ans with
  | none =>
    simp only [branchStep, hN, PMF.pure_map, Option.isSome_none, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, Finset.sum_const_zero]
  | some jqb =>
    rcases jqb with ⟨j', q, b₀⟩
    simp only [branchStep, hN]
    symm
    rw [Finset.sum_eq_single j']
    · simp only [↓reduceIte, PMF.map_comp, Function.comp_def]
    · intro j _ hne
      simp only [hne.symm, ↓reduceIte, PMF.pure_map, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, ENNReal.toReal_zero]
    · intro hAbs
      exact absurd (Finset.mem_univ j') hAbs

private theorem pSub_map_fst {Query H S β : Type} [Fintype H] [Nonempty H]
    (default : H) (Q : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (b : Fin Q → H) (c : H) :
    ((romSub default Q P accept s j b c).map (summary 1)).map Prod.fst =
      (PMF.uniformOfFintype (Fin Q → H)).map fun r =>
        decide ((namedAccept default Q P accept s (Forking.glue j b c r)).map Prod.fst =
          some j) := by
  simp only [romSub, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun r => ?_)
  dsimp only [Function.comp_def, summary]
  cases hN : namedAccept default Q P accept s (Forking.glue j b c r) with
  | none => simp only [Option.map_none, Option.isSome_none, reduceCtorEq, decide_false]
  | some jqb =>
    rcases jqb with ⟨j', _, _⟩
    by_cases hj : j' = j <;> simp only [hj, ↓reduceIte, Option.isSome_some, Option.isSome_none,
      Option.map_some, Option.some.injEq, decide_true, decide_false]

private theorem le_branchStep_succ_prob {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (hk : k' + 1 ≤ Fintype.card H)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) :
    ((PMF.uniformOfFintype (Fin Q → H)).map (fun ans =>
        decide ((namedAccept default Q P accept s ans).map Prod.fst = some j)) true).toReal -
      (k' : ℝ) / Fintype.card H ≤
      (((PMF.uniformOfFintype (Fin Q → H)).bind
        (branchStep default Q k' P accept s j)).map Prod.fst true).toReal := by
  classical
  let uB := PMF.uniformOfFintype (Fin Q → H)
  let pSubFn (b : Fin Q → H) (c : H) := (romSub default Q P accept s j b c).map (summary 1)
  let ind (ans : Fin Q → H) :=
    decide ((namedAccept default Q P accept s ans).map Prod.fst = some j)
  have hNpos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hkLtN : (k' : ℝ) < Fintype.card H := by
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hk
  have hRPos : 0 < 1 - (k' : ℝ) / Fintype.card H := sub_pos.mpr ((div_lt_one hNpos).mpr hkLtN)
  have hRLe : 1 - (k' : ℝ) / Fintype.card H ≤ 1 := sub_le_self 1 (by positivity)
  have hAvgEps : (𝔼 b : Fin Q → H, 𝔼 c : H, ((pSubFn b c).map Prod.fst true).toReal) =
      (uB.map ind true).toReal := by
    simp_rw [pSubFn, pSub_map_fst, ← toReal_uniformOfFintype_bind_apply]
    have hGlue : (uB.bind fun b => (PMF.uniformOfFintype H).bind fun c =>
          uB.map fun r => ind (Forking.glue j b c r)) = uB.map ind := by
      have hL : (uB.bind fun b => (PMF.uniformOfFintype H).bind fun c =>
            uB.map fun r => ind (Forking.glue j b c r)) =
          uB.bind fun b => (PMF.uniformOfFintype H).bind fun c =>
            uB.bind fun r => PMF.pure (ind (Forking.glue j b c r)) :=
        congrArg (PMF.bind uB) (funext fun b =>
          congrArg (PMF.bind (PMF.uniformOfFintype H)) (funext fun c =>
            (PMF.bind_pure_comp (fun r => ind (Forking.glue j b c r)) uB).symm))
      exact hL.trans ((Forking.bind_glue j fun ans => PMF.pure (ind ans)).trans
        (PMF.bind_pure_comp ind uB))
    rw [hGlue]
  have hDivLe : ((uB.map ind true).toReal - (k' : ℝ) / Fintype.card H) /
        (1 - (k' : ℝ) / Fintype.card H) ≤
      ((uB.bind (branchStep default Q k' P accept s j)).map Prod.fst true).toReal := by
    rw [bind_branchStep_eq_detExtract, PMF.map_bind, toReal_uniformOfFintype_bind_apply, ← hAvgEps]
    calc ((𝔼 b : Fin Q → H, 𝔼 c : H, ((pSubFn b c).map Prod.fst true).toReal) -
            (k' : ℝ) / Fintype.card H) / (1 - (k' : ℝ) / Fintype.card H)
        = 𝔼 b : Fin Q → H, ((𝔼 c : H, ((pSubFn b c).map Prod.fst true).toReal) -
            (k' : ℝ) / Fintype.card H) / (1 - (k' : ℝ) / Fintype.card H) := by
          let g (b : Fin Q → H) := 𝔼 c : H, ((pSubFn b c).map Prod.fst true).toReal
          change ((𝔼 b, g b) - (k' : ℝ) / Fintype.card H) / (1 - (k' : ℝ) / Fintype.card H) =
            𝔼 b, (g b - (k' : ℝ) / Fintype.card H) / (1 - (k' : ℝ) / Fintype.card H)
          have hM : (Fintype.card (Fin Q → H) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [sub_div, sub_div, sub_div, div_div, div_div, div_div,
            mul_comm (1 - (k' : ℝ) / Fintype.card H)]
          congr 1
          rw [div_div, div_div, mul_comm (1 - _), mul_left_comm, mul_div_mul_left _ _ hM]
      _ ≤ _ := Finset.expect_le_expect fun b _ => le_detExtract_pi_succ_prob hk (pSubFn b)
  by_cases hPos : 0 ≤ (uB.map ind true).toReal - (k' : ℝ) / Fintype.card H
  · exact ((le_div_iff₀ hRPos).mpr (by nlinarith)).trans hDivLe
  · exact (le_of_not_ge hPos).trans ENNReal.toReal_nonneg

private theorem le_romTreeExtract1_point_s {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (hk : k' + 1 ≤ Fintype.card H)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) :
    ((PMF.uniformOfFintype (Fin Q → H)).map
      (fun ans => (namedAccept default Q P accept s ans).isSome) true).toReal -
      (Q : ℝ) * (k' : ℝ) / Fintype.card H ≤
      (((PMF.uniformOfFintype (Fin Q → H)).bind fun ans =>
        match namedAccept default Q P accept s ans with
        | none => PMF.pure (none, 1)
        | some (j, q, b₀) => romScanTail default Q k' P accept s j q ans b₀).map
        (fun x => x.1.isSome) true).toReal := by
  rw [romNamedAccept_split, romTreeExtract1_body_succ_sum]
  calc (∑ j : Fin Q, ((PMF.uniformOfFintype (Fin Q → H)).map (fun ans =>
          decide ((namedAccept default Q P accept s ans).map Prod.fst = some j))
          true).toReal) - (Q : ℝ) * (k' : ℝ) / Fintype.card H
      = ∑ j : Fin Q, (((PMF.uniformOfFintype (Fin Q → H)).map (fun ans =>
          decide ((namedAccept default Q P accept s ans).map Prod.fst = some j))
          true).toReal - (k' : ℝ) / Fintype.card H) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_div_assoc']
    _ ≤ ∑ j : Fin Q, (((PMF.uniformOfFintype (Fin Q → H)).bind
          (branchStep default Q k' P accept s j)).map Prod.fst true).toReal :=
        Finset.sum_le_sum fun j _ => le_branchStep_succ_prob default Q k' hk P accept s j

private theorem le_romTreeExtract1_prob_bounded {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (hk : k' + 1 ≤ Fintype.card H) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) :
    romNamedAcceptProb default Q first P accept -
      (Q : ℝ) * (k' : ℝ) / Fintype.card H ≤
      ((romTreeExtract1 default Q (k' + 1) first P accept).map
        (fun x => x.1.isSome) true).toReal := by
  let fAcc (s : S) : ℝ := ((PMF.uniformOfFintype (Fin Q → H)).map
    (fun ans => (namedAccept default Q P accept s ans).isSome) true).toReal
  let fRHS (s : S) : ℝ := (((PMF.uniformOfFintype (Fin Q → H)).bind fun ans =>
    match namedAccept default Q P accept s ans with
    | none => PMF.pure (none, 1)
    | some (j, q, b₀) => romScanTail default Q k' P accept s j q ans b₀).map
      (fun x => x.1.isSome) true).toReal
  have hSummAcc : Summable fun s => (first s).toReal * fAcc s :=
    summable_toReal_mul_of_abs_le first fAcc (C := 1) fun s _ => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact toReal_apply_le_one _ _
  have hSummRHS : Summable fun s => (first s).toReal * fRHS s :=
    summable_toReal_mul_of_abs_le first fRHS (C := 1) fun s _ => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact toReal_apply_le_one _ _
  have hAccEq : romNamedAcceptProb default Q first P accept = ∑' s, (first s).toReal * fAcc s :=
    bind_apply_toReal_tsum first _ true
  have hRHSEq : ((romTreeExtract1 default Q (k' + 1) first P accept).map
        (fun x => x.1.isSome) true).toReal = ∑' s, (first s).toReal * fRHS s := by
    have hMap : (romTreeExtract1 default Q (k' + 1) first P accept).map (fun x => x.1.isSome) =
        first.bind fun s => ((PMF.uniformOfFintype (Fin Q → H)).bind fun ans =>
          match namedAccept default Q P accept s ans with
          | none => PMF.pure (none, 1)
          | some (j, q, b₀) => romScanTail default Q k' P accept s j q ans b₀).map
          fun x => x.1.isSome := by
      dsimp only [romTreeExtract1]
      simp only [monad_bind_eq_bind]
      rw [PMF.map_bind]
      rfl
    rw [hMap]
    exact bind_apply_toReal_tsum first _ true
  rw [hAccEq, hRHSEq, sub_le_iff_le_add', ← one_mul (∑' s, (first s).toReal * fRHS s)]
  exact tsum_toReal_mul_le_affine_of_support first hSummAcc hSummRHS fun s _ => by
    rw [one_mul, ← sub_le_iff_le_add']
    exact le_romTreeExtract1_point_s default Q k' hk P accept s

/-- **1-round classical-ROM extraction probability bound**: for any `Q`-query oracle program `P`,
`romTreeExtract1` succeeds with probability at least `romNamedAcceptProb - Q * (k - 1) / |H|`. -/
theorem romTreeExtract1_prob_ge {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) :
    romNamedAcceptProb default Q first P accept -
      (Q : ℝ) * ((k - 1 : ℕ) : ℝ) / Fintype.card H ≤
      ((romTreeExtract1 default Q k first P accept).map (fun x => x.1.isSome) true).toReal := by
  cases k with
  | zero =>
    have hEq : (romTreeExtract1 default Q 0 first P accept).map (fun x => x.1.isSome) =
        first.bind fun s => (PMF.uniformOfFintype (Fin Q → H)).map fun ans =>
          (namedAccept default Q P accept s ans).isSome := by
      simp only [romTreeExtract1, monad_bind_eq_bind, PMF.map_bind]
      refine congrArg (PMF.bind first) (funext fun s => ?_)
      rw [← PMF.bind_pure_comp]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin Q → H))) (funext fun ans => ?_)
      cases hN : namedAccept default Q P accept s ans <;>
        simp only [hN, PMF.pure_map, Option.isSome_none, Option.isSome_some, Function.comp_def]
    simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, zero_div, sub_zero, romNamedAcceptProb, hEq,
      le_refl]
  | succ k' =>
    rw [Nat.add_sub_cancel]
    by_cases hk : k' + 1 ≤ Fintype.card H
    · exact le_romTreeExtract1_prob_bounded default Q k' hk first P accept
    · rcases Nat.eq_zero_or_pos Q with rfl | hQ1
      · have hNone (s : S) (ans : Fin 0 → H) : namedAccept default 0 P accept s ans = none := by
          dsimp only [namedAccept]
          split
          · rfl
          · next j _ => exact Fin.elim0 j
        have hAcc0 : romNamedAcceptProb default 0 first P accept = 0 := by
          dsimp only [romNamedAcceptProb]
          have hMap : (first.bind fun s => (PMF.uniformOfFintype (Fin 0 → H)).map fun ans =>
              (namedAccept default 0 P accept s ans).isSome) = PMF.pure false := by
            trans first.bind fun _ => PMF.pure false
            · refine congrArg (PMF.bind first) (funext fun s => ?_)
              have hC : (fun ans : Fin 0 → H => (namedAccept default 0 P accept s ans).isSome) =
                  Function.const _ false := funext fun ans => by rw [hNone s ans]; rfl
              rw [hC, PMF.map_const]
            · exact PMF.bind_const _ _
          rw [hMap, PMF.pure_apply_of_ne false true (by decide), ENNReal.toReal_zero]
        simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero, hAcc0]
        exact ENNReal.toReal_nonneg
      · have hGe1 : (1 : ℝ) ≤ (Q : ℝ) * (k' : ℝ) / Fintype.card H :=
          (one_le_div (Nat.cast_pos.mpr Fintype.card_pos)).mpr <| by
            exact_mod_cast (Nat.le_of_lt_succ (Nat.lt_of_not_ge hk)).trans
              (Nat.le_mul_of_pos_left k' hQ1)
        have hAccLe : romNamedAcceptProb default Q first P accept ≤ 1 := toReal_apply_le_one _ _
        exact le_trans (by linarith) ENNReal.toReal_nonneg

/-- **Worst-case Markov-truncated 1-round classical-ROM extraction half-loss corollary**: choosing
`maxRuns ≥ 2 * (1 + Q * (k - 1)) / ε'` (with `0 < ε' ≤ romNamedAcceptProb - Q * (k - 1) / |H|`)
yields worst-case truncated extraction probability at least `ε' / 2`. -/
theorem romTreeExtract1_truncated_half_loss {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool)
    {ε' : ℝ} (hε0 : 0 < ε')
    (hε : ε' ≤ romNamedAcceptProb default Q first P accept -
      (Q : ℝ) * ((k - 1 : ℕ) : ℝ) / Fintype.card H)
    {maxRuns : ℕ}
    (hcap : 2 * (1 + (Q : ℝ) * ((k - 1 : ℕ) : ℝ)) / ε' ≤ maxRuns) :
    ε' / 2 ≤ ((romTreeExtract1 default Q k first P accept).toOuterMeasure
      {out | out.1.isSome = true ∧ out.2 ≤ maxRuns}).toReal := by
  let q := romTreeExtract1 default Q k first P accept
  have hMap : (q.map fun x => x.1.isSome) true = q.toOuterMeasure {out | out.1.isSome = true} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  exact markov_truncation_half_loss q {out | out.1.isSome = true}
    (summable_romTreeExtract1_runs default Q k first P accept) hε0
    (hMap ▸ hε.trans (romTreeExtract1_prob_ge default Q k first P accept))
    (romTreeExtract1_expected_runs_le default Q k first P accept) hcap

-- Concrete non-vacuous 1-round `Q = 1`, `k = 2` witness over `H = Fin 3`:
-- `P` makes one query `()` and names index `0`, and `accept` accepts `{0, 1}` and rejects `2`.
-- Thus `romNamedAcceptProb = 2 / 3`, so `E[runs] ≤ 2`, `1 / 3 ≤ Pr[Extracted]`, and truncating at
-- `maxRuns = 12` preserves `1 / 6 ≤ Pr[Extracted ∧ cost ≤ 12]`.
private example :
    let P : Unit → OracleComp (fun _ : Unit => Fin 3) (Option ℕ × Fin 3) :=
      fun _ => OracleComp.query () >>= fun h => pure (some 0, h)
    let accept : Unit → Unit → Fin 3 → Fin 3 → Bool := fun _ _ h b => decide (h ≠ 2 ∧ b = h)
    romNamedAcceptProb (0 : Fin 3) 1 (PMF.pure ()) P accept = 2 / 3 ∧
      (∑' out, (romTreeExtract1 (0 : Fin 3) 1 2 (PMF.pure ()) P accept out).toReal *
        (out.2 : ℝ) ≤ 2) ∧
      (1 / 3 : ℝ) ≤ ((romTreeExtract1 (0 : Fin 3) 1 2 (PMF.pure ()) P accept).map
        (fun x => x.1.isSome) true).toReal ∧
      (1 / 6 : ℝ) ≤ ((romTreeExtract1 (0 : Fin 3) 1 2 (PMF.pure ()) P accept).toOuterMeasure
        {out | out.1.isSome = true ∧ out.2 ≤ 12}).toReal := by
  intro P accept
  have hAcc (ans : Fin 1 → Fin 3) :
      (namedAccept (0 : Fin 3) 1 P accept () ans).isSome = decide (ans 0 ≠ 2) := by
    have hEq : ans = fun _ => ans 0 := funext fun j => congrArg ans (Subsingleton.elim j 0)
    rw [hEq]
    generalize ans 0 = c
    fin_cases c <;>
      simp only [namedAccept, romRunTrace, P, accept, OracleComp.runWithAnswers_query_bind,
        OracleComp.runWithAnswers_pure, List.ofFn_succ, List.ofFn_zero, OracleComp.validIndex] <;>
      decide
  have hProb : romNamedAcceptProb (0 : Fin 3) 1 (PMF.pure ()) P accept = 2 / 3 := by
    simp only [romNamedAcceptProb, PMF.pure_bind, hAcc, toReal_uniformOfFintype_map_apply_true,
      Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    have hCard : (Finset.univ.filter fun ans : Fin 1 → Fin 3 => decide (ans 0 ≠ 2) = true).card =
        2 := by decide
    rw [hCard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  refine ⟨hProb, ?_, ?_, ?_⟩
  · have hExp := romTreeExtract1_expected_runs_le (0 : Fin 3) 1 2 (PMF.pure ()) P accept
    norm_num at hExp
    exact hExp
  · have hGe := romTreeExtract1_prob_ge (0 : Fin 3) 1 2 (PMF.pure ()) P accept
    rw [hProb, Fintype.card_fin] at hGe
    linarith [show (1 : ℝ) * (((2 - 1 : ℕ) : ℝ)) / (3 : ℕ) = 1 / 3 by norm_num]
  · have hHalf := romTreeExtract1_truncated_half_loss (0 : Fin 3) 1 2 (PMF.pure ()) P accept
      (ε' := 1 / 3) (by norm_num) (by rw [hProb, Fintype.card_fin]; norm_num)
      (maxRuns := 12) (by norm_num)
    linarith

end Cslib.Crypto.Protocols.TreeSpecialSound
