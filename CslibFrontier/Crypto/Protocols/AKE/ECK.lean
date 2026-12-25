/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.ECK.Defs
import CslibFrontier.Crypto.Protocols.AKE.ECK.Lazy
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Single-session-pair extended Canetti–Krawczyk (eCK) security proof for `splitDH`

Re-exports the single-session-pair active eCK security game (without `SessionKeyReveal`),
`splitDH` protocol, and `splitDH_correct` from `CslibFrontier.Crypto.Protocols.AKE.ECK.Defs`,
defines the 4-slot DDH reduction `splitDHToDDH` with its PPT certificate `isPPT_splitDHToDDH`,
and proves the concrete advantage bound `advantage_eckRealGame_splitDH_le` and asymptotic security
theorem `singleSessionECKSecure_splitDH` from `F.toPrimeOrderGroupFamily.DDH setup`.

Mathematical background context: B. LaMacchia, K. Lauter, and A. Mityagin, *Stronger Security of
Authenticated Key Exchange*, ProvSec 2007; compare [BonehShoup2023], §21.9, pp. 885–888.

## Main definitions

* `Cslib.Crypto.Protocols.AKE.splitDHToDDH`: 4-slot DDH distinguisher family parameterized by
  static-corruption pattern `slot : Fin 4`.

## Main results

* `Cslib.Crypto.Protocols.AKE.isPPT_splitDHToDDH`: uniform strict PPT efficiency certificate for
  each slot distinguisher `splitDHToDDH F slot adversary`.
* `Cslib.Crypto.Protocols.AKE.advantage_eckRealGame_splitDH_le`: concrete single-session-pair eCK
  advantage bound `≤ ∑ slot : Fin 4, Adv_DDH(splitDHToDDH F slot adversary) + 16 / 2 ^ n`.
* `Cslib.Crypto.Protocols.AKE.singleSessionECKSecure_splitDH`: asymptotic
  `SingleSessionECKSecure` (single-session-pair, no `SessionKeyReveal`, one-sided share matching)
  of `splitDH F` from `F.toPrimeOrderGroupFamily.DDH setup`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411) and
  Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 4-slot DDH reduction (`splitDHToDDH`) and PPT certificate -/

/-- **4-slot DDH distinguisher for `splitDH`**: samples the 6 non-embedded exponents via
`F.sampleNonzeroExp`, falls back to fresh nonzero draws if the DDH challenge hits the identity
element, runs `adversary` against the internal 4-slot simulator, and accepts when the adversary
outputs `true` on a non-aborted, tested, `eckFreshBool` execution landing in `slot`. -/
noncomputable def splitDHToDDH (F : DecodablePrimeOrderGroupFamily) (slot : Fin 4)
    (adversary : ECKAdversary) : F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  fun n d u v w => do
    let Fp := F.toPrimeOrderGroupFamily
    let e0 ← Fp.sampleNonzeroExp n d
    let e1 ← Fp.sampleNonzeroExp n d
    let e2 ← Fp.sampleNonzeroExp n d
    let e3 ← Fp.sampleNonzeroExp n d
    let e4 ← Fp.sampleNonzeroExp n d
    let e5 ← Fp.sampleNonzeroExp n d
    let u' ← Fp.sampleNonzeroExp n d
    let v' ← Fp.sampleNonzeroExp n d
    let δ ← Fp.sampleNonzeroExp n d
    let zWord := F.encode d 0
    let g := F.encode d (F.generator d)
    let uWord0 := F.encode d u
    let vWord0 := F.encode d v
    let wWord0 := F.encode d w
    let isZero := (uWord0 == zWord) || (vWord0 == zWord)
    let uWord := if isZero then F.smul (d, u', g) else uWord0
    let vWord := if isZero then F.smul (d, v', g) else vWord0
    let uvWord := F.smul (d, u', F.smul (d, v', g))
    let wWord :=
      if isZero then
        if wWord0 == zWord then uvWord
        else F.add (d, uvWord, F.smul (d, δ, g))
      else wWord0
    let ctx : ECKSimCtx Fp := ⟨n, d, slot, uWord, vWord, wWord, e0, e1, e2, e3, e4, e5⟩
    let out ← eckSimRun F adversary ctx
    pure (out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
      (eckSlot out.2.st == slot))

/-- `splitDHToDDH` is uniform strict PPT whenever `adversary` is oracle-PPT. -/
theorem isPPT_splitDHToDDH (F : DecodablePrimeOrderGroupFamily) (slot : Fin 4)
    (adversary : ECKAdversary) (hadv : IsOraclePPT encBool adversary) :
    (splitDHToDDH F slot adversary).IsPPT := by
  let Fp := F.toPrimeOrderGroupFamily
  have _ : IsPPTOn (encProd encUnary Fp.encDesc) encNat fun p => Fp.sampleNonzeroExp p.1 p.2 :=
    Fp.isPPTOn_sampleNonzeroExp (ComputableInPolyTime.fst encUnary Fp.encDesc)
      (ComputableInPolyTime.snd encUnary Fp.encDesc)
  have _ := isPPTOn_eckSimRun F adversary hadv
  have _ : ComputableInPolyTime eckFreshBool encECKState encBool := by
    realize_ppt [eckFreshBool]
  have _ : ComputableInPolyTime (fun s : ECKState => eckSlot s == slot) encECKState encBool := by
    realize_ppt [eckSlot]
  have _ := Fp.encDDHInput_secParam_polyTime .id'
  have _ := Fp.encDDHInput_groupParameters_polyTime .id'
  have _ := Fp.encDDHInput_leftPublic_polyTime .id'
  have _ := Fp.encDDHInput_rightPublic_polyTime .id'
  have _ := Fp.encDDHInput_candidateShared_polyTime .id'
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT splitDHToDDH
  realize_ppt

/-! ### Concrete advantage bound and asymptotic single-session-pair eCK security -/

/-- **Concrete active single-session-pair eCK security bound for `splitDH`** (without
`SessionKeyReveal`, under `eckFreshBool`): the distinguishing advantage of any adversary is
bounded by the sum of the four slot DDH advantages of `splitDHToDDH F slot adversary` plus
`16 / 2 ^ n` exponent-sampling error. -/
theorem advantage_eckRealGame_splitDH_le (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (adversary : ECKAdversary) (n : ℕ) :
    Game.advantage
        (eckRealGame F.toPrimeOrderGroupFamily (splitDH F) setup adversary n)
        (eckIdealGame F.toPrimeOrderGroupFamily (splitDH F) setup adversary n) ≤
      ∑ slot : Fin 4,
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame setup (splitDHToDDH F slot adversary) n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup (splitDHToDDH F slot adversary) n) +
      16 / (2 : ℝ≥0) ^ n := by
  let Fp := F.toPrimeOrderGroupFamily
  let runAll (ideal : Bool) : PMF (Bool × ECKState) := (setup n).bind fun d =>
    (ProbComp.eval ((splitDH F).staticKeyGen n d)).bind fun (pkA, skA) =>
      (ProbComp.eval ((splitDH F).staticKeyGen n d)).bind fun (pkB, skB) =>
        ProbOracleComp.runWith (eckChallenger Fp (splitDH F) n d pkA skA pkB skB ideal)
          (adversary n []) {}
  let slotGame (ideal : Bool) (slot : Fin 4) : Game := (runAll ideal).map fun out =>
    out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)
  let ddhG (ideal : Bool) (slot : Fin 4) : Game :=
    if ideal then Fp.ddhRandomGame setup (splitDHToDDH F slot adversary) n
    else Fp.ddhRealGame setup (splitDHToDDH F slot adversary) n
  have hPart (ideal : Bool) :
      (Game.succProbability (eckGame Fp (splitDH F) setup ideal adversary n) : ℝ) =
        ∑ slot : Fin 4, (Game.succProbability (slotGame ideal slot) : ℝ) := by
    have hENN : eckGame Fp (splitDH F) setup ideal adversary n true =
        ∑ slot : Fin 4, slotGame ideal slot true := by
      rw [show eckGame Fp (splitDH F) setup ideal adversary n =
            (runAll ideal).map fun o => o.1 && o.2.tested && eckFreshBool o.2 by
          simp only [eckGame, runAll, PMF.map_bind]
          rfl]
      simp only [slotGame, PMF.map_apply]
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine tsum_congr fun ⟨b, s⟩ => ?_
      cases hb : b && s.tested && eckFreshBool s
      · simp
      · rw [Finset.sum_eq_single_of_mem (eckSlot s) (Finset.mem_univ _) fun _ _ h => by
          simp [beq_false_of_ne h.symm]]
        simp
    simpa only [Game.coe_succProbability, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
      using congrArg ENNReal.toReal hENN
  have hHalf (slot : Fin 4) (ideal : Bool) :
      Game.advantage (slotGame ideal slot) (ddhG ideal slot) ≤ 2 / (2 : ℝ≥0) ^ n := by
    let dS (d : F.Desc) := ProbComp.eval (Fp.sampleNonzeroExp n d)
    let dZ (d : F.Desc) := PMF.uniformOfFintype (ZMod (F.order d))
    let wrap6 (f : (d : F.Desc) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Game) : Game := (setup n).bind fun d =>
      (dS d).bind fun e0 => (dS d).bind fun e1 => (dS d).bind fun e2 =>
        (dS d).bind fun e3 => (dS d).bind fun e4 => (dS d).bind fun e5 => f d e0 e1 e2 e3 e4 e5
    let simG (d : F.Desc) (e0 e1 e2 e3 e4 e5 : ℕ) (α β wExp : ZMod (F.order d)) : Game :=
      (ProbOracleComp.runWith (eckSimLazyHandler F n d slot (F.encode d (α • F.generator d))
          (F.encode d (β • F.generator d)) e0 e1 e2 e3 e4 e5 (PMF.pure wExp))
        (adversary n []) {}).map fun out =>
        out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
          (eckSlot out.2.st == slot)
    have hEq0 (d : F.Desc) (x : ZMod (F.order d)) :
        (F.encode d (x • F.generator d) == F.encode d 0) = decide (x = 0) := Bool.eq_iff_iff.mpr <|
      by rw [beq_iff_eq, (F.encode_injective d).eq_iff, decide_eq_true_eq,
        ← zero_smul (ZMod (F.order d)) (F.generator d), (F.smul_generator_injective d).eq_iff]
    have hL : slotGame ideal slot = wrap6 fun d e0 e1 e2 e3 e4 e5 => (dS d).bind fun u =>
        (dS d).bind fun v => (if ideal then dZ d else PMF.pure ((u : ZMod (F.order d)) * v)).bind
          (simG d e0 e1 e2 e3 e4 e5 u v) := by
      refine (PMF.map_bind _ _ _).trans <| congrArg (PMF.bind (setup n)) (funext fun d => ?_)
      rw [eckChallenger_eq_presample_slot F n d slot ideal (adversary n [])]
      simp only [PMF.map_bind, dS, dZ, Fp]
      peel_binds e0 e1 e2 e3 e4 e5 u v
      conv_lhs => rw [← ZMod.val_natCast_of_lt (Fp.mem_support_sampleNonzeroExp n d u_mem).2,
        ← ZMod.val_natCast_of_lt (Fp.mem_support_sampleNonzeroExp n d v_mem).2]
      rw [eckPreChallenger_couple_lazy, eckSimLazy_presample_w, PMF.map_bind]
    have hR : ddhG ideal slot = wrap6 fun d e0 e1 e2 e3 e4 e5 =>
        (dZ d).bind fun α => (dZ d).bind fun β => (if ideal then dZ d else PMF.pure (α * β)).bind
          fun wExp => if α = 0 ∨ β = 0 then (dS d).bind fun u' => (dS d).bind fun v' =>
            (dS d).bind fun δ => simG d e0 e1 e2 e3 e4 e5 u' v'
              (if wExp = 0 then (u' : ZMod (F.order d)) * v' else (u' : ZMod (F.order d)) * v' + δ)
          else simG d e0 e1 e2 e3 e4 e5 α β wExp := by
      cases ideal <;>
        (simp only [ddhG, wrap6, dS, dZ, Bool.false_eq_true, ↓reduceIte,
           PrimeOrderGroupFamily.ddhRealGame_eq, PrimeOrderGroupFamily.ddhRandomGame_eq,
           Game.withSetup, eval_ddhRealExperiment, eval_ddhRandomExperiment, splitDHToDDH,
           ProbComp.eval_bind, ProbComp.eval_pure, eval_eckSimRun, PMF.pure_bind]
         refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
         iterate 6 pmf_hoist (occ := 6) (ProbComp.eval (Fp.sampleNonzeroExp n d))
         peel_binds e0 e1 e2 e3 e4 e5 α β
         try peel_binds wExp
         simp only [Fp, hEq0, Bool.or_eq_true, decide_eq_true_eq]
         by_cases h0 : α = 0 ∨ β = 0
         all_goals simp only [h0, ↓reduceIte, PMF.bind_const]
         all_goals try peel_binds u' v' δ
         all_goals try split_ifs
         all_goals simpa only [F.smul_encode, F.add_encode, smul_smul, ← add_smul, PMF.map,
           Function.comp_def, simG] using
           eckSimStep_eq_lazy F n d slot _ _ e0 e1 e2 e3 e4 e5 _ (adversary n []))
    simp only [hL, hR, wrap6]
    peel_binds d e0 e1 e2 e3 e4 e5
    exact advantage_bind_sampleNonzeroExp_ddhFallback_le Fp n d ideal (simG d e0 e1 e2 e3 e4 e5)
  rw [eckRealGame, eckIdealGame, ← NNReal.coe_le_coe, Game.coe_advantage, hPart false, hPart true,
    ← Finset.sum_sub_distrib, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat]
  calc |∑ slot : Fin 4, _|
    _ ≤ ∑ slot : Fin 4, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ slot : Fin 4, ((Game.advantage (ddhG false slot) (ddhG true slot) : ℝ) + 4 / 2 ^ n) :=
        Finset.sum_le_sum fun slot _ => by
          simpa only [Game.coe_advantage, NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow,
            NNReal.coe_ofNat] using NNReal.coe_le_coe.mpr (by
              game_trans ddhG false slot, ddhG true slot using
                [hHalf slot false, le_rfl, hHalf slot true] :
              Game.advantage (slotGame false slot) (slotGame true slot) ≤
                Game.advantage (ddhG false slot) (ddhG true slot) + 4 / (2 : ℝ≥0) ^ n)
    _ = (∑ slot, (Game.advantage (ddhG false slot) (ddhG true slot) : ℝ)) + 16 / 2 ^ n := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- **Asymptotic active single-session-pair eCK security of `splitDH`** (without
`SessionKeyReveal`, under one-sided share matching `eckFreshBool`): if
`F.toPrimeOrderGroupFamily.DDH setup` holds, then `splitDH F` satisfies
`SingleSessionECKSecure`. -/
theorem singleSessionECKSecure_splitDH (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (hDDH : F.toPrimeOrderGroupFamily.DDH setup) :
    SingleSessionECKSecure F.toPrimeOrderGroupFamily (splitDH F) setup := by
  intro adversary hadv
  let f (slot : Fin 4) (n : ℕ) : ℝ≥0 :=
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRealGame setup (splitDHToDDH F slot adversary) n)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup (splitDHToDDH F slot adversary) n)
  have hSlot (slot : Fin 4) : Negligible (f slot) :=
    hDDH _ (isPPT_splitDHToDDH F slot adversary hadv)
  have h4 : Negligible fun n => ∑ slot : Fin 4, f slot n := by
    rw [show (fun n => ∑ slot : Fin 4, f slot n) = fun n => f 0 n + f 1 n + f 2 n + f 3 n from
      funext fun n => by simp [Fin.sum_univ_four, add_assoc]]
    exact (((hSlot 0).add (hSlot 1)).add (hSlot 2)).add (hSlot 3)
  have hErr : Negligible fun n => (16 : ℝ≥0) / 2 ^ n := by
    rw [show (fun n => (16 : ℝ≥0) / 2 ^ n) = fun n => (16 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ n) from
      funext fun n => (mul_one_div _ _).symm]
    negligible
  exact negligible_of_le (h4.add hErr) fun n =>
    advantage_eckRealGame_splitDH_le F setup adversary n

end Cslib.Crypto.Protocols.AKE
