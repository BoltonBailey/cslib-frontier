/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Defs
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Crypto.Protocols.AKE.BR93.Forge
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Bellare–Rogaway 1993 (BR93) authenticated key exchange security proof

Re-exports the BR93 definitions, `unauthDH` active MITM attack (`br93Advantage = 1`), and
`signedDH` protocol from `CslibFrontier.Crypto.Protocols.AKE.BR93.Defs`, defines the certified
EUF-CMA reductions `signedDHToEUFCMAA` and `signedDHToEUFCMAB` and the certified DDH distinguisher
`signedDHToDDH`, and proves the concrete multi-session advantage bound `br93Advantage_signedDH_le`
and asymptotic `BR93Secure` theorem `br93Secure_signedDH`.

Mathematical background context: M. Bellare and P. Rogaway, *Entity Authentication and Key
Distribution*, CRYPTO 1993; compare [BonehShoup2023], §21.9, pp. 885–888.

## Model scope

The BR93 experiment models two honest long-term identities (`Role.left` / Alice and `Role.right` /
Bob) with unbounded concurrent sessions, active `Send` / `Reveal` / `Corrupt` / `Test` queries,
and timeless BR93 freshness (neither party may be corrupted before `Test`, and `Corrupt` is
disabled after `Test`). Under this model, `signedDH F S` achieves concrete and asymptotic
`BR93Secure` under `F.DDH` ([BonehShoup2023], Attack Game 10.6 and Definition 10.8, pp. 410–411)
and `S.EUFCMA` ([BonehShoup2023], Attack Game 13.1 and Definition 13.2, pp. 529–530), with an
efficiently samplable group setup `setupComp` (used by the EUF-CMA reductions).

## Main results

* `Cslib.Crypto.Protocols.AKE.signedDHToEUFCMAA`, `Cslib.Crypto.Protocols.AKE.signedDHToEUFCMAB`,
  `Cslib.Crypto.Protocols.AKE.signedDHToDDH`: certified EUF-CMA and DDH reductions for `signedDH`.
* `Cslib.Crypto.Protocols.AKE.br93Advantage_signedDH_le`: concrete multi-session BR93 advantage
  bound for `signedDH F S`.
* `Cslib.Crypto.Protocols.AKE.br93Secure_signedDH`: asymptotic `BR93Secure` of `signedDH F S`
  from `F.DDH` and `S.EUFCMA`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411),
  Section 13.1 (Attack Game 13.1, Definition 13.2, pp. 529–530), and Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Certified EUF-CMA and DDH reductions -/

/-- EUF-CMA reduction attacking Alice's signing key (`forBob = false`) in the BR93 game. -/
noncomputable def signedDHToEUFCMAA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary) : Forger :=
  signedDHToEUFCMA F S setupComp sigBound false ideal adversary

/-- EUF-CMA reduction attacking Bob's signing key (`forBob = true`) in the BR93 game. -/
noncomputable def signedDHToEUFCMAB (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary) : Forger :=
  signedDHToEUFCMA F S setupComp sigBound true ideal adversary

/-- Certified DDH distinguisher built from a multi-session BR93 adversary against `signedDH`. -/
noncomputable def signedDHToDDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (qBound : ℕ → ℕ) (adversary : BR93Adversary) : F.DDHDistinguisher :=
  fun n d u v w => do
    let (pkA, skA) ← S.keyGen n
    let (pkB, skB) ← S.keyGen n
    let iStar ← ProbComp.sampleDyadicIndex (qBound n)
    let jStar ← ProbComp.sampleDyadicIndex (qBound n)
    let ctx : DDHSimCtx F := ⟨n, d, F.encode d u, F.encode d v, F.encode d w,
      pkA, skA, pkB, skB, iStar, jStar⟩
    let (b, ds) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (ddhSimHandler F S ctx))
      (adversary n [])).run {}
    return (b && !(ds.st.corruptedAlice || ds.st.corruptedBob) &&
      !ds.aborted && isTargetPair iStar jStar ds.st)

/-- Efficiency certificate: `signedDHToEUFCMAA` is `IsOraclePPT`. -/
theorem isOraclePPT_signedDHToEUFCMAA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary) (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (signedDHToEUFCMAA F S setupComp sigBound ideal adversary) :=
  isOraclePPT_signedDHToEUFCMA F S setupComp sigBound false ideal adversary hsetup hsigPoly hadv

/-- Efficiency certificate: `signedDHToEUFCMAB` is `IsOraclePPT`. -/
theorem isOraclePPT_signedDHToEUFCMAB (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : BR93Adversary) (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (signedDHToEUFCMAB F S setupComp sigBound ideal adversary) :=
  isOraclePPT_signedDHToEUFCMA F S setupComp sigBound true ideal adversary hsetup hsigPoly hadv

/-- Efficiency certificate: `signedDHToDDH` is strict PPT. -/
theorem isPPT_signedDHToDDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (qBound : ℕ → ℕ) (adversary : BR93Adversary)
    (hqBound : ComputableInPolyTime qBound encUnary encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    (signedDHToDDH F S qBound adversary).IsPPT := by
  have hprep : ComputableInPolyTime
      (fun x : F.DDHInput => (x.secParam, x.groupParameters, F.encode _ x.leftPublic,
        F.encode _ x.rightPublic, F.encode _ x.candidateShared))
      F.encDDHInput
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))) :=
    (ComputableInPolyTime.id' (encIn := F.encDDHInput)).of_enc_eq fun x =>
      (F.encDDHInput_apply x).symm
  have _ : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  have _ : ComputableInPolyTime (fun x : F.DDHInput => x.secParam) F.encDDHInput encUnary :=
    hprep.fst'
  have _ : ComputableInPolyTime (fun x : F.DDHInput => x.groupParameters)
      F.encDDHInput F.encDesc := hprep.snd'.fst'
  have _ : ComputableInPolyTime (fun x : F.DDHInput => F.encode _ x.leftPublic)
      F.encDDHInput encBits := hprep.snd'.snd'.fst'
  have _ : ComputableInPolyTime (fun x : F.DDHInput => F.encode _ x.rightPublic)
      F.encDDHInput encBits := hprep.snd'.snd'.snd'.fst'
  have _ : ComputableInPolyTime (fun x : F.DDHInput => F.encode _ x.candidateShared)
      F.encDDHInput encBits := hprep.snd'.snd'.snd'.snd'
  have _ := S.keyGen_ppt
  have _ := isPPTOn_sampleDyadicIndex hqBound
  have _ := isPPTOn_ddhSimRun F S adversary hadv
  have _ := computableInPolyTime_isTargetPair
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT signedDHToDDH
  realize_ppt

/-! ### Main BR93 concrete and asymptotic security theorems -/

/-- **Concrete multi-session BR93 security bound for signed ephemeral Diffie–Hellman.**
For any adversary making at most `qBound n` queries and any signature-length upper bound
`sigBound`, the BR93 distinguishing advantage of `adversary` against `signedDH F S` is bounded by
four EUF-CMA terms (two for Alice's key and two for Bob's key, in real and ideal hybrids),
`(dyadicSize (qBound n)) ^ 2` times the DDH advantage of `signedDHToDDH`, plus an explicit
exponentially small exponent-sampling error `(4 * (dyadicSize (qBound n)) ^ 2 + 2) / 2 ^ n`. -/
theorem br93Advantage_signedDH_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (qBound : ℕ → ℕ)
    (adversary : BR93Adversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    (hQ : (adversary n []).IsQueryBounded (qBound n)) :
    br93Advantage (signedDH F S) (fun m => ProbComp.eval (setupComp m)) adversary n ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAA F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAB F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAA F S setupComp sigBound true adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAB F S setupComp sigBound true adversary) n)) +
      (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
        Game.advantage
          (F.ddhRealGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n)
          (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n) +
      (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n := by
  let setup := fun m => ProbComp.eval (setupComp m)
  rw [br93Advantage_signedDH_eq_sim F S setup adversary n]
  let g0 := simBR93Game F S setup false false (fun _ => none) adversary n
  let g1 := simBR93Game F S setup true false (fun _ => none) adversary n
  let g2 := simBR93Game F S setup true true (fun _ => none) adversary n
  let g3 := simBR93Game F S setup true true (fun d => some ((signedDH F S).idealKey d)) adversary n
  let g4 := simBR93Game F S setup true true (fun d => some (sampleExpKeyLaw F n d)) adversary n
  let g5 := simBR93Game F S setup true false (fun d => some (sampleExpKeyLaw F n d)) adversary n
  let g6 := simBR93Game F S setup false false (fun d => some (sampleExpKeyLaw F n d)) adversary n
  let g7 :=
    simBR93Game F S setup false false (fun d => some ((signedDH F S).idealKey d)) adversary n
  have h01 := advantage_simBR93Game_forge_le F S setupComp sigBound false false adversary n
    hsigBound
  have h12 := advantage_simBR93Game_forge_le F S setupComp sigBound true false adversary n
    hsigBound
  have h23 := advantage_simBR93Game_noForge_le_ddh F S setup qBound adversary
    (signedDHToDDH F S qBound adversary) rfl n hQ
  have h34 := advantage_simBR93Game_idealExact_idealSampleExp_le F S setup true true adversary n
  have h45 := Game.advantage_comm g4 g5 ▸
    advantage_simBR93Game_forge_le F S setupComp sigBound true true adversary n hsigBound
  have h56 := Game.advantage_comm g5 g6 ▸
    advantage_simBR93Game_forge_le F S setupComp sigBound false true adversary n hsigBound
  have h67 := Game.advantage_comm g6 g7 ▸
    advantage_simBR93Game_idealExact_idealSampleExp_le F S setup false false adversary n
  simp only [Bool.false_eq_true, ↓reduceIte] at h01 h12 h45 h56
  have hTri : Game.advantage g0 g7 ≤
      Game.advantage g0 g1 + Game.advantage g1 g2 + Game.advantage g2 g3 +
      Game.advantage g3 g4 + Game.advantage g4 g5 + Game.advantage g5 g6 +
      Game.advantage g6 g7 := by
    game_trans g1, g2, g3, g4, g5, g6 using [le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      le_rfl]
  refine hTri.trans ?_
  have hSum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h01 h12)
    h23) h34) h45) h56) h67
  refine hSum.trans (le_of_eq ?_)
  have hDiv : (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2) / 2 ^ n + 1 / 2 ^ n + 1 / 2 ^ n =
      (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n := by
    rw [← add_div, ← add_div]
    congr 1
    ring
  rw [← hDiv]
  have hRearr (a b c d e f g h : ℝ≥0) :
      a + b + (c + f) + g + e + d + h = a + b + d + e + c + (f + g + h) := by
    ring
  exact hRearr _ _ _ _ _ _ _ _

/-- **Asymptotic BR93 security of signed ephemeral Diffie–Hellman.**
When `setupComp` is uniform strict PPT, `F.DDH` holds for `setupComp`, and `S.EUFCMA` holds,
`signedDH F S` satisfies `BR93Secure` in the two-identity multi-session BR93 model. -/
theorem br93Secure_signedDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hDDH : F.DDH fun n => ProbComp.eval (setupComp n))
    (hSig : S.EUFCMA) :
    BR93Secure (signedDH F S) (fun n => ProbComp.eval (setupComp n)) := by
  intro adversary hadv
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨c, deg, hq⟩ := hadv.query_bounds
  let qBound : ℕ → ℕ := fun n => c * (n + 2) ^ deg
  have hqPoly : ComputableInPolyTime qBound encUnary encUnary := by
    dsimp only [qBound]
    fun_prop
  have hQ : ∀ n, (adversary n []).IsQueryBounded (qBound n) := fun n => by
    simpa [qBound] using (hq n []).1
  have hFA (id : Bool) : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (signedDHToEUFCMAA F S setupComp sigBound id adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      hSig _ (isOraclePPT_signedDHToEUFCMAA F S setupComp sigBound id adversary
        hsetup hsigPoly hadv)
  have hFB (id : Bool) : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (signedDHToEUFCMAB F S setupComp sigBound id adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      hSig _ (isOraclePPT_signedDHToEUFCMAB F S setupComp sigBound id adversary
        hsetup hsigPoly hadv)
  have hD := hDDH _ (isPPT_signedDHToDDH F S qBound adversary hqPoly hadv)
  have hM2Neg : Negligible fun n =>
      (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
        Game.advantage
          (F.ddhRealGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n)
          (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n) := by
    have hSq : ∀ n, (dyadicSize (qBound n) : ℝ≥0) ^ 2 ≤
        ((2 * (c * (n + 2) ^ deg + 1)) ^ 2 : ℕ) := fun n => by
      have h1 : dyadicSize (qBound n) ≤ 2 * (c * (n + 2) ^ deg + 1) := dyadicSize_le (qBound n)
      exact_mod_cast Nat.pow_le_pow_left h1 2
    negligible using fun n => mul_le_mul_of_nonneg_right (hSq n) (by positivity)
  have hErrNeg : Negligible fun n => (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n := by
    have hNum : ∀ n, (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n ≤
        ((4 * (2 * (c * (n + 2) ^ deg + 1)) ^ 2 + 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ n) := fun n => by
      have h1 : dyadicSize (qBound n) ≤ 2 * (c * (n + 2) ^ deg + 1) := dyadicSize_le (qBound n)
      have h2 : 4 * (dyadicSize (qBound n)) ^ 2 + 2 ≤
          4 * (2 * (c * (n + 2) ^ deg + 1)) ^ 2 + 2 := by
        have := Nat.pow_le_pow_left h1 2
        omega
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity)
    negligible using hNum
  have hSumNeg : Negligible fun n =>
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAA F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAB F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAA F S setupComp sigBound true adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAB F S setupComp sigBound true adversary) n)) +
      (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
        Game.advantage
          (F.ddhRealGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n)
          (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n) +
      (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n :=
    ((((hFA false |>.add (hFB false)).add (hFA true)).add (hFB true)).add hM2Neg).add hErrNeg
  exact negligible_of_le hSumNeg fun n =>
    br93Advantage_signedDH_le F S setupComp sigBound qBound adversary n (hsigBound n) (hQ n)

end Cslib.Crypto.Protocols.AKE
