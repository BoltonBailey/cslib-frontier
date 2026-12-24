/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR
import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicaliFamily
import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicaliRecursiveFamily
import CslibFrontier.Crypto.Protocols.PIR.Computational.LWEFamily
import CslibFrontier.Crypto.Protocols.PIR.Computational.PaillierFamily
import CslibFrontier.Crypto.Protocols.PIR.Computational.PartitionedSecurity
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Concrete
import CslibFrontier.Init
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Computational PIR scheme and preprocessing tests

Consolidated concrete `decide` checks, security tests, and preprocessing witnesses for
Goldwasser–Micali, LWE, Paillier, and partitioned computational PIR.
-/

set_option linter.privateModule false

/-! ## ComputationalPIRGoldwasserMicali -/

section ComputationalPIRGoldwasserMicaliSection

namespace CslibFrontierTests.Crypto.ComputationalPIRGoldwasserMicali

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Computational Cslib.Probability
  Turing.MultiTapeTM
open scoped Encryption

private def blumModulus77 : ModulusDesc where
  p := 7
  q := 11
  prime_p := by norm_num
  prime_q := by norm_num
  ne_pq := by decide
  two_lt_p := by decide
  two_lt_q := by decide

private theorem isBlumModulus_77 : IsBlumModulus blumModulus77.p blumModulus77.q :=
  ⟨⟨blumModulus77.prime_p, by decide⟩, ⟨blumModulus77.prime_q, by decide⟩, blumModulus77.ne_pq⟩

private theorem size_blumModulus77 :
    blumModulus77.p.size ≤ 4 ∧ blumModulus77.q.size ≤ 4 := by
  constructor <;> exact Nat.size_le.mpr (by decide)

/-- Concrete non-vacuity witness for 2D matrix Goldwasser–Micali cPIR (`N = 77`, `r = c = 36`,
database size `1296` bits): perfect correctness under `blumKeyGen`, `1 / 2 ^ n`-statistical
correctness under `textbookKeyGen`, and strictly sublinear wire communication (`1275 < 1296`). -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let Pblum := gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) 36 36
    let Ptext := gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) 36 36
    Pblum.IsCorrect ∧ Pblum.HasCommBound (fun _ => gmMatrixWireBound 36 36 4) ∧
      Ptext.IsStatCorrect (fun n => 1 / 2 ^ n) ∧
      Ptext.HasCommBound (fun _ => gmMatrixWireBound 36 36 4) ∧
      gmMatrixWireBound 36 36 4 < 36 * 36 := by
  intro gen Pblum Ptext
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ 4 ∧ d.q.size ≤ 4 := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ size_blumModulus77
  exact ⟨isCorrect_gmMatrixCPIR_blum hblum 36 36,
    hasCommBound_gmMatrixCPIR_blum hupper 36 36,
    isStatCorrect_gmMatrixCPIR_textbook gen 36 36,
    hasCommBound_gmMatrixCPIR_textbook hupper 36 36,
    gmMatrixWireBound_lt_sq (by decide)⟩

/-- Concrete non-vacuity witness for `d = 3` recursive Goldwasser–Micali cPIR (`N = 77`,
`s = 15`, database size `15 ^ 3 = 3375` bits): perfect correctness under `blumKeyGen`,
`1 / 2 ^ n`-statistical correctness under `textbookKeyGen`, and strictly sublinear wire
communication (`1328 < 3375`). -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let Pblum := gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) 3 15
    let Ptext := gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) 3 15
    Pblum.IsCorrect ∧ Pblum.HasCommBound (fun _ => gmRecursiveWireBound 3 15 4) ∧
      Ptext.IsStatCorrect (fun n => 1 / 2 ^ n) ∧
      Ptext.HasCommBound (fun _ => gmRecursiveWireBound 3 15 4) ∧
      gmRecursiveWireBound 3 15 4 < 15 ^ 3 := by
  intro gen Pblum Ptext
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ 4 ∧ d.q.size ≤ 4 := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ size_blumModulus77
  exact ⟨isCorrect_gmRecursiveCPIR_blum hblum 3 15,
    hasCommBound_gmRecursiveCPIR_blum hupper 3 15,
    isStatCorrect_gmRecursiveCPIR_textbook gen 3 15,
    hasCommBound_gmRecursiveCPIR_textbook hupper 3 15,
    by decide⟩

/-- Non-vacuity witness for non-degenerate sublinear asymptotic `O(N ^ (1 / 2))` and eventually
sublinear communication of `gmRecursiveWireBound` with `B n = n + 1`, `m = 2` (`d = 4`). -/
example :
    (fun n => (gmRecursiveWireBound (2 * 2) (recursiveSide 2 1 n) (n + 1) : ℝ)) =O[Filter.atTop]
        (fun n => (((recursiveSide 2 1 n ^ (2 * 2) : ℕ) : ℝ)) ^ (1 / ((2 : ℕ) : ℝ))) ∧
      ∀ᶠ n in Filter.atTop,
        gmRecursiveWireBound (2 * 2) (recursiveSide 2 1 n) (n + 1) <
          recursiveSide 2 1 n ^ (2 * 2) := by
  have hB : ∀ n, n + 1 ≤ 1 * (n + 1) ^ 1 := fun n => by simp
  exact ⟨gmRecursiveWireBound_isBigO (by decide) hB,
    eventually_gmRecursiveWireBound_lt (by decide) hB⟩

end CslibFrontierTests.Crypto.ComputationalPIRGoldwasserMicali

end ComputationalPIRGoldwasserMicaliSection

/-! ## ComputationalPIRGoldwasserMicaliFamily -/

section ComputationalPIRGoldwasserMicaliFamilySection

namespace CslibFrontierTests.Crypto.ComputationalPIRGoldwasserMicaliFamily

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Computational Cslib.Probability
  Turing.MultiTapeTM
open scoped Encryption

private def blumModulus77 : ModulusDesc where
  p := 7
  q := 11
  prime_p := by norm_num
  prime_q := by norm_num
  ne_pq := by decide
  two_lt_p := by decide
  two_lt_q := by decide

private theorem isBlumModulus_77 : IsBlumModulus blumModulus77.p blumModulus77.q :=
  ⟨⟨blumModulus77.prime_p, by decide⟩, ⟨blumModulus77.prime_q, by decide⟩, blumModulus77.ne_pq⟩

/-- Unconditional joint non-vacuity witness for the growing Goldwasser–Micali matrix family
(`N = 77`, side length `s n = n + 1`, database size `(n + 1) ^ 2`): perfect correctness, the
explicit communication bound, and full honest-party efficiency hold simultaneously. -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let P := gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) (fun n => n + 1)
    P.IsCorrect ∧ P.HasCommBound (fun n => gmMatrixWireBound (n + 1) (n + 1) 4) ∧
      P.IsEfficient (fun n => encFinNat ((n + 1) ^ 2)) (fun n => encFinFn ((n + 1) ^ 2) encBool)
        (fun _ => encBool) := by
  intro gen P
  have hsupp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d = blumModulus77 := by
    intro n d hd
    simpa [gen] using hd
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    exact hsupp n d hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ 4 ∧ d.q.size ≤ 4 := by
    intro n d hd
    rw [hsupp n d hd]
    constructor <;> exact Nat.size_le.mpr (by decide)
  have hgen : IsPPTOn encUnary encModulusDesc gen := by
    simp only [gen]
    realize_ppt
  have hs : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by
    realize_ppt
  exact ⟨isCorrect_gmMatrixFamily_blum hblum _,
    hasCommBound_gmMatrixFamily_blum (sizeBound := fun _ => 4) hupper _,
    isEfficient_gmMatrixFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) hs⟩

/-- Non-vacuity of adaptive chosen-index privacy over the growing index types
`Fin (recursiveSide m a n ^ (2 * m))`: a uniform strict-PPT adversary choosing `some` of the first
and the last index (never abstaining and distinct for every `n ≥ 1`). -/
example (m a : ℕ) (hm : 1 ≤ m) :
    ∃ A : ChosenIndexAdversaryFamily (fun n => Fin (recursiveSide m a n ^ (2 * m))),
      A.IsPPT (fun n => encFinNat (recursiveSide m a n ^ (2 * m))) ∧
      ∀ n, 1 ≤ n → ∀ c ∈ (ProbComp.eval (A.choose n)).support,
        ∃ i₀ i₁ st, c = some { msg₀ := i₀, msg₁ := i₁, state := st } ∧ i₀ ≠ i₁ := by
  have hpos : ∀ n, 0 < recursiveSide m a n ^ (2 * m) := fun n =>
    Nat.pow_pos (Nat.pow_pos (Nat.succ_pos n))
  refine ⟨{ choose := fun n => pure (some
              { msg₀ := ⟨0, hpos n⟩
                msg₁ := ⟨recursiveSide m a n ^ (2 * m) - 1, Nat.sub_lt (hpos n) Nat.one_pos⟩
                state := [] })
            guess := fun _ _ q => pure (q.headD false) }, ⟨?_, ?_⟩, ?_⟩
  · have hpure : ∀ n, ((Option.map fun c =>
          ({ msg₀ := encFinNat (recursiveSide m a n ^ (2 * m)) c.msg₀
             msg₁ := encFinNat (recursiveSide m a n ^ (2 * m)) c.msg₁
             state := c.state } : Encryption.ChoiceOut (List Bool))) <$>
        (pure (some
          { msg₀ := ⟨0, hpos n⟩
            msg₁ := ⟨recursiveSide m a n ^ (2 * m) - 1, Nat.sub_lt (hpos n) Nat.one_pos⟩
            state := [] }) :
          ProbComp (Option (Encryption.ChoiceOut (Fin (recursiveSide m a n ^ (2 * m))))))) =
        pure (some
          { msg₀ := encNat 0
            msg₁ := encNat (recursiveSide m a n ^ (2 * m) - 1)
            state := [] }) := fun _ => rfl
    simp only [hpure]
    have _ := computableInPolyTime_recursiveSide m a
    realize_ppt
  · unfold Encryption.encGuessInput
    realize_ppt
  · intro n hn c hc
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨_, _, _, rfl, ?_⟩
    simp only [ne_eq, Fin.mk.injEq]
    have h2 : 2 ≤ recursiveSide m a n := by
      unfold recursiveSide
      calc 2 ≤ n + 1 := by omega
        _ ≤ (n + 1) ^ (2 * m * a + 1) := Nat.le_self_pow (by omega) _
    have : 2 ≤ recursiveSide m a n ^ (2 * m) :=
      h2.trans (Nat.le_self_pow (by omega) _)
    omega

/-- Unconditional joint non-vacuity witness for the asymptotic recursive Goldwasser–Micali family
(`N = 77`, `m = 2`, `a = 1`, `C = 4`, database size `recursiveSide 2 1 n ^ 4`): perfect
correctness, the explicit communication bound, strictly sublinear `O(N ^ (1 / 2))` communication,
eventual strict sublinearity `B n < N n`, and full honest-party efficiency hold simultaneously. -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let P := gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * 2) (recursiveSide 2 1)
    let B := fun n => gmRecursiveWireBound (2 * 2) (recursiveSide 2 1 n) (4 * (n + 1) ^ 1)
    P.IsCorrect ∧ P.HasCommBound B ∧
      (fun n => (B n : ℝ)) =O[Filter.atTop]
        (fun n => (((recursiveSide 2 1 n ^ (2 * 2) : ℕ) : ℝ)) ^ (1 / ((2 : ℕ) : ℝ))) ∧
      (∀ᶠ n in Filter.atTop, B n < recursiveSide 2 1 n ^ (2 * 2)) ∧
      P.IsEfficient (fun n => encFinNat (recursiveSide 2 1 n ^ (2 * 2)))
        (fun n => encFinFn (recursiveSide 2 1 n ^ (2 * 2)) encBool) (fun _ => encBool) := by
  intro gen P B
  have hsupp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d = blumModulus77 := by
    intro n d hd
    simpa [gen] using hd
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    exact hsupp n d hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ 4 * (n + 1) ^ 1 ∧ d.q.size ≤ 4 * (n + 1) ^ 1 := by
    intro n d hd
    rw [hsupp n d hd]
    have h4 : 4 ≤ 4 * (n + 1) ^ 1 := by simp
    constructor <;> exact (Nat.size_le.mpr (by decide)).trans h4
  have hgen : IsPPTOn encUnary encModulusDesc gen := by
    simp only [gen]
    realize_ppt
  exact ⟨isCorrect_gmRecursiveFamily_blum hblum _ _,
    hasCommBound_gmRecursiveFamily_blum hupper _ _,
    gmRecursiveWireBound_isBigO (by decide) fun _ => le_rfl,
    eventually_gmRecursiveWireBound_lt (by decide) fun _ => le_rfl,
    isEfficient_gmRecursiveFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) _
      (computableInPolyTime_recursiveSide 2 1)⟩

/-- Concrete positive and negative word-level execution check on `N = 77 = 7 * 11` (`z = 76`,
Blum non-residue) over a `2 × 2` database `[false, true, true, false]` with column-1 query
`[enc 0 = 1, enc 1 = 76]`: `gmMatrixAnswerWord` produces `[76, 1]` and `gmMatrixReconstructWord`
recovers `true` for row 0 (`j = 1`) and `false` (distinct from row 0's bit) for row 1 (`j = 3`). -/
example :
    let sk := encProd encNat encNat (7, 11)
    let pk := encProd encNat encNat (77, 76)
    let q := encProd encBits encBits (pk, encList encBits [encNat 1, encNat 76])
    let ans := gmMatrixAnswerWord 2 [false, true, true, false] q
    ans = encList encBits [encNat 76, encNat 1] ∧
      gmMatrixReconstructWord 2 1 sk ans = true ∧
      gmMatrixReconstructWord 2 3 sk ans = false := by
  intro sk pk q ans
  have hans : ans = encList encBits [encNat 76, encNat 1] := by
    simp only [ans, q, pk, gmMatrixAnswerWord, undelimit_encProd, dropDelimited_encProd,
      encBits_apply, frames_encList, List.map_cons, List.map_nil, ofBits_encNat]
    rfl
  let k := GoldwasserMicali.KeyDesc.ofBlum blumModulus77 isBlumModulus_77
  have hp : k.p = 7 := rfl
  have hq : k.q = 11 := rfl
  have hmod : k.modulus = 77 := rfl
  have hz : k.z = 76 := rfl
  refine ⟨hans, ?_, ?_⟩
  · have h76 : GoldwasserMicali.ciphertext k.modulus k.z true 1 = 76 := by
      simp [GoldwasserMicali.ciphertext, hmod, hz, powMod_of_ne_zero]
    have hdec := k.decryptNat_ciphertext (r := 1) (by decide) true
    rw [h76, hp, hq] at hdec
    simpa only [gmMatrixReconstructWord, sk, hans, frames_encList, List.map_cons, List.map_nil,
      encBits_apply, show 1 / 2 = 0 from rfl, List.getD_cons_zero,
      GoldwasserMicali.decrypt_encProd] using hdec
  · have h1 : GoldwasserMicali.ciphertext k.modulus k.z false 1 = 1 := by
      simp [GoldwasserMicali.ciphertext, hmod, powMod_of_ne_zero]
    have hdec := k.decryptNat_ciphertext (r := 1) (by decide) false
    rw [h1, hp, hq] at hdec
    simpa only [gmMatrixReconstructWord, sk, hans, frames_encList, List.map_cons, List.map_nil,
      encBits_apply, show 3 / 2 = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero,
      GoldwasserMicali.decrypt_encProd] using hdec

end CslibFrontierTests.Crypto.ComputationalPIRGoldwasserMicaliFamily

end ComputationalPIRGoldwasserMicaliFamilySection

/-! ## ComputationalPIRLWE -/

section ComputationalPIRLWESection

namespace CslibFrontierTests.Crypto.ComputationalPIRLWE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Computational Cslib.Probability
  Turing.MultiTapeTM
open scoped Encryption

/-- Concrete joint witness at `n = 2, w = 8, η = 1, r = 4, c = 4, B = 2`
(`2 ^ 3 * (4 * 3 * 1) = 96 < 256 = 2 ^ 8`): jointly witnesses wrap-around rounding decoding
(`m = 0, err = -12`), zero-error correctness and worst-case wire bound `192` of
`lweBlockMatrixCPIR`, and zero-error correctness plus online wire length `64` of SimplePIR. -/
example (D : Fin 4 × Fin 4 → Fin (2 ^ 2)) (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 8)))
    (s : Fin 2 → ZMod (2 ^ 8)) (i j : Fin 4) :
    lweDecodeBlock 8 2 (((0 : ℤ) * 2 ^ (8 - 2) + (-12 : ℤ) : ZMod (2 ^ 8)).val) = 0 ∧
      (lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 4 4 2).IsCorrect ∧
      (lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 4 4 2).HasCommBound
        (fun _ => 192) ∧
      simplePIROnlineReconstruct 2 (simplePIRHint D A) s
        (simplePIROnlineAnswer D (simplePIROnlineQuery 2 A s (fun _ => -1) j)) i = D (i, j) ∧
      (Cslib.Matrix.toBinary
          (_root_.Matrix.of fun _ : Fin 1 => simplePIROnlineQuery 2 A s (fun _ => -1) j)).length +
        (Cslib.Matrix.toBinary
          (_root_.Matrix.of fun _ : Fin 1 =>
            simplePIROnlineAnswer D (simplePIROnlineQuery 2 A s (fun _ => -1) j))).length =
        64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lweDecodeBlock_eq_of_error (m := 0) (err := -12) (by decide) (by decide) (by decide)
  · exact isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩
  · exact (hasCommBound_lweBlockMatrixCPIR _ _ _ 4 4 2).mono fun _ => by decide
  · exact simplePIROnline_correct D A s (fun _ => -1) i j (η := 1) (by decide)
      (fun _ => by decide) (by decide)
  · rw [Cslib.Matrix.length_toBinary, Cslib.Matrix.length_toBinary]

/-- Concrete SimplePIR online-communication comparison at `r = c = 16, w = 12, B = 2, η = 1`:
noise bound `2 ^ 3 * (16 * 3 * 1) = 384 < 4096 = 2 ^ 12` and online communication
`(16 + 16) * 12 = 384 < 512 = 16 * 16 * 2`, strictly below stateless single-server IT-PIR
(independent of any LWE dimension `n`). -/
example (n : ℕ) (D : Fin 16 × Fin 16 → Fin (2 ^ 2))
    (A : _root_.Matrix (Fin 16) (Fin n) (ZMod (2 ^ 12)))
    (s : Fin n → ZMod (2 ^ 12)) (i j : Fin 16) :
    simplePIROnlineReconstruct 2 (simplePIRHint D A) s
        (simplePIROnlineAnswer D (simplePIROnlineQuery 2 A s (fun _ => 1) j)) i = D (i, j) ∧
      (16 + 16) * 12 < Protocols.PIR.communication Unit Unit (Fin 16 × Fin 16 × Fin 2 → Bool) := by
  refine ⟨simplePIROnline_correct D A s (fun _ => 1) i j (η := 1) (by decide)
      (fun _ => by decide) (by decide), ?_⟩
  have hcard : Fintype.card (Fin 16 × Fin 16 × Fin 2) = 16 * 16 * 2 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact (by decide : (16 + 16) * 12 < 16 * 16 * 2).trans_le
    (hcard ▸ (Protocols.PIR.download (Fin 16 × Fin 16 × Fin 2)).card_le_communication
      (Protocols.PIR.isCorrect_download _) (Protocols.PIR.isPrivate_download _))

/-- Concrete stateless one-round `lweBlockMatrixCPIR` separation witness at `n = 1, w = 12, η = 1,
r = c = 32, B = 2`: noise bound `2 ^ 3 * (32 * 3 * 1) = 768 < 4096 = 2 ^ 12` and total wire length
`(32 + 32) * (1 + 1) * 12 = 1536 < 2048 = 32 * 32 * 2`, strictly beating single-server IT-PIR. -/
example :
    let P := lweBlockMatrixCPIR (fun _ => 1) (fun _ => 12) (fun _ => 1) 32 32 2
    P.IsCorrect ∧ P.HasCommBound (fun _ => 1536) ∧
      1536 < Protocols.PIR.communication Unit Unit (Fin 32 × Fin 32 × Fin 2 → Bool) := by
  refine ⟨isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩,
    (hasCommBound_lweBlockMatrixCPIR _ _ _ 32 32 2).mono fun _ => by decide, ?_⟩
  have hcard : Fintype.card (Fin 32 × Fin 32 × Fin 2) = 32 * 32 * 2 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact (by decide : 1536 < 32 * 32 * 2).trans_le
    (hcard ▸ (Protocols.PIR.download (Fin 32 × Fin 32 × Fin 2)).card_le_communication
      (Protocols.PIR.isCorrect_download _) (Protocols.PIR.isPrivate_download _))

/-- Unconditional joint non-vacuity and negative sublinearity-separation witness for
`lweBlockFamily` with `n κ = 1`, `w κ = κ + 8`, `η κ = 1`, `s κ = 3 * κ + 1`, and `B κ = 2`:
zero-error correctness, worst-case wire bound `2 * (3 * κ + 1) * 2 * (κ + 8)`, eventual nontrivial
communication `< (3 * κ + 1) ^ 2 * 2` (for all `κ ≥ 16`), and full honest-party efficiency hold
simultaneously, while `C κ` is NOT `o(s κ ^ 2 * B κ)` (`C κ / N κ → 2 / 3`, witnessing that the
`C κ < s κ ^ 2 * B κ` nontriviality clause alone admits `Θ(N)` communication). -/
example :
    let n : ℕ → ℕ := fun _ => 1
    let w : ℕ → ℕ := fun κ => κ + 8
    let η : ℕ → ℕ := fun _ => 1
    let s : ℕ → ℕ := fun κ => 3 * κ + 1
    let B : ℕ → ℕ := fun _ => 2
    let P := lweBlockFamily n w η s B
    P.IsCorrect ∧ P.HasCommBound (fun κ => 2 * s κ * (n κ + 1) * w κ) ∧
      (∀ᶠ κ in Filter.atTop, 2 * s κ * (n κ + 1) * w κ < s κ ^ 2 * B κ) ∧
      ¬ ((fun κ => ((2 * s κ * (n κ + 1) * w κ : ℕ) : ℝ)) =o[Filter.atTop]
          (fun κ => ((s κ ^ 2 * B κ : ℕ) : ℝ))) ∧
      P.IsEfficient (fun κ => encFinNat (s κ ^ 2))
        (fun κ => encFinFn (s κ ^ 2) (encFinFn (B κ) encBool))
        (fun κ => encFinFn (B κ) encBool) := by
  intro n w η s B P
  have hn : ComputableInPolyTime n encUnary encUnary := ComputableInPolyTime.const 1
  have hw : ComputableInPolyTime w encUnary encUnary := by realize_ppt
  have hη : ComputableInPolyTime η encUnary encUnary := ComputableInPolyTime.const 1
  have hs : ComputableInPolyTime s encUnary encUnary := by realize_ppt
  have hB : ComputableInPolyTime B encUnary encUnary := ComputableInPolyTime.const 2
  refine ⟨isCorrect_lweBlockFamily fun κ => ?_, hasCommBound_lweBlockFamily n w η s B,
    eventually_lweBlockFamilyComm_lt_dbBits ?_, ?_, isEfficient_lweBlockFamily hn hw hη hs hB⟩
  · refine ⟨by dsimp [B, w]; omega, ?_⟩
    have hpow : κ + 1 ≤ 2 ^ κ := Nat.lt_two_pow_self
    have h2 : 2 ^ (κ + 8) = 2 ^ κ * 256 := by rw [pow_add]; norm_num
    dsimp only [n, w, η, s, B]
    rw [h2]
    omega
  · rw [Filter.eventually_atTop]
    exact ⟨16, fun κ hκ => by dsimp only [n, w, s, B]; omega⟩
  · intro ho
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ho.bound (by norm_num : (0 : ℝ) < 1 / 2))
    have hbound := hN N le_rfl
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
    have hlin : (2 : ℝ) * (((3 * N + 1) ^ 2 * 2 : ℕ) : ℝ) <
        3 * ((2 * (3 * N + 1) * (1 + 1) * (N + 8) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * ((3 * N + 1) ^ 2 * 2) < 3 * (2 * (3 * N + 1) * (1 + 1) * (N + 8)) by
        nlinarith)
    dsimp only [n, w, s, B] at hbound
    linarith

/-- Positive growing-dimension polynomial-modulus `o(N)` witness for
`lweBlockFamily_secure_nontrivial_efficient` and `lweBlockFamilyComm_isLittleO_dbBits`
(`n κ = κ + 1`, `η κ = κ + 1`, `w κ = 4 * (encNat (κ + 1)).length + 3`, `s κ = (κ + 1) ^ 3`,
`B κ = 1`, with polynomial modulus `2 ^ w κ = Θ(κ ^ 4)` and `C κ = O(κ ^ 4 log κ) = o(κ ^ 6)`). -/
example :
    let n : ℕ → ℕ := fun κ => κ + 1
    let w : ℕ → ℕ := fun κ => 4 * (encNat (κ + 1)).length + 3
    let η : ℕ → ℕ := fun κ => κ + 1
    let s : ℕ → ℕ := fun κ => (κ + 1) ^ 3
    let B : ℕ → ℕ := fun _ => 1
    let P := lweBlockFamily n w η s B
    let C := fun κ => 2 * s κ * (n κ + 1) * w κ
    ((fun κ => (C κ : ℝ)) =o[Filter.atTop] (fun κ => ((s κ ^ 2 * B κ : ℕ) : ℝ))) ∧
      (DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ)) →
        P.IsCorrect ∧ P.IsChosenIndexPrivate (fun κ => encFinNat (s κ ^ 2)) ∧ P.HasCommBound C ∧
          (∀ᶠ κ in Filter.atTop, C κ < s κ ^ 2 * B κ) ∧
          P.IsEfficient (fun κ => encFinNat (s κ ^ 2))
            (fun κ => encFinFn (s κ ^ 2) (encFinFn (B κ) encBool))
            (fun κ => encFinFn (B κ) encBool)) := by
  intro n w η s B P C
  have hlen : ComputableInPolyTime (fun κ => (encNat (κ + 1)).length) encUnary encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  have hn : ComputableInPolyTime n encUnary encUnary := by realize_ppt [n]
  have hw : ComputableInPolyTime w encUnary encUnary := by realize_ppt [w]
  have hη : ComputableInPolyTime η encUnary encUnary := by realize_ppt [η]
  have hs : ComputableInPolyTime s encUnary encUnary := by realize_ppt [s]
  have hB : ComputableInPolyTime B encUnary encUnary := ComputableInPolyTime.const 1
  have hle (κ : ℕ) : 2 * (n κ + 1) * w κ ≤ 28 * (κ + 1) ^ 2 := by
    have hsize : (encNat (κ + 1)).length ≤ κ + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_self (κ + 1)
    dsimp only [n, w]
    nlinarith
  have ho_row : (fun κ => ((2 * (n κ + 1) * w κ : ℕ) : ℝ)) =o[Filter.atTop]
      (fun κ => ((s κ * B κ : ℕ) : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨N, hN⟩ := exists_nat_gt (28 / c)
    filter_upwards [Filter.eventually_ge_atTop N] with κ hκ
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h1 : ((2 * (n κ + 1) * w κ : ℕ) : ℝ) ≤ 28 * ((κ : ℝ) + 1) ^ 2 := by exact_mod_cast hle κ
    have hNc : (28 : ℝ) < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
    have hNκ : (N : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hκ
    have hsB : ((s κ * B κ : ℕ) : ℝ) = ((κ : ℝ) + 1) * ((κ : ℝ) + 1) ^ 2 := by
      dsimp only [s, B]
      push_cast
      ring
    rw [hsB]
    nlinarith [sq_nonneg ((κ : ℝ) + 1)]
  refine ⟨lweBlockFamilyComm_isLittleO_dbBits ho_row, fun hLWE =>
    lweBlockFamily_secure_nontrivial_efficient (fun κ => ⟨by dsimp [B, w]; omega, ?_⟩) hLWE ?_
      hn hw hη hs hB⟩
  · have hlt : κ + 1 < 2 ^ (encNat (κ + 1)).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.lt_size_self (κ + 1)
    dsimp only [w, η, s, B]
    calc 2 ^ (1 + 1) * ((κ + 1) ^ 3 * (2 ^ 1 - 1) * (κ + 1))
        = 4 * (κ + 1) ^ 4 := by ring
      _ < 4 * (2 ^ (encNat (κ + 1)).length) ^ 4 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide)) (by decide)
      _ < 2 ^ (4 * (encNat (κ + 1)).length + 3) := by
          rw [← pow_mul, mul_comm _ 4, pow_add]
          have := Nat.one_le_two_pow (n := 4 * (encNat (κ + 1)).length)
          omega
  · filter_upwards [Filter.eventually_ge_atTop 28] with κ hκ
    exact (hle κ).trans_lt (by dsimp only [s, B]; nlinarith)

end CslibFrontierTests.Crypto.ComputationalPIRLWE

end ComputationalPIRLWESection

/-! ## ComputationalPIRPaillier -/

section ComputationalPIRPaillierSection

namespace CslibFrontierTests.Crypto.ComputationalPIRPaillier

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational

private def paillierModulus35 : BalancedModulus.Desc :=
  ⟨(5, 7),
    { prime_fst := by decide
      prime_snd := by decide
      fst_ne_snd := by decide
      two_lt_fst := by decide
      two_lt_snd := by decide
      size_eq := by decide }⟩

/-- Fixed-shape witness (`N = 35`, `13 × 13` matrix, `5`-bit blocks): perfect correctness,
worst-case wire length `663 < 845 = 13 * 13 * 5`, and strict separation below single-server
IT-PIR communication. -/
example :
    paillierModulus35.modulus = 35 ∧
    (paillierBitMatrixCPIR (fun _ => pure paillierModulus35) 13 13).IsCorrect ∧
    (paillierBlockMatrixCPIR (fun _ => pure paillierModulus35) 13 13 5).IsCorrect ∧
    (paillierBlockMatrixCPIR (fun _ => pure paillierModulus35) 13 13 5).HasCommBound
      (fun _ => 663) ∧
    663 < 13 * 13 * 5 ∧
    (4 * 3 + 1) + (13 + 13) * (8 * 3 + 1) <
      Protocols.PIR.communication Unit Unit (Fin 13 × Fin 13 × Fin 5 → Bool) := by
  have hsup : ∀ e : BalancedModulus.Desc,
      e ∈ (ProbComp.eval (pure paillierModulus35 : ProbComp BalancedModulus.Desc)).support →
        e = paillierModulus35 := fun e he => by simpa using he
  refine ⟨by decide, isCorrect_paillierBitMatrixCPIR _ 13 13, ?_, ?_, by decide, ?_⟩
  · exact isCorrect_paillierBlockMatrixCPIR fun _ e he => by rw [hsup e he]; decide
  · have hcomm := hasCommBound_paillierBlockMatrixCPIR (gen := fun _ => pure paillierModulus35)
      (K := fun _ => 3) 13 13 5 fun _ e he => by rw [hsup e he]; decide
    exact hcomm.mono fun _ => by decide
  · have hcard : Fintype.card (Fin 13 × Fin 13 × Fin 5) = 13 * 13 * 5 := by
      simp [Fintype.card_prod, Fintype.card_fin]
    exact (paillierBlockComm_lt_dbBits (by decide)).trans_le
      (hcard ▸ (Protocols.PIR.download (Fin 13 × Fin 13 × Fin 5)).card_le_communication
        (Protocols.PIR.isCorrect_download _) (Protocols.PIR.isPrivate_download _))

/-- Growing-family witness (`N = 35`, `s n = n + 1`, `5`-bit blocks): simultaneous perfect
correctness, explicit communication bound, and full `IsEfficient` certificate. -/
example :
    let gen : ℕ → ProbComp BalancedModulus.Desc := fun _ => pure paillierModulus35
    let P := paillierBlockFamily gen (fun n => n + 1) (fun _ => 5)
    P.IsCorrect ∧ P.HasCommBound (fun n => (4 * 3 + 1) + (n + 1 + (n + 1)) * (8 * 3 + 1)) ∧
      P.IsEfficient (fun n => encFinNat ((n + 1) ^ 2))
        (fun n => encFinFn ((n + 1) ^ 2) (encFinFn 5 encBool)) (fun _ => encFinFn 5 encBool) := by
  intro gen P
  have hsupp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d = paillierModulus35 :=
    fun _ d hd => by simpa [gen] using hd
  have hgen : IsPPTOn encUnary BalancedModulus.encDesc gen := by
    simp only [gen]
    realize_ppt
  have hs : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by
    realize_ppt
  refine ⟨isCorrect_paillierBlockFamily fun n d hd => by rw [hsupp n d hd]; decide,
    hasCommBound_paillierBlockFamily (K := fun _ => 3) _ _ fun n d hd => by
      rw [hsupp n d hd]; decide,
    isEfficient_paillierBlockFamily hgen hs (.const 5)⟩

end CslibFrontierTests.Crypto.ComputationalPIRPaillier

end ComputationalPIRPaillierSection

/-! ## ComputationalPIRPartitioned -/

section ComputationalPIRPartitionedSection

namespace CslibFrontierTests.Crypto.ComputationalPIRPartitioned

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational

private def trivialFin2CPIR : SingleServerCPIR (Fin 2) Bool where
  query _ _ := pure ([], [])
  answer _ D _ := List.ofFn D
  reconstruct _ i _ ans := ans.getD i.val false

private def testPartitionedCPIR : PartitionedCPIR 3 (fun _ => Fin 2) Bool where
  proto _ := trivialFin2CPIR

/-- Concrete 3-color witness on `Fin 3 → (Fin 2 → Bool)`: zero-error correctness, statistical
correctness, framed communication bound, concrete parallel hybrid bound, PPT certificates, and
`IsCompPrivate`. -/
example (D : PartitionedDB 3 (fun _ => Fin 2) Bool) (idx₀ idx₁ : Fin 3 → Fin 2) (n : ℕ)
    (dist : (Fin 3 → List Bool) → Experiment) (wordDist : Distinguisher)
    (hWordDist : IsPPT encBool wordDist) (c : Fin 3) :
    testPartitionedCPIR.toSingleServerCPIR.IsCorrectOn D.toBatchFn ∧
    testPartitionedCPIR.toSingleServerCPIR.IsStatCorrectOn D.toBatchFn (fun _ => 0) ∧
    testPartitionedCPIR.toSingleServerCPIR.HasCommBound (fun _ => ∑ _ : Fin 3, (2 * 2 + 2)) ∧
    (Game.advantage (ProbComp.eval (batchServerQuery testPartitionedCPIR n idx₀ >>= dist))
        (ProbComp.eval (batchServerQuery testPartitionedCPIR n idx₁ >>= dist)) ≤
      ∑ j : Fin 3,
        Game.advantage
          (ProbComp.eval ((testPartitionedCPIR.proto j).serverQuery n (idx₀ j) >>=
            slotDistinguisher testPartitionedCPIR idx₀ idx₁ dist n j))
          (ProbComp.eval ((testPartitionedCPIR.proto j).serverQuery n (idx₁ j) >>=
            slotDistinguisher testPartitionedCPIR idx₀ idx₁ dist n j))) ∧
    IsPPT encBool (fun m q =>
      slotDistinguisher testPartitionedCPIR idx₀ idx₁ (fun qs => wordDist m (encFinFn 3 encBits qs))
        m c q) ∧
    IsPPTOn encUnary encBits (fun m => batchServerQueryWord testPartitionedCPIR m idx₀) ∧
    testPartitionedCPIR.toSingleServerCPIR.IsCompPrivate := by
  have hcorr : ∀ j : Fin 3, (testPartitionedCPIR.proto j).IsCorrect := fun _ m x i => by
    rw [SingleServerCPIR.run_eq]
    fin_cases i <;> simp [testPartitionedCPIR, trivialFin2CPIR, List.getD]
  have hstat : ∀ j : Fin 3, (testPartitionedCPIR.proto j).IsStatCorrect 0 := fun j =>
    (hcorr j).isStatCorrect_zero
  have hcomm : ∀ j : Fin 3, (testPartitionedCPIR.proto j).HasCommBound (fun _ => 2) :=
    fun _ m x i r q hsupp => by
      simp only [testPartitionedCPIR, trivialFin2CPIR, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨rfl, rfl⟩
      simp [testPartitionedCPIR, trivialFin2CPIR]
  have hsq : ∀ j i m, (testPartitionedCPIR.proto j).serverQuery m i = pure [] := fun _ i m => by
    rw [SingleServerCPIR.serverQuery_eq]
    simp [testPartitionedCPIR, trivialFin2CPIR]
  have hpriv : ∀ j : Fin 3, (testPartitionedCPIR.proto j).IsCompPrivate := fun _ i₀ i₁ => by
    simp only [hsq]
    exact ComputationallyIndistinguishable.refl _
  have hppt : ∀ j i, IsPPTOn encUnary encBits
      (fun m => (testPartitionedCPIR.proto j).serverQuery m i) := fun _ i => by
    simp only [hsq]
    ppt
  have hstatOn : testPartitionedCPIR.toSingleServerCPIR.IsStatCorrectOn D.toBatchFn
      (fun _ => 0) := by
    simpa using isStatCorrectOn_toSingleServerCPIR testPartitionedCPIR hstat D
  refine ⟨isCorrectOn_toSingleServerCPIR testPartitionedCPIR hcorr D,
    hstatOn,
    hasCommBound_toSingleServerCPIR testPartitionedCPIR hcomm,
    partitionedCPIR_parallel_advantage_le_sum testPartitionedCPIR idx₀ idx₁ n dist,
    isPPT_slotDistinguisher testPartitionedCPIR idx₀ idx₁ wordDist hWordDist c
      (fun j => hppt j (idx₀ j)) (fun j => hppt j (idx₁ j)),
    isPPTOn_batchServerQueryWord testPartitionedCPIR idx₀ fun j => hppt j (idx₀ j),
    isCompPrivate_toSingleServerCPIR testPartitionedCPIR hpriv hppt⟩

end CslibFrontierTests.Crypto.ComputationalPIRPartitioned

end ComputationalPIRPartitionedSection

/-! ## ComputationalPIRPartitionedSecurity -/

section ComputationalPIRPartitionedSecuritySection

namespace CslibFrontierTests.Crypto.ComputationalPIRPartitionedSecurity

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Computational Cslib.Probability
open scoped BigOperators

/-- Concrete 3-color `lwePartitionedCPIR` witness: the noise margin holds, so the batch run is
exactly correct (`isCorrect_lwePartitionedCPIR`), every supported batch query obeys the evaluated
additive wire bound `288` from `hasCommBound_lwePartitionedCPIR`, the two-hop partitioned run
retrieves `D₂ (nextIdx (D₁ i₁))` (`twoHopRun_partitionedCPIR_correct`), and the plain two-hop run
on one `lweBlockMatrixCPIR` block is correct (`twoHopRun_correct_on`). -/
example
    (D₁ D₂ : PartitionedDB 3 (fun c : Fin 3 =>
      Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c)) (Fin (2 ^ 1)))
    (i₁ : (c : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c))
    (nextIdx : (Fin 3 → Fin (2 ^ 1)) →
      (c : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c))
    (flatD₁ flatD₂ : Fin 2 × Fin 2 → Fin (2 ^ 1)) (fi₁ : Fin 2 × Fin 2)
    (flatNext : Fin (2 ^ 1) → Fin 2 × Fin 2) (κ : ℕ) (st qs : (c : Fin 3) → List Bool) :
    let r : Fin 3 → ℕ := ![2, 2, 2]
    let col : Fin 3 → ℕ := ![2, 2, 2]
    let S := lwePartitionedCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) r col 1
    let P := lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1
    (ProbComp.eval (batchRun S κ D₁ i₁) = PMF.pure (fun c => D₁ c (i₁ c))) ∧
      ((st, qs) ∈ (ProbComp.eval (batchQuery S κ i₁)).support →
        ∑ c : Fin 3, ((qs c).length + (batchAnswer S κ D₁ qs c).length) ≤ 288) ∧
      (ProbComp.eval (twoHopRun S.toSingleServerCPIR S.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
      (ProbComp.eval (twoHopRun P P flatNext κ flatD₁ flatD₂ fi₁) =
        PMF.pure (flatD₂ (flatNext (flatD₁ fi₁)))) := by
  intro r col S P
  have hmargin : ∀ c : Fin 3, ∀ _ : ℕ,
      1 < 8 ∧ 2 ^ (1 + 1) * (col c * (2 ^ 1 - 1) * 1) < 2 ^ 8 := fun c _ => by
    fin_cases c <;> decide
  have hP : P.IsCorrect := isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩
  refine ⟨isCorrect_lwePartitionedCPIR hmargin κ D₁ i₁, fun hsupp => ?_, ?_, ?_⟩
  · have h := hasCommBound_lwePartitionedCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) r col 1
      κ D₁ i₁ st qs hsupp
    have h288 : ∑ c : Fin 3, (col c + r c) * ((fun _ => 2) κ + 1) * (fun _ => 8) κ = 288 := by
      simp only [Fin.sum_univ_three, col, r]
      decide
    exact h.trans h288.le
  · exact twoHopRun_partitionedCPIR_correct S S nextIdx
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c))
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c)) κ D₁ D₂ i₁
  · exact twoHopRun_correct_on P P flatNext (hP.isCorrectOn flatD₁) (hP.isCorrectOn flatD₂) κ fi₁

end CslibFrontierTests.Crypto.ComputationalPIRPartitionedSecurity

end ComputationalPIRPartitionedSecuritySection

/-! ## ConcretePirPreprocessing -/

section ConcretePirPreprocessingSection

namespace CslibFrontierTests.Crypto.ConcretePirPreprocessing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Preprocessing Cslib.Probability
open scoped NNReal ENNReal

/-- Biased `Bool` sampler returning `true` with probability `1/4` and `false` with `3/4`. -/
private noncomputable def quarterTrueBool : ProbComp Bool := do
  let x ← ProbComp.uniform (Fin 4)
  pure (decide (x.val = 0))

private theorem eval_quarterTrueBool (b : Bool) :
    ProbComp.eval quarterTrueBool b =
      if b then ((1 / 4 : ℝ≥0) : ℝ≥0∞) else ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp only [quarterTrueBool, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin,
    Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show (3 : Fin 4).val = 3 from rfl]
  cases b <;> simp only [decide_true, decide_false, Nat.reduceEqDiff, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Nat.cast_ofNat]
  · rw [show ((4 : ℝ≥0∞)⁻¹) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_add,
      ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  · rw [show ((4 : ℝ≥0∞)⁻¹) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num]

private theorem closeTo_quarterTrueBool :
    CloseTo (ProbComp.eval quarterTrueBool) (PMF.uniformOfFintype Bool) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [closeTo_iff_tsum_tsub_le, tsum_fintype, Fintype.sum_bool,
    eval_quarterTrueBool true, eval_quarterTrueBool false]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hu : ∀ b : Bool, PMF.uniformOfFintype Bool b = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    intro b
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [show ((2 : ℝ≥0∞)⁻¹) = (((1 / 2 : ℝ≥0) : ℝ≥0∞)) by norm_num]
  have hle : (1 / 4 : ℝ≥0) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  rw [hu true, hu false, ← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, tsub_eq_zero_of_le hle, zero_add, tsub_le_iff_right]
  norm_num

private theorem advantage_quarterTrueBool_uniform :
    Game.advantage (ProbComp.eval quarterTrueBool) (PMF.uniformOfFintype Bool) = 1 / 4 := by
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability,
    eval_quarterTrueBool true]
  simp only [↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toNNReal_coe]
  rw [show (2 : ℝ≥0∞)⁻¹ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.toNNReal_coe]
  push_cast
  norm_num

/-- Biased `PianoTable` sampler (`1/4` away from `uniformPianoTable 1 1 (Fin 1) (Fin 2)` on
`replOffsets`). -/
private noncomputable def biasedPianoTable : ProbComp (PianoTable 1 1 (Fin 1) (Fin 2)) := do
  let primarySets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 2)
  let b ← quarterTrueBool
  let backupSets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 1 → Fin 2)
  pure ⟨primarySets, fun _ _ => if b then (0 : Fin 2) else 1, backupSets⟩

private noncomputable def pianoReplEquiv : (Fin 1 → Fin 1 → Fin 2) ≃ Bool where
  toFun f := f 0 0 == 0
  invFun b _ _ := if b then (0 : Fin 2) else 1
  left_inv f := funext fun i => funext fun j => by
    fin_cases i
    fin_cases j
    by_cases h0 : f 0 0 = 0
    · simp [h0]
    · have h1 : f 0 0 = 1 := Fin.ext (by
        have hlt := (f 0 0).isLt
        have hne := Fin.val_ne_of_ne h0
        omega)
      simp [h1]
  right_inv b := by cases b <;> decide

private theorem closeTo_biasedPianoTable :
    CloseTo (ProbComp.eval biasedPianoTable)
      (ProbComp.eval (uniformPianoTable 1 1 (Fin 1) (Fin 2))) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hunif :
      ProbComp.eval (uniformPianoTable 1 1 (Fin 1) (Fin 2)) =
        (ProbComp.eval (ProbComp.uniform (Fin 1 → Fin 1 → Fin 2))).bind fun primarySets =>
          (PMF.uniformOfFintype Bool).bind fun b =>
            ProbComp.eval (do
              let backupSets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 1 → Fin 2)
              pure ⟨primarySets, fun _ _ => if b then (0 : Fin 2) else 1, backupSets⟩) := by
    simp only [uniformPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    congr 1 with primarySets : 1
    exact (Cslib.Probability.PMF.uniformOfFintype_bind_bijective pianoReplEquiv.symm.bijective
      fun _ => rfl).symm
  rw [hunif]
  simp only [biasedPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine CloseTo.bind_right _ fun _ _ => ?_
  exact CloseTo.bind_left closeTo_quarterTrueBool _

/-- `pianoWithTables` concrete `1/4` adaptive privacy over arbitrary `Within`. -/
private theorem biasedPiano_indistinguishable {Resource : Type*}
    {Within : ℕ → Resource →
      AdaptivePrivacyAdversary (fun _ => Fin 1 × Fin 2) (fun _ => Fin 1 → Fin 2)
        (fun _ => Bool) → Prop} :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun _ => pianoWithTables 1 1 (Fin 1) (Fin 2) biasedPianoTable)
      (adaptiveIdealGame fun _ => ProbComp.uniform (Fin 1 → Fin 2)) Within
      (fun _ _ => (1 / 4 : ℝ≥0)) :=
  indistinguishableWithin_pianoWithTables_of_closeTo (fun _ => biasedPianoTable) (fun _ => 1 / 4)
    (fun _ => closeTo_biasedPianoTable)

/-- Non-zero (`1/4`) single-parameter table advantage witness at `k = 1` exercising
`privacyAdvantage_pianoWithTables_eq`. -/
private theorem biasedPiano_privacyAdvantage_eq_quarter :
    let adv : AdaptiveServer (Fin 1 × Fin 2) (Fin 1 → Fin 2) Bool Bool :=
      { chooseQuery := fun st => pure (st, ((0 : Fin 1), (0 : Fin 2)))
        onQuery := fun _ q => pure (q 0 == 0, false) }
    (pianoWithTables 1 1 (Fin 1) (Fin 2) biasedPianoTable).privacyAdvantage
        (ProbComp.uniform (Fin 1 → Fin 2)) adv id (fun _ => false) 1 false = 1 / 4 := by
  intro adv
  rw [privacyAdvantage_pianoWithTables_eq]
  have hdist :
      adaptiveServerToSeedDistinguisher (Piano.pianoIdealScheme 1 1 (Fin 1) (Fin 2))
          (fun db (tbl : PianoTable 1 1 (Fin 1) (Fin 2)) =>
            Piano.streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets)
          adv id (fun _ => false) 1 false =
        fun tbl => PMF.pure (tbl.replOffsets 0 0 == 0) := funext fun tbl => by
    simp only [adaptiveServerToSeedDistinguisher, Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep,
      Piano.pianoIdealScheme, Piano.streamPreprocess, Piano.streamUpTo, adv,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map, Nat.zero_lt_succ, ↓reduceDIte]
    cases Piano.findHint tbl.primarySets (0, 0) <;>
      simp [Piano.replaceInChunk, PMF.pure_bind]
  rw [hdist]
  have hreal :
      ((ProbComp.eval biasedPianoTable).bind fun tbl =>
          PMF.pure (tbl.replOffsets 0 0 == 0)) =
        ProbComp.eval quarterTrueBool := by
    simp only [biasedPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_const]
    have hdec : ∀ b : Bool, ((if b then (0 : Fin 2) else 1) == 0) = b := fun b => by
      cases b <;> decide
    trans (ProbComp.eval quarterTrueBool).bind fun b => PMF.pure b
    · congr 1 with b : 1
      rw [PMF.bind_const, hdec b]
    · exact PMF.bind_pure _
  have hideal :
      ((ProbComp.eval (uniformPianoTable 1 1 (Fin 1) (Fin 2))).bind fun tbl =>
          PMF.pure (tbl.replOffsets 0 0 == 0)) =
        PMF.uniformOfFintype Bool := by
    simp only [uniformPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_const]
    trans (PMF.uniformOfFintype (Fin 1 → Fin 1 → Fin 2)).bind fun repl =>
        PMF.pure (pianoReplEquiv repl)
    · congr 1 with repl : 1
      rw [PMF.bind_const]
      rfl
    · exact (Cslib.Probability.PMF.uniformOfFintype_bind_bijective pianoReplEquiv.bijective
        fun _ => rfl).trans (PMF.bind_pure _)
  rw [hreal, hideal, advantage_quarterTrueBool_uniform]

private noncomputable def biasedPianoAttackAdv :
    AdaptivePrivacyAdversary (fun _ => Fin 1 × Fin 2) (fun _ => Fin 1 → Fin 2)
      (fun _ => Bool) where
  St _ := Bool
  adv _ :=
    { chooseQuery := fun st => pure (st, ((0 : Fin 1), (0 : Fin 2)))
      onQuery := fun _ q => pure (q 0 == 0, false) }
  finalize _ st := st
  db _ _ := false
  k _ := 1
  st₀ _ := false

/-- Sharpness witness for `ε₀ = 1/4`: `biasedPianoAttackAdv` breaks `< 1/4`. -/
private theorem biasedPiano_not_indistinguishable_lt_quarter :
    ¬ Game.IndistinguishableWithin
        (adaptiveRealGame fun _ => pianoWithTables 1 1 (Fin 1) (Fin 2) biasedPianoTable)
        (adaptiveIdealGame fun _ => ProbComp.uniform (Fin 1 → Fin 2))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 () biasedPianoAttackAdv True.intro ?_
  change (1 / 5 : ℝ≥0) <
    (pianoWithTables 1 1 (Fin 1) (Fin 2) biasedPianoTable).privacyAdvantage
      (ProbComp.uniform (Fin 1 → Fin 2))
      { chooseQuery := fun st => pure (st, ((0 : Fin 1), (0 : Fin 2)))
        onQuery := fun _ q => pure (q 0 == 0, false) } id (fun _ => false) 1 false
  rw [biasedPiano_privacyAdvantage_eq_quarter]
  norm_num

end CslibFrontierTests.Crypto.ConcretePirPreprocessing

end ConcretePirPreprocessingSection

/-! ## ComputationalPIREpochPIR -/

section ComputationalPIREpochPIRSection

namespace CslibFrontierTests.Crypto.ComputationalPIREpochPIR

open scoped BigOperators
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
open Cslib.Crypto.Protocols.PIR.Computational

/-- Concrete signed EpochPIR witness secret `s_int = ![1, -1, 1, 0] ∈ Negacyclic ℤ 4`
(`B_s = 1`, `‖s_int‖₁ = 3`). -/
private def epWitnessSInt : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]

/-- Concrete RLWE secret key `z_int ∈ Negacyclic ℤ 8` (`B_z = 1`). -/
private def epWitnessZInt : Negacyclic ℤ 8 :=
  Negacyclic.ofCoeffs ![1, 0, -1, 0, 0, 1, 0, 0]

/-- Concrete RLWE secret key `z ∈ Negacyclic (ZMod 65537) 8`. -/
private def epWitnessZ : Negacyclic (ZMod 65537) 8 := castPoly epWitnessZInt

/-- Concrete `2 × 8 × 4` partitioned database `D` over `ZMod 2` (`B = 2, d' = 8, m_col = 4`). -/
private def epWitnessD : Fin 2 → Fin 8 → Fin 4 → ZMod 2 :=
  fun b i t => (((b.val + 1) * (i.val + 1) + t.val) : ZMod 2)

/-- Concrete `2 × 8 × 4` SimplePIR hint table `H` over `ZMod 32` (`q = 32`). -/
private def epWitnessH : Fin 2 → Fin 8 → Fin 4 → ZMod 32 :=
  fun b i t => (((3 * b.val + 5 * i.val + 7 * t.val + 1) % 32 : ℕ) : ZMod 32)

/-- Concrete nonzero LWE query noise `e_k` for each epoch query `k : Fin 4` (`‖D *ᵥ e_k‖_∞ ≤ 1`). -/
private def epWitnessEK : Fin 4 → Fin 4 → ℤ := fun k t => if t = k then 1 else 0

/-- Concrete initial `CoeffExpansion.expand` noise `e_0 ∈ Negacyclic ℤ 8` (`B_0 = 1`). -/
private def epWitnessE0 : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, 0, -1, 0, 1, 0, -1, 0]

/-- Concrete `CoeffExpansion.expand` mask `a_s ∈ Negacyclic (ZMod 65537) 8`. -/
private def epWitnessMask : Negacyclic (ZMod 65537) 8 :=
  Negacyclic.ofCoeffs ![17, 43, 91, 128, 5, 77, 199, 211]

/-- Concrete `CoeffExpansion` Galois KSK masks for `m = 2, m' = 3, b_dec = 2, ℓ = 9, Q = 65537`. -/
private def epWitnessKskA : Fin 2 → Fin 9 → Negacyclic (ZMod 65537) 8 :=
  fun r j => Negacyclic.ofCoeffs fun i =>
    (((r.val + 1) * 13 + j.val * 7 + i.val * 5 + 1 : ℕ) : ZMod 65537)

/-- Concrete noiseless (`B_ksk = 0`) `ExpandKey 2 3 65537 9` for the end-to-end witness. -/
private def epWitnessKskClean : ExpandKey 2 3 65537 9 where
  keys r :=
    let hk : Odd (2 ^ 3 / 2 ^ r.val + 1) :=
      odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt (by decide))
    ⟨fun j =>
      ⟨epWitnessKskA r j, epWitnessKskA r j * epWitnessZ +
        (2 ^ (j.val * 2) : ZMod 65537) • galoisAutomorph (2 ^ 3 / 2 ^ r.val + 1) hk epWitnessZ⟩⟩

/-- Concrete packed `ct_s` encrypting `padSecret epWitnessSInt` under `epWitnessZ` with noise
`epWitnessE0`. -/
private def epWitnessCtS : Ciphertext 8 65537 where
  mask := epWitnessMask
  body := epWitnessMask * epWitnessZ +
    queryScale (32 / 2 ^ 1) 65537 2 • castPoly (padSecret (m := 2) (m' := 3) epWitnessSInt) +
      castPoly epWitnessE0

/-- Concrete nonzero RGSW noise (`B_rgsw = 1`) for `cmuxRowSelect`. -/
private def epWitnessRgswE : Fin 9 → Negacyclic ℤ 8 :=
  fun j => Negacyclic.ofCoeffs fun i => if i.val = j.val % 8 then (-1) ^ j.val else 0

/-- Concrete RGSW mask polynomial vector for `cmuxRowSelect`. -/
private def epWitnessRgswA (tag : ℕ) : Fin 9 → Negacyclic (ZMod 65537) 8 := fun j =>
  Negacyclic.ofCoeffs fun i => ((tag * 19 + j.val * 11 + i.val * 3 + 2 : ℕ) : ZMod 65537)

/-- Concrete target schedule `(bStar_k, lStar_k, jStar_k)` across all `4` epoch queries. -/
private def epWitnessSchedule : Fin 4 → Fin 2 × Fin 8 × Fin 4
  | 0 => (0, 3, 2) | 1 => (1, 5, 0) | 2 => (0, 7, 3) | 3 => (1, 1, 1)

private theorem epWitness_hm : (2 : ℕ) ≤ 3 := by decide

private theorem epWitness_hksk :
    IsExpandKey epWitness_hm 2 epWitnessZ epWitnessKskClean 0 := fun r => by
  refine ⟨fun _ => 0, fun j => ?_, fun _ i => by simp⟩
  simp only [epWitnessKskClean, stepAutomorph, Ciphertext.phase, map_zero, add_zero]
  ring

private theorem epWitness_hct_s :
    epWitnessCtS.phase epWitnessZ =
      queryScale (32 / 2 ^ 1) 65537 2 • castPoly (padSecret (m := 2) (m' := 3) epWitnessSInt) +
        castPoly epWitnessE0 := by
  simp only [epWitnessCtS, Ciphertext.phase]
  ring

private theorem epWitness_he_De (k : Fin 4) (b : Fin 2) (i : Fin 8) :
    |∑ t : Fin 4, ((epWitnessD b i t).val : ℤ) * epWitnessEK k t| ≤ (1 : ℕ) := by
  fin_cases k <;> fin_cases b <;> fin_cases i <;> decide

/-- Concrete non-vacuity witness for composed `EpochPIR[Col, cmuxRowSelector]` correctness
(`d = 4, d' = 8, B = 2, m_col = 4, r = 1, q = 32, p = 2, Q = 65537`, signed secret `s_int`):
`epochPIR_colSelect_phase_and_noise_le` feeds `cmuxRowSelector_deterministic_correct`, which
retrieves `D bStar lStar jStar` at all `4` epoch queries. -/
example (k : Fin 4) :
    let (bStar, lStar, jStar) := epWitnessSchedule k
    let sel : Fin 1 → RGSWCiphertext 8 65537 9 := fun _ =>
      rgswEncrypt 2 epWitnessZ (if bStar.val.testBit 0 then 1 else 0)
        (epWitnessRgswA (2 * k.val + 1)) (epWitnessRgswA (2 * k.val + 2))
        epWitnessRgswE epWitnessRgswE
    let C_mono : RGSWCiphertext 8 65537 9 :=
      rgswEncrypt 2 epWitnessZ (Negacyclic.negacyclicMonomial (2 * 8 - lStar.val))
        (epWitnessRgswA (2 * k.val + 10)) (epWitnessRgswA (2 * k.val + 11))
        epWitnessRgswE epWitnessRgswE
    let W := fun b : Fin 2 =>
      hintProduct (expand (by decide : 2 ≤ 3) 2 epWitnessKskClean epWitnessCtS)
        (roundHint 1 32 epWitnessH) b k
    let ans := roundAns 1 32
      (epochAnswer 32 2 epWitnessSInt epWitnessD epWitnessH (epWitnessEK k) jStar k)
    let C := fun b : Fin 2 => colSelect (ans b) (W b)
    cmuxRowDecode (by decide) epWitnessZ (cmuxRowSelect 1 2 9 16384 8192 sel C_mono C) =
      epWitnessD bStar lStar jStar := by
  have hm : (2 : ℕ) ≤ 3 := by decide
  dsimp only
  let bStar := (epWitnessSchedule k).1
  let lStar := (epWitnessSchedule k).2.1
  let jStar := (epWitnessSchedule k).2.2
  have hC := epochPIR_colSelect_phase_and_noise_le (B := 2) (m_col := 4) (q := 32) (r := 1)
    (p := 2) (B_ksk := 0) (B_0 := 1) (B_s := 1) (B_De := 1) hm (by decide) (by decide)
    (by decide) (by decide) epWitnessZ epWitnessSInt (fun j => by fin_cases j <;> decide)
    epWitnessKskClean epWitness_hksk epWitnessCtS epWitnessE0 epWitness_hct_s
    (fun i => by fin_cases i <;> decide) epWitnessD epWitnessH k jStar (epWitnessEK k)
    (epWitness_he_De k) (by decide)
  choose e_Col hC_ph hC_bd using hC
  have hs_l1 : (∑ t : Fin 4, (epWitnessSInt.coeffs t).natAbs) = 3 := by decide
  have hrgsw_bd : ∀ (j : Fin 9) (i : Fin 8), |(epWitnessRgswE j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  let sel : Fin 1 → RGSWCiphertext 8 65537 9 := fun _ =>
    rgswEncrypt 2 epWitnessZ (if bStar.val.testBit 0 then 1 else 0)
      (epWitnessRgswA (2 * k.val + 1)) (epWitnessRgswA (2 * k.val + 2))
      epWitnessRgswE epWitnessRgswE
  let C_mono : RGSWCiphertext 8 65537 9 :=
    rgswEncrypt 2 epWitnessZ (Negacyclic.negacyclicMonomial (2 * 8 - lStar.val))
      (epWitnessRgswA (2 * k.val + 10)) (epWitnessRgswA (2 * k.val + 11))
      epWitnessRgswE epWitnessRgswE
  let C : Fin 2 → Ciphertext 8 65537 := fun b =>
    colSelect (roundAns 1 32
        (epochAnswer 32 2 epWitnessSInt epWitnessD epWitnessH (epWitnessEK k) jStar k) b)
      (hintProduct (expand hm 2 epWitnessKskClean epWitnessCtS) (roundHint 1 32 epWitnessH) b k)
  have hdet := cmuxRowSelector_deterministic_correct (d' := 8) (Q := 65537) (p := 2) (v := 1)
    (bDec := 2) (ℓ := 9) (qA := 16384) (qB := 8192) (B_rgsw := 1) (B_z := 1)
    (B_in := colSelectNoiseBound 16 65537 (hintRoundingNoiseBound 1 1 3)
      (hintProductNoiseBound 4 8 16 65537 1 (4 * 1 + 3 * (9 * 8 * (2 ^ 2 - 1) * 0))))
    (by decide) (by decide) (by decide) epWitnessZInt (fun i => by fin_cases i <;> decide)
    bStar lStar sel (fun _ => epWitnessRgswE) (fun _ => epWitnessRgswE)
    (fun lvl => by
      fin_cases lvl
      exact isRGSW_rgswEncrypt _ _ _ _ _ _ _)
    (fun _ => hrgsw_bd) (fun _ => hrgsw_bd) C_mono epWitnessRgswE epWitnessRgswE
    (isRGSW_rgswEncrypt _ _ _ _ _ _ _) hrgsw_bd hrgsw_bd
    C (Negacyclic.ofCoeffs fun i => epWitnessD bStar i jStar) (e_Col bStar) (hC_ph bStar)
    (fun i => by simpa [hs_l1] using hC_bd bStar i) (by decide)
  simpa [bStar, lStar, jStar, sel, C_mono, C, epWitnessZ] using hdet

private theorem mem_support_cmuxRowSelector_query {m' v Q p bDec ℓ qA qB : ℕ} [NeZero Q]
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m'))) (z_int : Negacyclic ℤ (2 ^ m'))
    (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m'))
    (a0_s a1_s : Fin v → Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    (e0_s e1_s : Fin v → Fin ℓ → Negacyclic ℤ (2 ^ m'))
    (he0_s : ∀ lvl j, e0_s lvl j ∈ (ProbComp.eval eSamp).support)
    (he1_s : ∀ lvl j, e1_s lvl j ∈ (ProbComp.eval eSamp).support)
    (a0_m a1_m : Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    (e0_m e1_m : Fin ℓ → Negacyclic ℤ (2 ^ m'))
    (he0_m : ∀ j, e0_m j ∈ (ProbComp.eval eSamp).support)
    (he1_m : ∀ j, e1_m j ∈ (ProbComp.eval eSamp).support) :
    ((fun lvl : Fin v => rgswEncrypt bDec (castPoly (q := Q) z_int)
        (if bStar.val.testBit lvl.val then 1 else 0)
        (a0_s lvl) (a1_s lvl) (e0_s lvl) (e1_s lvl)),
      rgswEncrypt bDec (castPoly (q := Q) z_int)
        (Negacyclic.negacyclicMonomial (2 * 2 ^ m' - lStar.val)) a0_m a1_m e0_m e1_m) ∈
      (ProbComp.eval ((cmuxRowSelector m' v Q p bDec ℓ qA qB zSamp eSamp).query
        z_int () (bStar, lStar))).support := by
  change _ ∈ (ProbComp.eval (do
    let z : Negacyclic (ZMod Q) (2 ^ m') := castPoly (q := Q) z_int
    let sel ← OracleComp.pi fun lvl : Fin v => do
      let a0 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let a1 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let e0 ← OracleComp.replicateFin ℓ eSamp
      let e1 ← OracleComp.replicateFin ℓ eSamp
      return rgswEncrypt bDec z (if bStar.val.testBit lvl.val then 1 else 0) a0 a1 e0 e1
    let a0_m' ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    let a1_m' ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    let e0_m' ← OracleComp.replicateFin ℓ eSamp
    let e1_m' ← OracleComp.replicateFin ℓ eSamp
    let C_mono := rgswEncrypt bDec z (Negacyclic.negacyclicMonomial (2 * 2 ^ m' - lStar.val))
      a0_m' a1_m' e0_m' e1_m'
    return (sel, C_mono))).support
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨fun lvl => rgswEncrypt bDec (castPoly (q := Q) z_int)
    (if bStar.val.testBit lvl.val then 1 else 0) (a0_s lvl) (a1_s lvl) (e0_s lvl) (e1_s lvl),
    ?_, ?_⟩
  · rw [ProbComp.mem_support_pi_iff]
    intro lvl
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨a0_s lvl, by simp, ?_⟩
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨a1_s lvl, by simp, ?_⟩
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨e0_s lvl, (ProbComp.mem_support_replicateFin_iff _ _ _).mpr (he0_s lvl), ?_⟩
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨e1_s lvl, (ProbComp.mem_support_replicateFin_iff _ _ _).mpr (he1_s lvl), ?_⟩
    simp
  · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨a0_m, by simp, ?_⟩
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨a1_m, by simp, ?_⟩
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨e0_m, (ProbComp.mem_support_replicateFin_iff _ _ _).mpr he0_m, ?_⟩
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨e1_m, (ProbComp.mem_support_replicateFin_iff _ _ _).mpr he1_m, ?_⟩
    simp

private def epWitnessPureSel (k : Fin 4) : Fin 1 → RGSWCiphertext (2 ^ 3) 65537 9 :=
  fun lvl => rgswEncrypt 2 (castPoly (q := 65537) epWitnessZInt)
    (if (epWitnessSchedule k).1.val.testBit lvl.val then 1 else 0)
    (epWitnessRgswA (2 * k.val + 1)) (epWitnessRgswA (2 * k.val + 2))
    (fun _ => epWitnessE0) (fun _ => epWitnessE0)

private def epWitnessPureCMono (k : Fin 4) : RGSWCiphertext (2 ^ 3) 65537 9 :=
  rgswEncrypt 2 (castPoly (q := 65537) epWitnessZInt)
    (Negacyclic.negacyclicMonomial (2 * 2 ^ 3 - (epWitnessSchedule k).2.1.val))
    (epWitnessRgswA (2 * k.val + 10)) (epWitnessRgswA (2 * k.val + 11))
    (fun _ => epWitnessE0) (fun _ => epWitnessE0)

/-- Direct instantiation of `epochPIR_cmux_correct` with point-mass samplers `pure epWitnessZInt`
and `pure epWitnessE0` across all `4` epoch queries, witnessing its support premises without a
separate `hη_le` hypothesis. -/
example (k : Fin 4) :
    let bStar := (epWitnessSchedule k).1
    let lStar := (epWitnessSchedule k).2.1
    let jStar := (epWitnessSchedule k).2.2
    let zSamp : ProbComp (Negacyclic ℤ (2 ^ 3)) := pure epWitnessZInt
    let eSamp : ProbComp (Negacyclic ℤ (2 ^ 3)) := pure epWitnessE0
    let Row := cmuxRowSelector 3 1 65537 2 2 9 16384 8192 zSamp eSamp
    let W := fun b : Fin (2 ^ 1) =>
      hintProduct (expand epWitness_hm 2 epWitnessKskClean epWitnessCtS)
        (roundHint 1 32 epWitnessH) b k
    let ans' := roundAns 1 32
      (epochAnswer 32 2 epWitnessSInt epWitnessD epWitnessH (epWitnessEK k) jStar k)
    Row.decode epWitnessZInt (bStar, lStar)
        (Row.select () (epWitnessPureSel k, epWitnessPureCMono k)
          fun b => colSelect (ans' b) (W b)) =
      epWitnessD bStar lStar jStar := by
  intro bStar lStar jStar zSamp eSamp Row W ans'
  have hsk : (epWitnessZInt, ()) ∈ (ProbComp.eval
      ((cmuxRowSelector 3 1 65537 2 2 9 16384 8192 zSamp eSamp).keyGen)).support := by
    change (epWitnessZInt, ()) ∈ (ProbComp.eval (do
      let z_int ← zSamp
      return (z_int, ()))).support
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨epWitnessZInt, by simp [zSamp], by simp⟩
  have hq_row := mem_support_cmuxRowSelector_query (m' := 3) (v := 1) (Q := 65537) (p := 2)
    (bDec := 2) (ℓ := 9) (qA := 16384) (qB := 8192) zSamp eSamp epWitnessZInt bStar lStar
    (fun _ => epWitnessRgswA (2 * k.val + 1)) (fun _ => epWitnessRgswA (2 * k.val + 2))
    (fun _ _ => epWitnessE0) (fun _ _ => epWitnessE0)
    (fun _ _ => by simp only [eSamp, ProbComp.eval_pure, PMF.mem_support_pure_iff])
    (fun _ _ => by simp only [eSamp, ProbComp.eval_pure, PMF.mem_support_pure_iff])
    (epWitnessRgswA (2 * k.val + 10)) (epWitnessRgswA (2 * k.val + 11))
    (fun _ => epWitnessE0) (fun _ => epWitnessE0)
    (fun _ => by simp only [eSamp, ProbComp.eval_pure, PMF.mem_support_pure_iff])
    (fun _ => by simp only [eSamp, ProbComp.eval_pure, PMF.mem_support_pure_iff])
  exact epochPIR_cmux_correct (m := 2) (m' := 3) (v := 1) (m_col := 4) (Q := 65537)
    (q := 32) (r := 1) (p := 2) (b_dec := 2) (ℓ := 9) (qA := 16384) (qB := 8192) (B_rgsw := 1)
    (B_z := 1) (B_ksk := 0) (B_0 := 1) (B_s := 1) (B_De := 1) epWitness_hm (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) zSamp eSamp
    (fun _ hz i => by
      simp only [zSamp, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz
      fin_cases i <;> decide)
    (fun _ he i => by
      simp only [eSamp, ProbComp.eval_pure, PMF.mem_support_pure_iff] at he
      subst he
      fin_cases i <;> decide)
    epWitnessSInt (fun j => by fin_cases j <;> decide) (by decide) epWitnessZInt hsk
    epWitnessKskClean epWitness_hksk epWitnessCtS epWitnessE0 epWitness_hct_s
    (fun i => by fin_cases i <;> decide) epWitnessD epWitnessH k bStar lStar jStar
    (epWitnessEK k) (epWitness_he_De k) _ hq_row

end CslibFrontierTests.Crypto.ComputationalPIREpochPIR

end ComputationalPIREpochPIRSection
