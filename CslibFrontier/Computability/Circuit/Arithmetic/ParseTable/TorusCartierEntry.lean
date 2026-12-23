/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryFrame
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryGuessPipeline

/-!
# A fixed randomized program for a Cartier entry

The first three header words describe the bit frame, the next three describe
the guess frame and the seventh points to the evaluator configuration. The
deterministic bit frame can reuse the scratch bank of the guess program.

## Main results

* `exists_fixed_cartier_entry` gives one program with polynomial bounds, exact
  binary depth and acceptance probability equal to the Cartier choice count
  divided by the size of the full guess space.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 17 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.ForMathlib.FiniteField.Laurent
open Cslib.WordRAM Cslib.Probability RegisterTrace.BinaryChoice CartierRow Turing.MultiTapeTM

/-- A single program packs a boxed pair of indices, guesses an entry and tests it.
The tables and evaluator configuration lie below the two adjacent work areas.
The caller supplies the correctness of the arithmetic circuit on these indices. -/
theorem exists_fixed_cartier_entry :
    ∃ (r : ℕ) (code : Code .exact r) (cfgReg out : Fin r) (T sd se U : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded sd ∧ PolynomiallyBounded se ∧
      PolynomiallyBounded U ∧
      ∀ {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Finite k]
        {p a b h c H : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
        (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (src : TorusEntryInput.Layout)
        (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M : ℕ)
        (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
        (g : ι → MvPolynomial (Option ι) k) (i j : Index ι (Fin a) H) (m : ι → ℕ)
        (circuit : List (ArithOp ℕ × List ℕ) × List ℕ)
        (w header dst bitTable guessTable cfg : ℕ) (x : Data r),
        let μ := fun l : Option ι => l.elim 0 m
        let len := TorusEntryInput.span c I M (Nat.clog 2 a)
        let base := dst + len
        let addr := TorusEntryAddresses.packed c I M (Nat.clog 2 a) dst
        let axis := torusEntryAxis (k := k) (p := p) axes u S H I M i j μ
        let fixed := publicTorusEntryOfGuesses axes B u S H W I M V i j μ
          (fun _ _ _ => false) circuit (fun _ => false)
        let sources := TorusEntryInput.addresses param axes src
        let pins := TorusEntryInput.pins I M (Nat.clog 2 a) sources
        let guesses := (addr.layout axis b (Nat.clog 2 p)).nativePins fixed torusReadOrDraw
        let n := guesses.length
        let R := c * (b * Nat.clog 2 p) + Nat.clog 2 p
        let res := entryReservation n (sd n) (U n) (se (U n))
        x.regs cfgReg = header →
        Block.HoldsList header [dst, bitTable, len] x.mem →
        Block.HoldsList (header + 3) [base, guessTable, n] x.mem →
        x.mem (header + 6) = cfg →
        Block.HoldsList cfg [base, entryDecodeBase base n, sd n, entryRawBase base n (sd n),
          entryEvalBase base n (sd n) (U n), se (U n)] x.mem →
        BitFrame.Loop.Table x.mem bitTable pins →
        GuessFrame.Loop.Table x.mem guessTable guesses →
        TorusEntryInput.Boxed src param i j m x.mem →
        2 * H < 2 ^ I → (∀ l, μ l < 2 ^ M) →
        (∀ z guess, (rawTorusEntryOfIndices axes B u S H W V i j μ z circuit guess).accepts =
          decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) →
        header + 6 < dst → bitTable + 2 * len ≤ dst → guessTable + 2 * n ≤ dst →
        cfg + 5 < dst → sources.Below dst →
        (∀ a i, BitFrame.Source.bit a i ∈ pins → Fits w (x.mem a)) →
        Fits w (base + res) →
        ∃ law : PMF Bool,
          ExecRandLaw w code x
            (fun y => ∀ z, z < dst ∨ base + res ≤ z → y.mem z = x.mem z)
            (17 * len + 14 + (14 * n + 17 + T n)) R
            (fun y => decide (y.regs out = 1)) law ∧
          AtDepth R (codeComp w code x) ∧
          law true = (Nat.card (BinaryPolynomialEntryChoices B u S H V g
            (fun l => (μ l : ℤ)) i j) : ENNReal) / 2 ^ R := by
  obtain ⟨r, test, out, T, sd, se, U, ht, hs, he, hu, run⟩ := exists_torusEntry_guess_pipeline
  let bank : Fin 10 ↪ Fin (11 + r) := Fin.castLEEmb (by omega)
  refine ⟨_, (BitFrame.Header.code bank).seq test, FrameHeader.ptr _, out, T, sd, se, U,
    ht, hs, he, hu, ?_⟩
  intro ι k _ _ _ _ p a b h c H _ _ _ param axes src B u S W I M V g i j m circuit
    w header dst bitTable guessTable cfg x μ len base addr axis fixed sources pins guesses n R res
    hp bits hdr field conf bt gt box hI hM correct below bitEnd guessEnd cfgEnd safe read space
  obtain ⟨y, prep, ptr, frame, bitsAt, reads, image⟩ :=
    TorusEntryInput.exec_boxed (w := w) bank param axes src B u S W I M V i j m circuit x
      box hp bits bt (space.of_le (by omega)) (space.of_le (by omega)) bitEnd safe read
  have low (z) (hz : z < dst) := frame z (Or.inl hz)
  have table : GuessFrame.Loop.Table y.mem guessTable guesses := by
    intro q hq
    rw [low _ (by omega), low _ (by omega)]
    exact gt q hq
  have refs (z) (hz : GuessFrame.Pin.read z ∈ guesses) : z < base ∨ base + n < z := by
    left
    simpa only [base, len, TorusEntryInput.span, Nat.add_assoc] using
      (TorusEntryAddresses.packed_read_bounds dst z axis fixed hz).2
  let entry := addr.entry axis fixed b (Nat.clog 2 p) bitsAt
  obtain ⟨law, depth⟩ := run guesses y entry ptr
    (hdr.frame (fun z _ hz => low z (by simp at hz; omega)))
    (by omega) table refs (addr.choiceCount_layout axis fixed b (Nat.clog 2 p))
    (fun q => addr.wordsOfPins_entry axis fixed b (Nat.clog 2 p) bitsAt y.mem q image)
    (by omega) ((low _ below).trans field) (by omega)
    (conf.frame (fun z _ hz => low z (by simp at hz; omega)))
    space
  refine ⟨_, (ExecRandLaw.seq_det prep law).mono ?_ le_rfl le_rfl, ?_,
    addr.accept_mass axes B u S H W V g i j μ circuit bitsAt hI hM correct reads⟩
  · intro z post q hq
    change (∀ j, j < base ∨ base + res ≤ j → z.mem j = y.mem j) at post
    exact (post q (by omega)).trans (frame q (by omega))
  · have h := prep.execRandWithin (P := (· = y)) rfl
    simpa only [Nat.zero_add] using h.atDepth_seq h.atDepth_zero
      (fun u hu => by subst u; exact law.execRandWithin) (fun u hu => by subst u; exact depth)

end Cslib.Circuits.Arithmetic.ParseTable
