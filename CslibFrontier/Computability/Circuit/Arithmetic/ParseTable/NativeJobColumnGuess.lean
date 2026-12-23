/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeColumnGuessCopy
public import CslibFrontier.Computability.WordRAM.RegisterBanks
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords.Checked
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Cslib.Foundations.Data.Fin.Tuple

/-!
# A packed column guess before a job controller

## Main definitions

* `code` runs the packed draw and checked copy in the low register bank.
* `initial` places this bank beside an arbitrary controller on the same memory.

## Main results

* `exact_prefix` gives the uniform law and exact draw depth together with the
  time, verdict, memory and controller registers for every outcome.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 17 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess

open WordRAM WordRAM.GuessFrame Cslib.Probability WordRAM.RegisterTrace.BinaryChoice
open CartierRow NativeBoundary
open NativeColumnGuess (Raw RawValid choicesEquiv words)
open NativeColumnGuessCopy (verdict)

/-- Compile the original packed draw and checked copy in the low bank. -/
def code (q : ℕ) : Code .exact (61 + q) :=
  (PackedWords.checked NativeColumnGuessCopy.code).rename (Fin.castAdd q)

/-- Place the original verifier bank and the extra controller registers beside each
other on one shared physical memory. -/
@[expose] def initial {q : ℕ} (w h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (x : Data q) : Data (61 + q) :=
  let left := PackedWords.checkedInput w base (words h)
    (NativeColumnGuessCopy.initial h b H L base P x.mem)
  ⟨(left.banks x.regs).regs, x.mem⟩

/-- The emitted accept bit and a preserved zero for a real flat branch. -/
abbrev accept (q : ℕ) : Fin (61 + q) := Fin.castAdd q (Fin.castAdd 8 verdict)

/-- The packed writer retains its zero register. -/
abbrev zero (q : ℕ) : Fin (61 + q) := Fin.castAdd q (Fin.natAdd 53 (3 : Fin 8))

section Prefix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r w dw h b H L q : ℕ}

private theorem guessEnd_le {reserved : ℕ} (D : Stored r dw) (src base dest : ℕ)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved) :
    base + words h ≤ dest := by
  have hi := valid.exponentBefore
  change base + (h + 2) + h ≤ dest at hi
  simpa only [words, Nat.add_assoc] using hi

/-- The initial guess bank is bounded whenever its layout and the end of the guess fit. -/
theorem initial_bounded_of_layout {reserved base : ℕ} (P : DescriptionCopy.Append.Layout)
    (x : Data q) (hx : x.Bounded w) (valid : P.Valid w reserved)
    (hFit : Fits w (base + words h)) (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w)
    (hL : L < 2 ^ w) :
    (initial w h b H L base P x).Bounded w := by
  have hLeft := PackedWords.checkedInput_bounded _
    (NativeColumnGuessCopy.initial_bounded (h := h) (base := base) P x.mem hx.2 valid
      (hFit.of_le (by unfold words; omega)) hH hb hL)
    (hFit.of_le (Nat.le_add_right _ _)) (hFit.of_le (Nat.le_add_left _ _))
    (hFit.of_le (by unfold words; omega))
  exact ⟨(Data.banks_fits_iff (PackedWords.checkedInput w base (words h)
      (NativeColumnGuessCopy.initial h b H L base P x.mem)) x.regs).mpr ⟨hLeft.1, hx.1⟩, hx.2⟩

/-- The actual prefix registers fit in the original word when the copy layout fits. -/
theorem initial_bounded {reserved : ℕ} (D : Stored r dw)
    (src base dest : ℕ) (x : Data q) (hx : x.Bounded w)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved) :
    (initial w h b H L base (NativeColumnGuessCopy.layout D h src base dest) x).Bounded w :=
  initial_bounded_of_layout _ x hx valid
    (valid.end_fits.of_le ((guessEnd_le D src base dest valid).trans (Nat.le_add_right ..)))
    hH hb hL

open PackedWords (checkedInput install install_injective) in
/-- The actual prefix is one draw over the full raw-array type followed by a
deterministic check and conditional copy. It leaves the downstream registers
in place and exposes the real prepared memory for every accepted draw. -/
theorem exact_prefix {reserved : ℕ} (D : Stored r dw) (param : ι ≃ Fin h)
    (target : Index ι (Fin b) H) (src base dest : ℕ) (x : Data q)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved)
    (hMem : ∀ j, Fits w (x.mem j))
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      x.mem (src + j) = (description D param target)[j]?.getD 0) :
    let P := NativeColumnGuessCopy.layout D h src base dest
    let start := initial w h b H L base P x
    ∃ (draw : ProbComp (Raw w h)) (state : Raw w h → Data (61 + q) × ℕ),
      ExecRand w (code q) start (state <$> draw) ∧
      AtDepth (w * words h) draw ∧ draw.eval = PMF.uniformOfFintype (Raw w h) ∧
      ∀ raw, (state raw).2 ≤ PackedWords.ticks w (words h) + NativeColumnGuessCopy.ticks h P ∧
        (state raw).1.regs (accept q) = (decide (RawValid b H L raw)).toNat ∧
        (state raw).1.regs (zero q) = 0 ∧
        (∀ j : Fin q, (state raw).1.regs (Fin.natAdd 61 j) = x.regs j) ∧
        ∀ hr : RawValid b H L raw,
          let chosen := choicesEquiv param hH hb hL ⟨raw, hr⟩
          Prepared D param target chosen.1 (fun j => chosen.2.val (param j)) P
            (install x.mem base raw) (state raw).1.mem := by
  classical
  intro P start
  let small := NativeColumnGuessCopy.initial h b H L base P x.mem
  let prep := checkedInput w base (words h) small
  let guessBank : Fin 8 → Fin 61 := Fin.natAdd 53
  let copyBank : Fin 53 → Fin 61 := Fin.castAdd 8
  have hFit : Fits w (base + words h) :=
    valid.end_fits.of_le ((guessEnd_le D src base dest valid).trans (Nat.le_add_right ..))
  have hGuessStart : prep.comap guessBank = PackedWords.initial w base (words h) prep.mem :=
    Data.ext (funext fun i => by
      simp only [prep, guessBank, checkedInput, Data.banks, Data.comap_regs,
        Fin.addCases_right]) rfl
  obtain ⟨draw, fetched, hGuessExec, depth, law, frame⟩ :=
    PackedWords.exec_rename w w base (words h) ⟨guessBank, Fin.natAdd_injective 8 53⟩ prep
      le_rfl hFit hGuessStart
  have hMemEq : prep.mem = x.mem :=
    congrArg Data.mem (NativeColumnGuessCopy.initial_replace_mem h b H L base P x.mem x.mem).symm
  simp only [hMemEq] at frame
  let installed (raw : Raw w h) := install x.mem base raw
  have hInj : Function.Injective fetched := fun a b he =>
    install_injective x.mem base ((frame a).1.symm.trans
      ((congrArg Data.mem he).trans (frame b).1))
  have hSep (i : Fin 8) (j : Fin 53) : guessBank i ≠ copyBank j :=
    (Fin.castAdd_ne_natAdd j i).symm
  have hCopyStart (raw : Raw w h) :
      (fetched raw).comap copyBank = ⟨small.regs, installed raw⟩ :=
    Data.ext (funext fun j => ((frame raw).2.2 _ (fun i => hSep i j)).trans
      (by simp only [prep, copyBank, checkedInput, Data.banks, Fin.addCases_left])) (frame raw).1
  have hCopy (raw : Raw w h) :=
    NativeColumnGuessCopy.verify D param target src base dest x.mem raw hH hb hL
      valid hMem hOld hDesc
  choose result hExecR hVerdict _ hPrepared using hCopy
  choose used hUsed hResult using fun raw => hExecR raw
  let copied (raw : Raw w h) := (result raw).extend copyBank (fetched raw)
  let tail := Function.extend fetched
    (fun raw => (pure (copied raw, used raw) : ProbComp (Data 61 × ℕ))) (fun y => pure (y, 0))
  have hTail (raw : Raw w h) : tail (fetched raw) = pure (copied raw, used raw) :=
    hInj.extend_apply _ _ raw
  have hChecked := ExecRand.seq (m₂ := tail) hGuessExec fun z hz => by
    obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    rw [hTail]
    have he := ((hCopyStart raw).symm ▸ (NativeColumnGuessCopy.initial_replace_mem h b H L base P
      x.mem (installed raw) ▸ hResult raw).execRand).rename (Fin.castAdd_injective 53 8)
    simpa only [map_pure] using he
  let counted (raw : Raw w h) := (copied raw, PackedWords.ticks w (words h) + used raw)
  have hSmall : ExecRand w (PackedWords.checked NativeColumnGuessCopy.code) prep
      (counted <$> draw) := by
    simpa only [guessBank, Function.Embedding.coeFn_mk, PackedWords.checked, ← bind_pure_comp,
      bind_assoc, pure_bind, hTail, counted]
      using hChecked
  let bank : Fin 61 → Fin (61 + q) := Fin.castAdd q
  have hStart : start.comap bank = prep :=
    Data.ext (funext (fun i => by
      simp only [start, bank, initial, Data.banks, Data.comap_regs, Fin.addCases_left]
      rfl)) hMemEq.symm
  refine ⟨draw, fun raw => ((copied raw).extend bank start, (counted raw).2),
    by
      have hRename := (hStart.symm ▸ hSmall).rename (Fin.castAdd_injective 61 q)
      rwa [Functor.map_map] at hRename,
    depth, law,
    fun raw => ⟨Nat.add_le_add_left (hUsed raw) _,
      (Data.extend_regs_of_eq (Fin.castAdd_injective 61 q) _ _ _ _ rfl).trans
        ((Data.extend_regs_of_eq (Fin.castAdd_injective 53 8) _ _ _ _ rfl).trans (hVerdict raw)),
      (Data.extend_regs_of_eq (Fin.castAdd_injective 61 q) _ _ _ _ rfl).trans
        ((Data.extend_regs_of_notMem (result raw) (fetched raw)
          (by rintro ⟨i, hi⟩; exact hSep _ _ hi.symm)).trans (frame raw).2.1),
      fun j => (Data.extend_regs_of_notMem (copied raw) start
        (by rintro ⟨i, hi⟩; have := congrArg Fin.val hi; dsimp [bank] at this; omega)).trans
        (by simp only [start, initial, Data.banks, Fin.addCases_right]),
      hPrepared raw⟩⟩

end Prefix

end Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess
