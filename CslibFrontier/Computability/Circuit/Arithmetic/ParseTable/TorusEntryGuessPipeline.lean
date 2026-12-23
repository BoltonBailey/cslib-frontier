/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Loop
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryPipeline
import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Continuation
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryFromFrame
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryCount

/-!
# Randomized execution of the public torus entry pipeline

## Main results

* `TorusEntryAddresses.wordsOfPins_entry` identifies the concrete frame contents.
* `exists_torusEntry_guess_pipeline` gives the Boolean output law and exact choice depth,
  with a memory guarantee outside the evaluation reservation.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM GuessFrame GuessFrame.Header Cslib.Probability RegisterTrace.BinaryChoice

/-- Reading the layout with the native choice list produces the encoded public entry. -/
theorem TorusEntryAddresses.wordsOfPins_entry {c I M A : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (b k : ℕ)
    (read : ℕ → Bool) (mem : ℕ → ℕ) (bits : Fin (c * (b * k) + k) → Fin 2) :
    let pins := (addr.layout axis b k).nativePins fixed torusReadOrDraw
    (∀ z, Pin.read z ∈ pins → mem z = (read z).toNat) →
    wordsOfPins pins (List.ofFn bits) mem =
      (encPublicTorusEntry (addr.entry axis fixed b k read bits)).map Bool.toNat := by
  intro pins image
  let v : ℕ ⊕ TorusDrawBit c b k → Bool := Sum.elim read
    (fun s => decide ((bits ((torusDrawOrder c b k).symm s)).val = 1))
  rw [← addr.choices_layout axis fixed b k v bits
    (fun q => by simp only [v, Sum.elim_inr, Equiv.symm_apply_apply])]
  apply (addr.layout axis b k).wordsOfPins_eq_of_mem
  rintro (z | _) h
  · exact image z (List.mem_map.mpr ⟨.inl (.inl z), h, rfl⟩)
  · trivial

/-- Install the guessed entry and run the deterministic evaluator. The output is compared
with one so its Boolean law can be used directly with `TorusEntryAddresses.accept_mass`.
The first three header slots are reserved for the preceding deterministic stage. -/
theorem exists_torusEntry_guess_pipeline :
    ∃ (r : ℕ) (test : Code .exact (2 + (11 + r))) (out : Fin (2 + (11 + r)))
    (T sd se U : ℕ → ℕ), PolynomiallyBounded T ∧ PolynomiallyBounded sd ∧
    PolynomiallyBounded se ∧ PolynomiallyBounded U ∧
    ∀ {w addr dst table cfg R : ℕ} (pins : List Pin) (x : Data (2 + (11 + r)))
      (entry : (Fin R → Fin 2) → PublicTorusEntry),
    let n := pins.length
    let S := entryReservation n (sd n) (U n) (se (U n))
    let post := fun z : Data (2 + (11 + r)) => ∀ j, j < dst ∨ dst + S ≤ j → z.mem j = x.mem j
    x.regs (FrameHeader.ptr (11 + r)) = addr →
    Block.HoldsList (addr + 3) [dst, table, n] x.mem →
    table + 2 * n ≤ dst → Loop.Table x.mem table pins →
    (∀ a, Pin.read a ∈ pins → a < dst ∨ dst + n < a) →
    choiceCount pins = R →
    (∀ bits, wordsOfPins pins (List.ofFn bits) x.mem =
      (encPublicTorusEntry (entry bits)).map Bool.toNat) →
    addr + 6 < dst → x.mem (addr + 6) = cfg → cfg + 5 < dst →
    Block.HoldsList cfg [dst, entryDecodeBase dst n, sd n, entryRawBase dst n (sd n),
      entryEvalBase dst n (sd n) (U n), se (U n)] x.mem →
    Fits w (dst + S) →
    ExecRandLaw w test x post (14 * n + 17 + T n) R
      (fun z => decide (z.regs out = 1))
      ((PMF.uniformOfFintype (Fin R → Fin 2)).map
        (fun bits => (entry bits).raw.accepts)) ∧
    AtDepth R (codeComp w test x) := by
  obtain ⟨r, pipe, out, T, sd, se, U, ht, hs, he, hu, run⟩ := exists_torusEntry_from_frame
  let g : Fin 11 ↪ Fin (11 + r) := ⟨Fin.castAdd r, Fin.castAdd_injective ..⟩
  let b : Fin r ↪ Fin (11 + r) := ⟨Fin.natAdd 11, Fin.natAdd_injective ..⟩
  refine ⟨r, (code 3 g).seq (pipe b 6), Fin.natAdd 2 (b out), T, sd, se, U, ht, hs, he, hu, ?_⟩
  intro w addr dst table cfg R pins x entry n S post hp header sep ht read count image
    below ptr safe stored space
  subst R
  refine law_and_depth_seq g pins x hp header
    (space.of_le (by omega)) (space.of_le (by unfold S entryReservation; omega))
    sep ht read (pipe b 6) post
    (fun z => decide (z.regs (Fin.natAdd 2 (b out)) = 1))
    (fun bits => (entry bits).raw.accepts) ?_
  intro bits y hy fy
  have hl : (encPublicTorusEntry (entry bits)).length = n := by
    simpa only [n, length_wordsOfPins, List.length_map] using
      (congrArg List.length (image bits)).symm
  have h := run b 6 w dst cfg (entry bits) x.mem y
  dsimp only at h
  rw [hl, hy, ← image bits] at h
  obtain ⟨z, hz, hzOut, hzFrame⟩ := h fy below ptr safe stored space
  refine ⟨z, hz, hzFrame, ?_⟩
  simp [hzOut]

end Cslib.Circuits.Arithmetic.ParseTable
