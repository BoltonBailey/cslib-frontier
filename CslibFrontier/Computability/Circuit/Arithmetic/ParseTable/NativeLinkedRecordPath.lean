/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordClock
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordGuess
public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.Continuation
import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.FreeDiagram
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordPath
import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords.Checked

/-!
# One native coefficient path for the linked processor rectangle

The program first draws each linked bit and writes it in both processor positions. It then
reuses the consumed endpoint tape area for its native parse-certificate array. The final
coefficient count is a single count of completed public slots, with no outer linker sum.

## Main results

* `traceCount_eq_of_install` counts joint witnesses for an installed wiring.
* `coeff_eq_traceCount_of_install` recovers the coefficient of an installed wiring from the
  accepting paths.
* `coeff_eq_completed` specializes it to a matching diagram.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.Probability NativeVerifier
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords

private def tailCode : Code .exact 105 := PackedWords.checked NativeVerifier.code
private abbrev tailOut : Fin 105 := Fin.castAdd 8 (13 : Fin 97)

/-- The fixed native program draws both the actual links and the raw parse certificates. -/
def program : WordRAM.Program .exact 115 := (linked tailCode).program (Fin.castAdd 10 tailOut)

private def tailInput (w s n k p : ℕ) (mem : ℕ → ℕ) : Data 105 :=
  PackedWords.checkedInput w 0 (p * k * 6)
    (NativeVerifier.initial (packedLayout s n k p) s n k p mem)

/-- Initialize the coefficient checker, raw word generator and linker registers all at once. -/
def start (w s n k p links src : ℕ) (mem : ℕ → ℕ) : Data 115 :=
  linkedInput src links (packedLayout s n k p).wires n (tailInput w s n k p mem)

/-- Link generation adds a single linear pass over the physical matching tape. -/
@[expose] def pathTicks (w s n k p links : ℕ) : ℕ :=
  LinkerWords.ticks links + NativeVerifier.pathTicks w s n k p

private def withoutFreeSites {p n links : ℕ} (D : Diagram p n links) :
    FreeDiagram p n links 0 :=
  ⟨D, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩

/-- A well-formed matching uses at most one link per two physical slots. -/
theorem links_le {p n links : ℕ} (D : Diagram p n links) : links * 2 ≤ p * n := by
  simpa only [Nat.add_zero, Nat.mul_comm 2 links] using
    (withoutFreeSites D).two_mul_links_add_free_le

/-- The linker tape fits in the as yet unguessed certificate interval. -/
theorem endpoint_tape_le {p n links : ℕ} (D : Diagram p n links) :
    4 * links ≤ p * (2 * n - 1) * 6 :=
  (withoutFreeSites D).endpoint_tape_le

/-- The unweighted count of one native program on canonical public slots. -/
@[expose] noncomputable def traceCount (w s n k p links src clock : ℕ) (mem : ℕ → ℕ)
    (wanted : Bool) : ℕ :=
  ∑ slots : Fin clock → Cslib.WordRAM.RegisterTrace.BinaryChoice.Slot w,
    (replay w program clock slots (.running ⟨0, start w s n k p links src mem⟩)).elim 0
      (fun c => if c.accepts = wanted then 1 else 0)

private theorem tailInput_replace_mem (w s n k p : ℕ) (mem mem' : ℕ → ℕ) :
    (⟨(tailInput w s n k p mem).regs, mem'⟩ : Data 105) = tailInput w s n k p mem' := by
  unfold tailInput
  rw [← NativeVerifier.initial_replace_mem (packedLayout s n k p) s n k p mem mem']
  rfl

/-- Initializing the linker and verifier preserves the supplied memory. -/
theorem start_mem (w s n k p links src : ℕ) (mem : ℕ → ℕ) :
    (start w s n k p links src mem).mem = mem := by
  rfl

/-- The public linker and verifier registers are independent of the initial memory. -/
theorem start_replace_mem (w s n k p links src : ℕ) (mem mem' : ℕ → ℕ) :
    (⟨(start w s n k p links src mem).regs, mem'⟩ : Data 115) =
      start w s n k p links src mem' := by
  unfold start
  rw [← tailInput_replace_mem w s n k p mem mem']
  rfl

private theorem wire_end_fit {w s n k p : ℕ} (h : Fits w (space s n k p)) :
    Fits w ((packedLayout s n k p).wires + p * n) :=
  h.of_le (packedLayout_query_le_space s n k p)

private theorem span_fit {w s n k p : ℕ} (h : Fits w (space s n k p)) :
    Fits w (counterSpan (n * 2) s n) :=
  h.of_le (by rw [space_eq]; omega)

/-- At the actual certificate length the workspace bounds the record stride. -/
theorem stride_fit_of_space {w s n p : ℕ} (h : Fits w (space s n (2 * n - 1) p)) :
    Fits w (6 * (2 * n - 1)) := by
  have span : n * 2 + (n + 1) ≤ counterSpan (n * 2) s n := by
    refine Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)) ?_
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
    exact Nat.le_mul_of_pos_right _ (by positivity)
  apply h.of_le
  rw [space_eq]
  omega

/-- The packed workspace and the record stride bound the initial registers.
The supplied memory can already contain a linker tape before the wires. -/
theorem start_bounded {w s n k p : ℕ} (mem : ℕ → ℕ) (src links : ℕ)
    (hp : Fits w p) (hc : Fits w (space s n k p)) (hstride : Fits w (6 * k))
    (hmem : ∀ j, Fits w (mem j)) (hsep : src + 4 * links ≤ (packedLayout s n k p).wires) :
    (start w s n k p links src mem).Bounded w := by
  obtain ⟨_, _, _, hn⟩ := counterSpan_fits_dimensions (span_fit hc)
  have one : Fits w 1 := hn.of_le (by omega)
  exact linkedInput_bounded src _ _ hsep ((wire_end_fit hc).of_le (Nat.le_add_right ..))
    (hn.of_le (by omega)) one
    (PackedWords.checkedInput_bounded _ (initial_bounded mem hp hc hstride hmem)
      (fits_zero w) (records_fit hc) one)

open Classical in
private theorem suffix_exec {w s n k p : ℕ} {ι : Type}
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) {before : ℕ → ℕ}
    (words : Fin p → Fin n → Bool) (endpoint : ι → LinkerWords.Slot p n)
    (hp : Fits w p) (hc : Fits w (space s n k p))
    (hwire : ∀ i j, before (address (packedLayout s n k p).wires (i, j)) = (words i j).toNat)
    (hkeep : ∀ {a}, a ∉ Set.range (address (packedLayout s n k p).wires ∘ endpoint) →
      before a = mem a)
    (hquery : ∀ a, mem ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) = ν a) :
    let x : Data 105 := ⟨(tailInput w s n k p mem).regs, before⟩
    ExecRandLaw w tailCode x
      (fun y => y.regs tailOut ≤ 1)
      (PackedWords.ticks w (p * k * 6) + NativeVerifier.ticks s n k p) (w * (p * k * 6))
      (fun y => decide (y.regs tailOut = 1))
      ((PMF.uniformOfFintype (Fin (p * k * 6) → BitString w)).map fun z =>
        decide (Matches (rawWords (certificateEquiv p k w z)) words ν)) ∧
    AtDepth (w * (p * k * 6)) (codeComp w tailCode x) := by
  classical
  let L := packedLayout s n k p
  let x := NativeVerifier.initial L s n k p before
  let accepts (z : Fin (p * k * 6) → BitString w) :=
    decide (Matches (rawWords (certificateEquiv p k w z)) words ν)
  have hq (a : Param (n * 2) s n) :
      before (L.query + (counterIndex (n * 2) s n a).val) = ν a := by
    rw [hkeep ?_, hquery]
    rintro ⟨u, hu⟩
    exact (address_lt L.wires (endpoint u)).not_ge
      ((Nat.le_add_right L.query _).trans_eq hu.symm)
  have run (z : Fin (p * k * 6) → BitString w) : ∃ y,
      ExecWithin w NativeVerifier.code ⟨x.regs, PackedWords.install x.mem 0 z⟩ y
        (NativeVerifier.ticks s n k p) ∧ y.regs 13 = (accepts z).toNat := by
    obtain ⟨y, check, verdict, -⟩ := NativeVerifier.exec_installed (certificateEquiv p k w z)
      words ν before hp hc hwire hq
    simp only [installCertificate, Equiv.symm_apply_apply] at check
    exact ⟨y, check, verdict⟩
  obtain ⟨hlaw, hd⟩ := PackedWords.checked_exec NativeVerifier.code (13 : Fin 97) w 0
    (p * k * 6) (NativeVerifier.ticks s n k p) x accepts
    (by simpa only [Nat.zero_add] using records_fit hc) run
  rw [tailInput_replace_mem w s n k p mem before]
  exact ⟨hlaw, hd⟩

/-- A linker that installs the prescribed memory image for each bit assignment contributes one
completed path per assignment and raw certificate. Only the resulting wires and the preservation
of non-endpoint cells are used by the suffix. -/
theorem traceCount_eq_of_install {w s n k p links : ℕ} {ι : Type} {P : Data 10 → Prop}
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) (src clock : ℕ)
    (word : BitString links → Fin p → Fin n → Bool) (endpoint : ι → LinkerWords.Slot p n)
    (frame : BitString links → ℕ → ℕ)
    (hp : Fits w p) (hc : Fits w (space s n k p)) (hstride : Fits w (6 * k))
    (hmem : ∀ j, Fits w (mem j))
    (hsep : src + 4 * links ≤ (packedLayout s n k p).wires)
    (hquery : ∀ a, mem ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) = ν a)
    (ht : pathTicks w s n k p links ≤ clock) (wanted : Bool) :
    let base := (packedLayout s n k p).wires
    let init := LinkerWords.initial src links base n mem
    (ExecRandLaw w LinkerWords.code init P (LinkerWords.ticks links) links (·.mem)
        ((PMF.uniformOfFintype (BitString links)).map frame) ∧
      AtDepth links (codeComp w LinkerWords.code init)) →
    (∀ bits i j, frame bits (address base (i, j)) = (word bits i j).toNat) →
    (∀ bits {a}, a ∉ Set.range (address base ∘ endpoint) → frame bits a = mem a) →
    traceCount w s n k p links src clock mem wanted = Nat.card
      {ab : BitString links × RawCertificate p k w //
        Matches (rawWords ab.2) (word ab.1) ν ↔ wanted = true} := by
  classical
  intro base init linker wires keep
  let e := certificateEquiv p k w
  let accept (bits : BitString links) (z : Fin (p * k * 6) → BitString w) :=
    decide (Matches (rawWords (e z)) (word bits) ν)
  have hcard : Fintype.card (Fin (p * k * 6) → BitString w) = 2 ^ (w * (p * k * 6)) := by
    rw [Fintype.card_fun, BitString.card, Fintype.card_fin, ← pow_mul]
  have bounded := start_bounded mem src links hp hc hstride hmem hsep
  have hh := count_of_install tailCode tailOut w src base
    (PackedWords.ticks w (p * k * 6) + NativeVerifier.ticks s n k p) (w * (p * k * 6))
    (w * (p * k * 6)) clock (tailInput w s n k p mem) accept hcard frame linker bounded
    ((Nat.add_assoc ..).le.trans ht) (fun bits => by
      obtain ⟨he, hd⟩ := suffix_exec ν mem (word bits) endpoint hp hc
        (wires bits) (keep bits) hquery
      exact ⟨he, hd⟩) wanted
  unfold traceCount program start
  refine hh.trans (Nat.card_congr ?_)
  refine ((Equiv.refl _).prodCongr e).subtypeEquiv (fun z => ?_)
  cases wanted <;> simp [accept]

/-- At the actual certificate length, the wiring coefficient of a linker that installs the
prescribed memory image for each bit assignment is the number of accepting native paths. -/
theorem coeff_eq_traceCount_of_install {w s n p links : ℕ} {ι : Type} {P : Data 10 → Prop}
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) (src clock : ℕ)
    (word : BitString links → Fin p → Fin n → Bool) (endpoint : ι → LinkerWords.Slot p n)
    (frame : BitString links → ℕ → ℕ)
    (hp : Fits w p) (hc : Fits w (space s n (2 * n - 1) p)) (hmem : ∀ j, Fits w (mem j))
    (hsep : src + 4 * links ≤ (packedLayout s n (2 * n - 1) p).wires)
    (hquery : ∀ a, mem ((packedLayout s n (2 * n - 1) p).query +
      (counterIndex (n * 2) s n a).val) = ν a)
    (ht : pathTicks w s n (2 * n - 1) p links ≤ clock) :
    let base := (packedLayout s n (2 * n - 1) p).wires
    let init := LinkerWords.initial src links base n mem
    (ExecRandLaw w LinkerWords.code init P (LinkerWords.ticks links) links (·.mem)
        ((PMF.uniformOfFintype (BitString links)).map frame) ∧
      AtDepth links (codeComp w LinkerWords.code init)) →
    (∀ bits i j, frame bits (address base (i, j)) = (word bits i j).toNat) →
    (∀ bits {a}, a ∉ Set.range (address base ∘ endpoint) → frame bits a = mem a) →
    (wiringPolynomial s word).coeff ν =
      (traceCount w s n (2 * n - 1) p links src clock mem true : ℤ) := by
  intro base init linker wires keep
  obtain ⟨_, hm, hs, _⟩ := counterSpan_fits_dimensions (span_fit hc)
  rw [traceCount_eq_of_install ν mem src clock word endpoint frame hp hc (stride_fit_of_space hc)
      hmem hsep hquery ht true linker wires keep,
    coeff_eq_card_matches w hm.le (lt_trans (Nat.lt_succ_self _) hs)]
  simp only [iff_true]

/-- Coefficient extraction is one count of completed runs of the fixed linked program. The
input carries the actual endpoint tape, literal unpaired processor slots, and the dense query. -/
theorem coeff_eq_completed {w s n p links : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) (src clock : ℕ)
    (hp : Fits w p) (hc : Fits w (space s n (2 * n - 1) p))
    (hmem : ∀ j, Fits w (mem j))
    (htape : EndpointTape D src mem)
    (hsep : src + 4 * links ≤ (packedLayout s n (2 * n - 1) p).wires)
    (hlit : LiteralTape D (packedLayout s n (2 * n - 1) p).wires mem)
    (hquery : ∀ a, mem ((packedLayout s n (2 * n - 1) p).query +
      (counterIndex (n * 2) s n a).val) = ν a)
    (ht : pathTicks w s n (2 * n - 1) p links ≤ clock) :
    (wiringPolynomial s (word D)).coeff ν =
      (traceCount w s n (2 * n - 1) p links src clock mem true : ℤ) :=
  coeff_eq_traceCount_of_install ν mem src clock (word D) D.endpoint (install D _ mem)
    hp hc hmem hsep hquery ht (LinkerWords.exec D w src _ mem hsep (wire_end_fit hc) htape)
    (install_word D _ mem hlit) (install_unlinked D _ mem)

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

end
