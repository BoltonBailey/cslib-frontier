/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Starting the native matrix tally from its header

A pointer in the caller's configuration names nine words that initialize the scan.
The tally uses its own register bank. The continuation observes the same entry
registers and memory on every successful path.

## Main results

* `branchCode_length` gives the space occupied by setup followed by the scan.
* `branchCode_weight` charges setup and multiplies the continuation by the path count
  for the low bits of the counter sums.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Jobs

variable {s d b width J base ca cfg w r : ℕ}

/-- Nine configuration words for the matrix tally in the order read by setup. -/
@[expose] def scanHeader (s J ca base b width : ℕ) (j : Fin d) : List ℕ :=
  [ca, J, ca + s * J, d, j.val, base, width, b, width * (d * d)]

/-- If both intervals fit the public word, so do all
nine header words and all serialized bits. A nonempty catalog and a positive bit count ensure the
matrix stride is bounded by the table length. -/
theorem scanWords_fit (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (j : Fin d)
    (hs : 0 < s) (hb : 0 < b) (hw : 0 < width)
    (hc : Fits w (ca + s * J)) (hf : Fits w (base + (tableWords rows b width).length)) :
    (∀ v ∈ scanHeader s J ca base b width j, Fits w v) ∧
      ∀ v ∈ tableWords rows b width, Fits w v := by
  rw [length_tableWords_stride] at hf
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  have stride := hf.of_le ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hs hb)).trans
    (Nat.le_add_left ..))
  have dim := stride.of_le ((Nat.le_mul_of_pos_right d hd).trans
    (Nat.le_mul_of_pos_left _ hw))
  have bits : Fits w b := hf.of_le (((Nat.le_mul_of_pos_left b hs).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos hw (Nat.mul_pos hd hd)))).trans (Nat.le_add_left ..))
  refine ⟨?_, fun v hv => bits.of_le ((le_one_of_mem_tableWords rows hv).trans hb)⟩
  simp only [scanHeader, List.forall_mem_cons]
  exact ⟨hc.of_le (Nat.le_add_right ..),
    hc.of_le ((Nat.le_mul_of_pos_left _ hs).trans (Nat.le_add_left ..)), hc,
    dim, dim.of_le j.isLt.le, hf.of_le (Nat.le_add_right ..),
    stride.of_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos hd hd)), bits, stride, nofun⟩

private abbrev headerReg : Fin 19 := 0
private abbrev dimReg : Fin 19 := 1
private abbrev oneReg : Fin 19 := 3
private abbrev zeroReg : Fin 19 := 4
private abbrev stateReg : Fin 19 := 5
private abbrev baseReg : Fin 19 := 6
private abbrev widthReg : Fin 19 := 7
private abbrev claimReg : Fin 19 := 10
private abbrev endReg : Fin 19 := 11
private abbrev bitsReg : Fin 19 := 14
private abbrev strideReg : Fin 19 := 15
private abbrev twoReg : Fin 19 := 16
private abbrev targetReg : Fin 19 := 17
private abbrev jobReg : Fin 19 := 18

private def first : Code .exact 19 := ram_exact[
  oneReg ← #1; zeroReg ← #0; twoReg ← #2;
  claimReg ← *headerReg;
  headerReg ← headerReg + oneReg; jobReg ← *headerReg;
  headerReg ← headerReg + oneReg; endReg ← *headerReg;
  headerReg ← headerReg + oneReg; dimReg ← *headerReg
]

private def second : Code .exact 19 := ram_exact[
  headerReg ← headerReg + oneReg; stateReg ← *headerReg; targetReg ← stateReg;
  headerReg ← headerReg + oneReg; baseReg ← *headerReg;
  headerReg ← headerReg + oneReg; widthReg ← *headerReg;
  headerReg ← headerReg + oneReg; bitsReg ← *headerReg;
  headerReg ← headerReg + oneReg; strideReg ← *headerReg
]

/-- Follow the pointer at offset three of the tally header to the scan configuration. -/
private def resolveHeader : Code .exact 19 := ram_exact[
  oneReg ← #3; headerReg ← headerReg + oneReg; headerReg ← *headerReg
]

/-- Resolve the configuration pointer and initialize the scan input registers. -/
private def prepare : Code .exact 19 := .seq resolveHeader (.seq first second)

private theorem exec_header (x : Data 19) (j : Fin d)
    (hcfg : x.regs 0 = cfg) (hf : Fits w (cfg + 8))
    (h : ∀ k < 9, x.mem (cfg + k) = (scanHeader s J ca base b width j).getD k 0) :
    ∃ y, ExecWithin w (.seq first second) x y 21 ∧ y.mem = x.mem ∧
      y.regs 1 = d ∧ y.regs 3 = 1 ∧ y.regs 4 = 0 ∧ y.regs 5 = j.val ∧ y.regs 6 = base ∧
      y.regs 7 = width ∧ y.regs 10 = ca ∧ y.regs 11 = ca + s * J ∧ y.regs 18 = J ∧
      y.regs 14 = b ∧ y.regs 15 = width * (d * d) ∧ y.regs 16 = 2 ∧ y.regs 17 = j.val := by
  wram_exec (disch := apply hf.of_le; omega) [first, second, hcfg]
  wram_simp [hcfg, Nat.add_assoc, h, show x.mem cfg = ca from h 0 (by decide)]
  simp [scanHeader, List.getD]

/-- Fixed code for the setup and all the scalar rows. -/
def branchCode (bank : Fin 19 ↪ Fin r) (pc entry : ℕ) : List (Jobs.Instruction .exact r) :=
  (((prepare.rename bank).assemble pc).map Jobs.Instruction.native) ++
    matrixScan bank (pc + (prepare.rename bank).size) entry

/-- Setup is followed by the fixed 45-instruction scan. -/
theorem branchCode_length (bank : Fin 19 ↪ Fin r) (pc entry : ℕ) :
    (branchCode bank pc entry).length = 69 := by
  rw [branchCode, List.length_append, List.length_map, Code.length_assemble, length_matrixScan,
    Code.size_rename]
  rfl

/-- The matrix tally multiplies the weight of a continuation on a disjoint
register bank by the number of paths through the selected matrices. -/
theorem branchCode_weight {M : Type*} [AddCommMonoid M] {rE pc entryPc fuel budget top : ℕ}
    (program : List (Jobs.Instruction .exact r)) (x : Data r)
    (f : Option (JobPath r) → M) (value : M)
    (bank : Fin 19 ↪ Fin r) (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ))
    (j : Fin d) (t : Fin s → ℕ)
    (entryBank : Fin rE → Fin r)
    (hPlaced : Cslib.Program.Contains program pc (branchCode bank pc entryPc))
    (hcfg : x.regs (bank 0) = top) (htop : Fits w (top + 3))
    (hptr : x.mem (top + 3) = cfg) (hf : Fits w (cfg + 8))
    (h : ∀ k < 9, x.mem (cfg + k) = (scanHeader s J ca base b width j).getD k 0)
    (hrows : TableFits rows b width)
    (htab : Fits w (base + (tableWords rows b width).length))
    (hca : Fits w (ca + s * J)) (hfit : ∀ i, Fits w (t i))
    (hread : ∀ k, ∀ hk : k < (tableWords rows b width).length,
      x.mem (base + k) = (tableWords rows b width)[k])
    (ht : ∀ i : Fin s, (∑ l : Fin J, x.mem (ca + i.val * J + l.val)) = t i)
    (hBanks : ∀ i k, bank i ≠ entryBank k)
    (hClock : 24 + scanClock s J b d width + budget ≤ fuel)
    (hreject : f (some ⟨.halt 0, []⟩) = 0)
    (hnext : ∀ (z : Data r) (l : ℕ), budget ≤ l → z.comap entryBank = x.comap entryBank →
      jobMass w program f l entryPc z = value) :
    jobMass w program f fuel pc x =
      paths (List.ofFn fun i => select (rows i) (t i)).flatten j j • value := by
  let branchPc := pc + (prepare.rename bank).size
  have hGate : Cslib.Program.Contains program branchPc (matrixScan bank branchPc entryPc) := by
    simpa only [List.length_map, Code.length_assemble, branchPc] using hPlaced.append_right
  have hLoad : ∃ y, ExecWithin w resolveHeader (x.comap bank) y 3 ∧ y.mem = x.mem ∧
      y.regs 0 = cfg := by
    wram_exec (disch := apply htop.of_le; omega) [resolveHeader, Data.comap_regs, hcfg]
    wram_simp [Data.comap_regs, Data.comap_mem, hcfg, hptr]
  obtain ⟨y₀, hy₀, hm₀, hc₀⟩ := hLoad
  obtain ⟨a, ha', haMem', a1, a3, a4, a5, a6, a7, a10, a11, a18, a14, a15,
    a16, a17⟩ := exec_header y₀ j hc₀ hf (by rw [hm₀]; exact h)
  have haMem := haMem'.trans hm₀
  obtain ⟨extra, hExtra, ha⟩ : ExecWithin w prepare (x.comap bank) a 24 := hy₀.seq ha'
  let y := a.extend bank x
  have hy : y.mem = x.mem := haMem
  have reg (k : Fin 19) : y.regs (bank k) = a.regs k :=
    Data.extend_regs_of_eq bank.injective a x _ _ rfl
  have init : ScanInput w bank y rows t j b width base ca J := by
    constructor <;> first
      | assumption
      | rwa [reg]
      | rwa [hy]
  have hSetup : Emission w program ⟨pc, x⟩ ⟨branchPc, y⟩ extra [] :=
    Emission.assemble (ha.rename bank.injective) hPlaced.append_left
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show extra ≤ fuel by omega)
  rw [Nat.add_comm extra, jobMass.of_emission f l hSetup]
  refine matrixScan_weight init l budget f value hGate (by omega) hreject ?_
  intro z time ht' hm hr
  have hzRegs : z.comap entryBank = x.comap entryBank := by
    refine Data.ext (funext fun k => ?_) (hm.trans hy)
    exact (hr _ (fun i => (hBanks i k).symm)).trans
      (Data.extend_regs_of_forall_ne a x _ (fun i => hBanks i k))
  exact hnext z time ht' hzRegs

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
