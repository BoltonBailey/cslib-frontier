/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeClaimFieldTally
public import CslibFrontier.Computability.WordRAM.Trace.NativeMultiplicity
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Weight a continuation by a native field tally

## Main definitions

* `branchCode` reads the field tables, tallies the scalar claims and branches
  with the resulting natural multiplicity.

## Main results

* `branchCode_length` gives the size of the assembled block.
* `branchCode_weight` gives its contribution in any additive monoid.
  The gate depth can depend on the range of the coordinate instead of the number
  of rows in the claim array.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier.FixedClaimFieldTally

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Jobs

/-- Tally the scalar claims, then branch with the computed multiplicity. -/
def branchCode {regs : ℕ} (bank : Fin 16 ↪ Fin regs) (draw : Fin regs) (pc entry : ℕ) :
    List (Jobs.Instruction .exact regs) :=
  (((code.rename bank).assemble pc).map Jobs.Instruction.native) ++
    multiplicityGate (bank result) draw (bank unitReg) (bank zeroReg)
      (pc + (code.rename bank).size) entry

/-- The multiplicity loop has constant code size, independent of the field. -/
theorem branchCode_length {regs : ℕ} (bank : Fin 16 ↪ Fin regs) (draw : Fin regs) (pc entry : ℕ) :
    (branchCode bank draw pc entry).length = code.size + 7 := by
  simp only [branchCode, multiplicityGate, List.length_append, List.length_map,
    Code.length_assemble, Code.size_rename, List.length_cons, List.length_nil]

/-- The field tally multiplies the weight of any continuation on a disjoint
register bank by the computed field coordinate. -/
theorem branchCode_weight {p : ℕ}
    {M : Type*} [AddMonoid M] {K : Type*} [Field K] [Fintype K]
    {w regs rE pc entryPc fuel budget depth : ℕ}
    (program : List (Jobs.Instruction .exact regs)) (x : Data regs)
    (f : Option (JobPath regs) → M) (value : M)
    (tallyBank : Fin 16 ↪ Fin regs) (draw : Fin regs)
    (cfg : TallyCfg) (cfgPtr : ℕ)
    (enc : K ≃ Fin (Fintype.card K)) (φ : K → ZMod p) (s : Fin cfg.K → K)
    (entryBank : Fin rE → Fin regs)
    (hPlaced : Cslib.Program.Contains program pc
      (branchCode tallyBank draw pc entryPc))
    (hCfgReg : x.regs (tallyBank cfgReg) = cfgPtr)
    (hStored : Block.HoldsList cfgPtr cfg.words x.mem)
    (hqEq : cfg.q = Fintype.card K)
    (honeEq : cfg.oneCode = (enc 1).val)
    (hScRead : ∀ i : Fin cfg.K, x.mem (cfg.scalarsPtr + i.val) = (enc (s i)).val)
    (tables : CompressorFieldTally.Tables enc φ x.mem cfg.powPtr cfg.mulPtr cfg.phiPtr)
    (hCfgFit : Fits w (cfgPtr + 8))
    (hPowFit : Fintype.card K * Fintype.card K + cfg.powPtr ≤ 2 ^ w)
    (hMulFit : Fintype.card K * Fintype.card K + cfg.mulPtr ≤ 2 ^ w)
    (hPhiFit : Fintype.card K + cfg.phiPtr ≤ 2 ^ w)
    (hCAFit : Fits w (cfg.cABase + cfg.K * cfg.J))
    (hScFit : Fits w (cfg.scalarsPtr + cfg.K))
    (hSumFit : ∀ i : Fin cfg.K,
      Fits w (∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val)))
    (hDraw : tallyBank result ≠ draw)
    (hOne : tallyBank unitReg ≠ draw) (hZero : tallyBank zeroReg ≠ draw)
    (hEntryDraw : ∀ i, entryBank i ≠ draw)
    (hBanks : ∀ i j, tallyBank i ≠ entryBank j)
    (hClock : ticks cfg.K cfg.J + 5 * depth + 3 + budget ≤ fuel)
    (hreject : f (some ⟨.halt 0, []⟩) = 0)
    (hnext : ∀ (z : Data regs) (t : ℕ), budget ≤ t → z.comap entryBank = x.comap entryBank →
      jobMass w program f t entryPc z = value) :
    let count := (φ (∏ i : Fin cfg.K,
      s i ^ ∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val))).val
    Fits w (count + 1) → count ≤ 2 ^ depth → jobMass w program f fuel pc x = count • value := by
  intro count fit bound
  let branchPc := pc + (code.rename tallyBank).size
  have hGate : Cslib.Program.Contains program branchPc
      (multiplicityGate (tallyBank result) draw (tallyBank unitReg) (tallyBank zeroReg)
        branchPc entryPc) := by
    simpa only [List.length_map, Code.length_assemble, branchPc] using hPlaced.append_right
  obtain ⟨a, ⟨extra, hExtra, ha⟩, haMem, haVal, hu, hz⟩ :=
    exec_field enc φ cfg cfgPtr (x.comap tallyBank) s hCfgReg hStored hqEq honeEq hScRead tables
      hCfgFit hPowFit hMulFit hPhiFit hCAFit hScFit hSumFit
  let y := a.extend tallyBank x
  have hScan : Emission w program ⟨pc, x⟩ ⟨branchPc, y⟩ extra [] :=
    Emission.assemble (ha.rename tallyBank.injective) hPlaced.append_left
  have hy (r) := Data.extend_regs_of_eq tallyBank.injective a x r (tallyBank r) rfl
  simp only [Data.comap_mem] at haVal
  have hval : Fits w (y.regs (tallyBank result) + 1) ∧ y.regs (tallyBank result) ≤ 2 ^ depth := by
    rw [(hy result).trans haVal]
    exact ⟨fit, bound⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show extra ≤ fuel by omega)
  unfold count
  rw [jobMass.of_emission f t hScan, ← (hy result).trans haVal]
  refine multiplicityGate_weight y depth t budget f value hGate ((hy unitReg).trans hu)
    ((hy zeroReg).trans hz) hDraw hOne hZero
    hval.1 hval.2
    (by omega) hreject fun z time ht hm hr => hnext z time ht (Data.ext (funext fun j =>
      (hr _ (hBanks result j).symm (hEntryDraw j)).trans
        (Data.extend_regs_of_forall_ne a x _ (fun i => hBanks i j))) (hm.trans haMem))

end Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier.FixedClaimFieldTally
