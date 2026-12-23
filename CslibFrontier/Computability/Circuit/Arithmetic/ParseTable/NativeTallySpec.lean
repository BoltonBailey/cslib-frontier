/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFieldBranch
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeMatrixTallyCartier

/-!
# A common continuation contract for native claim tallies

The job column chooses a program before it knows the claim dimensions or the field.
At each input, the tally multiplies the weight of the remaining computation by a
function of the claim row sums. The program size and the execution time play
different roles in this calculation.

## Main definitions

* `TallyCode` fixes the branch and its length for placement in the column program.
* `TallyCode.Spec` gives its execution budget and weight for one configuration.
* `fieldSpec` and `matrixSpec` supply the two implementations.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Jobs NativeFixedTallyCartier.FixedClaimFieldTally

/-- Instructions and register layout fixed independently of the input. -/
structure TallyCode (r : ℕ) where
  /-- Register holding the configuration pointer in the caller's register file. -/
  pointer : Fin r
  /-- Instructions at a given program counter and continuation address. -/
  branch : ℕ → ℕ → List (Jobs.Instruction .exact r)
  /-- Space needed for this stage in the assembled program. -/
  size : ℕ
  /-- Relocating the stage does not change its length. -/
  length : ∀ pc next, (branch pc next).length = size

variable {r e : ℕ}

/-- The continuation can see its own register bank and memory. The claim sums need
only fit at the invocation being evaluated. -/
structure TallyCode.Spec (block : TallyCode r) (entry : Fin e → Fin r)
    (w ptr base s J : ℕ) where
  /-- Multiplicity as a function of the row sums. -/
  eval : (Fin s → ℕ) → ℕ
  /-- Time before entering the continuation. -/
  time : ℕ
  /-- Header and tables required by this implementation. -/
  Ready : (ℕ → ℕ) → Prop
  /-- Factor the continuation weight out of the tally. -/
  weight : ∀ {M : Type*} [AddCommMonoid M] {pc next fuel budget : ℕ}
    (program : List (Jobs.Instruction .exact r)) (x : Data r) (t : Fin s → ℕ)
    (f : Option (JobPath r) → M) (value : M),
    Cslib.Program.Contains program pc (block.branch pc next) →
    x.regs block.pointer = ptr → Ready x.mem → (∀ i, Fits w (t i)) →
    (∀ i : Fin s, (∑ k : Fin J, x.mem (base + i.val * J + k.val)) = t i) →
    time + budget ≤ fuel → f (some ⟨.halt 0, []⟩) = 0 →
    (∀ (z : Data r) (l : ℕ), budget ≤ l → z.comap entry = x.comap entry →
      jobMass w program f l next z = value) →
    jobMass w program f fuel pc x = eval t • value

/-- Field product with a binary multiplicity gate. -/
@[expose] def fieldCode (bank : Fin 16 ↪ Fin r) (draw : Fin r) : TallyCode r where
  pointer := bank cfgReg
  branch := branchCode bank draw
  size := code.size + 7
  length := branchCode_length bank draw

/-- Use the number of rows as the gate depth when the coordinate is below that count. -/
@[expose] def fieldSpec {p : ℕ} {K : Type*} [Field K] [Fintype K]
    (bank : Fin 16 ↪ Fin r) (draw : Fin r) (entry : Fin e → Fin r)
    (w ptr : ℕ) (cfg : TallyCfg) (enc : K ≃ Fin (Fintype.card K))
    (φ : K → ZMod p) (s : Fin cfg.K → K) (small : ∀ x, (φ x).val < cfg.K)
    (free : ∀ i, bank i ≠ draw) (keep : ∀ i, entry i ≠ draw)
    (sep : ∀ i j, bank i ≠ entry j) :
    TallyCode.Spec (fieldCode bank draw) entry w ptr cfg.cABase cfg.K cfg.J where
  eval t := (φ (∏ i, s i ^ t i)).val
  time := ticks cfg.K cfg.J + 5 * cfg.K + 3
  Ready mem :=
    Block.HoldsList ptr cfg.words mem ∧ cfg.q = Fintype.card K ∧ cfg.oneCode = (enc 1).val ∧
    (∀ i : Fin cfg.K, mem (cfg.scalarsPtr + i.val) = (enc (s i)).val) ∧
    CompressorFieldTally.Tables enc φ mem cfg.powPtr cfg.mulPtr cfg.phiPtr ∧
    Fits w (ptr + 8) ∧ Fintype.card K * Fintype.card K + cfg.powPtr ≤ 2 ^ w ∧
    Fintype.card K * Fintype.card K + cfg.mulPtr ≤ 2 ^ w ∧
    Fintype.card K + cfg.phiPtr ≤ 2 ^ w ∧ Fits w (cfg.cABase + cfg.K * cfg.J) ∧
    Fits w (cfg.scalarsPtr + cfg.K)
  weight := by
    intro M inst pc next fuel budget program x t f value placed reg ready fit sums clock hr cont
    obtain ⟨hs, hq, hone, sc, tables, hf, hp, hm, hv, hca, hsc⟩ := ready
    have run := branchCode_weight (depth := cfg.K) program x f value bank draw cfg ptr enc φ s
      entry placed reg hs hq hone sc tables hf hp hm hv hca hsc
      (fun i => by rw [sums i]; exact fit i)
      (free _) (free _) (free _) keep sep clock hr cont
    simp only [sums] at run
    exact run (hsc.of_le ((small _).trans_le (Nat.le_add_left ..)))
      ((small _).le.trans (Nat.lt_two_pow_self (n := cfg.K)).le)

/-- Matrix lookup and path scan with a fixed instruction count. -/
@[expose] def matrixCode (bank : Fin 19 ↪ Fin r) : TallyCode r where
  pointer := bank 0
  branch := CompressorMatrix.branchCode bank
  size := 69
  length := CompressorMatrix.branchCode_length bank

open CompressorMatrix in
/-- The continuation multiplicity is the number of closed paths at the selected index. -/
@[expose] def matrixSpec {d s : ℕ} (bank : Fin 19 ↪ Fin r) (entry : Fin e → Fin r)
    (w ptr ca J cfg base b width : ℕ) (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ))
    (j : Fin d) (hrows : TableFits rows b width) (sep : ∀ i k, bank i ≠ entry k) :
    TallyCode.Spec (matrixCode bank) entry w ptr ca s J where
  eval t := paths (List.ofFn fun i => select (rows i) (t i)).flatten j j
  time := 24 + scanClock s J b d width
  Ready mem :=
    Fits w (ptr + 3) ∧ mem (ptr + 3) = cfg ∧ Fits w (cfg + 8) ∧
    Block.HoldsList cfg (scanHeader s J ca base b width j) mem ∧
    Fits w (base + (tableWords rows b width).length) ∧ Fits w (ca + s * J) ∧
    Block.HoldsList base (tableWords rows b width) mem
  weight := by
    intro M inst pc next fuel budget program x t f value placed reg ready fit sums clock hr cont
    obtain ⟨htop, hptr, hf, header, htab, hca, table⟩ := ready
    refine CompressorMatrix.branchCode_weight program x f value bank rows j t entry placed reg
      htop hptr hf ?_ hrows htab hca fit table.get sums sep clock hr cont
    intro i hi
    have len : i < (scanHeader s J ca base b width j).length := hi
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem len, Option.getD_some]
      using header.get i len

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail
