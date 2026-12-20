/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Multiword.Exact
public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Limbs
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Deterministic oversampling gadget layout and execution specs

Register layout, setup code, trial-check code, and deterministic `ExecWithin` specifications for
the parameterized oversampling rejection sampler `oversampleCode d a`, depending only on
`WordSize.Compile.Limbs` with zero probability imports.

## Main definitions

* `Cslib.WordRAM.WordSize.oversampleDigits`, `oversampleRegs`, `oversampleIn`, `oversampleOut`,
  `oversampleCode`, `oversampleSetupSteps`, `oversampleTrialSteps`, `oversampleFirstTrySteps`,
  `oversampleExpectedSteps`, `OversampleInv`.

## Main results

* `oversampleSetupCode_isRegOnly`, `oversampleCheckCode_isRegOnly`, `oversampleSetupCode_exec`,
  `oversampleCheckCode_exec`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_fits)
open Cslib.WordRAM.Multiword.Exact

/-- Number of uniform half-word digits sampled per trial: `d + 3 * a`. -/
abbrev oversampleDigits (d a : ℕ) : ℕ := d + 3 * a

/-! ## Section 2: Register layout and small register-only utilities -/

/-- Total physical registers used by `oversampleCode d a`. -/
abbrev oversampleRegs (d a : ℕ) : ℕ := 13 * d + 18 * a + 23

/-- Workspace size required by the embedded multiword arithmetic routines. -/
abbrev osWorkSize (d a : ℕ) : ℕ := divModRegs (oversampleDigits d a + 1) (d + 1)

/-- Contiguous slice of `len` registers starting at index `start`. -/
abbrev regSlice {n : ℕ} (start len : ℕ) (h : start + len ≤ n) : List (Fin n) :=
  List.ofFn fun k : Fin len => ⟨start + k.val, by omega⟩

/-- Scratch register storing `radix w₂ - 1` as the uniform-digit sampling bound. -/
abbrev osRadixPred (d a : ℕ) : Fin (oversampleRegs d a) :=
  ⟨divModRegs (oversampleDigits d a + 1) (d + 1), by grind⟩

/-- Loop-completion flag register (`1` once an unbiased sample is accepted). -/
abbrev oversampleDone (d a : ℕ) : Fin (oversampleRegs d a) :=
  ⟨divModRegs (oversampleDigits d a + 1) (d + 1) + 1, by grind⟩

/-- Constant-`0` register used by the oversampling rejection loop guard. -/
abbrev osZero (d a : ℕ) : Fin (oversampleRegs d a) :=
  ⟨divModRegs (oversampleDigits d a + 1) (d + 1) + 2, by grind⟩

/-- Little-endian `d`-limb input slice holding the inclusive upper bound `b` (preserved). -/
abbrev oversampleIn (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  List.ofFn fun k : Fin d => ⟨divModRegs (oversampleDigits d a + 1) (d + 1) + 3 + k.val, by grind⟩

/-- Scratch `(d + 1)`-limb slice storing the modulus `b + 1`. -/
abbrev osMod (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  regSlice (osWorkSize d a + 3 + d) (d + 1) (by grind)

/-- Scratch slice storing `q_max = ⌊radix w₂ ^ oversampleDigits / (b + 1)⌋`. -/
abbrev osQMax (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  regSlice (osWorkSize d a + 4 + 2 * d) (oversampleDigits d a + 1) (by grind)

/-- Scratch register slice holding the `oversampleDigits d a` sampled half-word digits. -/
abbrev osDraw (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  regSlice (osWorkSize d a + 5 + 3 * d + 3 * a) (oversampleDigits d a) (by grind)

private abbrev osQuot (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  regSlice (osWorkSize d a + 5 + 4 * d + 6 * a) (oversampleDigits d a + 1) (by grind)

/-- Little-endian `d`-limb output slice receiving the uniform remainder in `[0, b]`. -/
abbrev oversampleOut (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  List.ofFn fun k : Fin d =>
    ⟨divModRegs (oversampleDigits d a + 1) (d + 1) + 6 + 5 * d + 9 * a + k.val, by grind⟩

private abbrev workEmbed (d a m : ℕ) (hm : m ≤ osWorkSize d a) (k : Fin m) :
    Fin (oversampleRegs d a) :=
  ⟨k.val, by grind⟩

private theorem workEmbed_injective (d a m : ℕ) (hm : m ≤ osWorkSize d a) :
    Function.Injective (workEmbed d a m hm) := fun _ _ h => Fin.ext (by grind)

/-- Every contiguous `regSlice` has no duplicate registers. -/
theorem regSlice_nodup {n start len : ℕ} (h : start + len ≤ n) :
    (regSlice start len h).Nodup :=
  List.nodup_ofFn.mpr fun _ _ he => Fin.ext (by grind)

/-- Membership characterization for a contiguous `regSlice`. -/
theorem mem_regSlice_iff {n start len : ℕ} {h : start + len ≤ n} {i : Fin n} :
    i ∈ regSlice start len h ↔ start ≤ i.val ∧ i.val < start + len := by
  simp only [regSlice, List.mem_ofFn, Fin.ext_iff]
  exact ⟨fun ⟨k, hk⟩ => by grind, fun ⟨h1, h2⟩ => ⟨⟨i.val - start, by omega⟩, by grind⟩⟩

/-- Index bounds for elements of a contiguous `regSlice`. -/
theorem regSlice_bounds {n start len : ℕ} {h : start + len ≤ n} {i : Fin n}
    (hi : i ∈ regSlice start len h) : start ≤ i.val ∧ i.val < start + len :=
  mem_regSlice_iff.mp hi

/-- Identify `oversampleIn d a` with its underlying `regSlice`. -/
theorem oversampleIn_eq (d a : ℕ) :
    oversampleIn d a = regSlice (osWorkSize d a + 3) d (by grind) := rfl

/-- Identify `oversampleOut d a` with its underlying `regSlice`. -/
theorem oversampleOut_eq (d a : ℕ) :
    oversampleOut d a = regSlice (osWorkSize d a + 6 + 5 * d + 9 * a) d (by grind) := rfl

private theorem not_mem_workMap {d a m : ℕ} (hm : m ≤ osWorkSize d a) (ws : List (Fin m))
    {i : Fin (oversampleRegs d a)} (hi : osWorkSize d a ≤ i.val) :
    i ∉ ws.map (workEmbed d a m hm) := fun hmem => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hmem
  exact absurd (lt_of_lt_of_le k.isLt hm) (not_lt.mpr hi)

private theorem map_regs_bounds {n : ℕ} {ds : List (Fin n)} {x y : Data n} {lo hi : ℕ}
    (hds : ∀ i ∈ ds, lo ≤ i.val ∧ i.val < hi)
    (heq : ∀ i : Fin n, lo ≤ i.val → i.val < hi → y.regs i = x.regs i) :
    ds.map y.regs = ds.map x.regs :=
  List.map_congr_left fun i hmem => heq i (hds i hmem).1 (hds i hmem).2

/-- Bounded `oversampleIn d a` digits represent a value below `radix w₂ ^ d`. -/
theorem value_oversampleIn_lt {d a w₂ : ℕ} {x : Data (oversampleRegs d a)}
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    value (radix w₂) x (oversampleIn d a) < radix w₂ ^ d := by
  have h := Nat.ofDigits_lt_base_pow_length_of_pos
    ((oversampleIn d a).map x.regs) (List.forall_mem_map.mpr hin)
  simpa [value, List.length_map, List.length_ofFn, radix] using h

/-- Equal bounded values on `oversampleIn d a` imply equal digit register maps. -/
theorem in_map_eq_of_val {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) {x y : Data (oversampleRegs d a)}
    (hx : Bounded (radix w₂) x (oversampleIn d a)) (hy : Bounded (radix w₂) y (oversampleIn d a))
    (hval : value (radix w₂) y (oversampleIn d a) = value (radix w₂) x (oversampleIn d a)) :
    (oversampleIn d a).map y.regs = (oversampleIn d a).map x.regs :=
  Nat.ofDigits_inj_of_len_eq (one_lt_radix hw₂) (by simp)
    (List.forall_mem_map.mpr hy) (List.forall_mem_map.mpr hx) hval

private theorem value_pad_snoc {n β : ℕ} {x : Data n} {ds : List (Fin n)} {k : ℕ}
    (hlen : ds.length = k + 1) :
    value β x ds = value β x (ds.take k) + β ^ k * x.regs ds[k] := by
  have hsp : ds.take k ++ [ds[k]] = ds := by
    rw [← List.take_succ_eq_append_getElem (by omega), ← hlen, List.take_length]
  conv_lhs => rw [← hsp]
  rw [value, List.map_append, List.map_singleton, Nat.ofDigits_append, Nat.ofDigits_singleton,
    List.length_map, List.length_take_of_le (by omega : k ≤ ds.length)]
  rfl

private theorem work_disjoint_slice {d a m start len : ℕ} (hm : m ≤ osWorkSize d a)
    (hs : osWorkSize d a ≤ start) (he : start + len ≤ oversampleRegs d a) (ws : List (Fin m)) :
    List.Disjoint (ws.map (workEmbed d a m hm)) (regSlice start len he) :=
  List.disjoint_left.mpr fun _ hi₁ hi₂ =>
    not_mem_workMap hm ws (hs.trans (regSlice_bounds hi₂).1) hi₁

private theorem workReg_bounds {d a r s l : ℕ} (hm : r + 4 ≤ osWorkSize d a) {hs : s + l ≤ r}
    {i : Fin (oversampleRegs d a)}
    (hi : i ∈ (Multiword.Schoolbook.registers s l hs).map (workEmbed d a (r + 4) hm)) :
    4 + s ≤ i.val ∧ i.val < 4 + s + l := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  simpa [workEmbed] using Multiword.Schoolbook.registers_bounds hk

private theorem exec_copy_to_work {d a r s l start len w₂ : ℕ} (hm : r + 4 ≤ osWorkSize d a)
    (hs : s + l ≤ r) {hend : start + len ≤ oversampleRegs d a}
    (src : List (Fin (oversampleRegs d a))) (hsrc : src = regSlice start len hend)
    (hstart : osWorkSize d a ≤ start) (hlen : len = l) (x : Data (oversampleRegs d a)) :
    let e := workEmbed d a (r + 4) hm
    let ws := Multiword.Schoolbook.registers s l hs
    ∃ y, ExecWithin w₂ (copyCode src (ws.map e)) x y l ∧
      ws.map (y.comap e).regs = src.map x.regs ∧ y.mem = x.mem ∧
      ∀ i : Fin (oversampleRegs d a), i.val < 4 + s ∨ 4 + s + l ≤ i.val →
        y.regs i = x.regs i := by
  subst hsrc
  let e := workEmbed d a (r + 4) hm
  let ws := Multiword.Schoolbook.registers s l hs
  obtain ⟨y, hy, hmap, hmem, hf⟩ := exec_copyCode (w := w₂) (regSlice start len hend) (ws.map e)
    (by simp [ws, Multiword.Schoolbook.registers, hlen])
    ((Multiword.Schoolbook.nodup_registers s l hs).map (workEmbed_injective d a _ hm))
    (work_disjoint_slice hm hstart hend ws) x
  exact ⟨y, by simpa [ws, Multiword.Schoolbook.registers] using hy, by
      rw [List.map_map] at hmap
      exact hmap,
    hmem, fun i hi => hf i fun h => by grind [workReg_bounds hm h]⟩

private structure CopyPadWorkPost {d a r s l start len w₂ : ℕ} (hm : r + 4 ≤ osWorkSize d a)
    (hs : s + l ≤ r) {hend : start + len ≤ oversampleRegs d a}
    (src : List (Fin (oversampleRegs d a))) (x y : Data (oversampleRegs d a)) : Prop where
  exec : ExecWithin w₂ (copyPadCode src ((Multiword.Schoolbook.registers s l hs).map
    (workEmbed d a (r + 4) hm))) x y l
  bdd : Bounded (radix w₂) (y.comap (workEmbed d a (r + 4) hm))
    (Multiword.Schoolbook.registers s l hs)
  val : value (radix w₂) (y.comap (workEmbed d a (r + 4) hm))
    (Multiword.Schoolbook.registers s l hs) = value (radix w₂) x src
  mem : y.mem = x.mem
  frame : ∀ i : Fin (oversampleRegs d a), i.val < 4 + s ∨ 4 + s + l ≤ i.val →
    y.regs i = x.regs i

private theorem exec_copyPad_to_work {d a r s l start len w₂ : ℕ} (hm : r + 4 ≤ osWorkSize d a)
    (hs : s + l ≤ r) {hend : start + len ≤ oversampleRegs d a}
    (src : List (Fin (oversampleRegs d a))) (hsrc_eq : src = regSlice start len hend)
    (hstart : osWorkSize d a ≤ start) (hlen : len ≤ l) (x : Data (oversampleRegs d a))
    (hsrc : Bounded (radix w₂) x src) :
    ∃ y, CopyPadWorkPost (w₂ := w₂) (hend := hend) hm hs src x y := by
  subst hsrc_eq
  let e := workEmbed d a (r + 4) hm
  let ws := Multiword.Schoolbook.registers s l hs
  obtain ⟨y, hy, hb, hv, hrest⟩ := exec_copyPadCode (w := w₂) (regSlice start len hend)
    (ws.map e) (by simp [ws, Multiword.Schoolbook.registers, hlen])
    ((Multiword.Schoolbook.nodup_registers s l hs).map (workEmbed_injective d a _ hm))
    (work_disjoint_slice hm hstart hend ws) x hsrc
  exact ⟨y, by simpa [ws, Multiword.Schoolbook.registers] using hy,
    fun i hi => hb (e i) (List.mem_map_of_mem hi), by
      rw [value, List.map_map] at hv
      exact hv,
    hrest.1, fun i hi => hrest.2 i fun h => by grind [workReg_bounds hm h]⟩

private theorem exec_copy_from_work {d a m start len w₂ : ℕ} (hm : m ≤ osWorkSize d a)
    (ws : List (Fin m)) {hend : start + len ≤ oversampleRegs d a}
    (dst : List (Fin (oversampleRegs d a))) (hdst : dst = regSlice start len hend)
    (hstart : osWorkSize d a ≤ start) (hlen : ws.length = len) (x : Data (oversampleRegs d a)) :
    let e := workEmbed d a m hm
    ∃ y, ExecWithin w₂ (copyCode (ws.map e) dst) x y len ∧
      dst.map y.regs = (ws.map e).map x.regs ∧ y.mem = x.mem ∧
      ∀ i : Fin (oversampleRegs d a), i.val < start ∨ start + len ≤ i.val →
        y.regs i = x.regs i := by
  subst hdst
  let e := workEmbed d a m hm
  obtain ⟨y, hy, hmap, hmem, hf⟩ := exec_copyCode (w := w₂) (ws.map e) (regSlice start len hend)
    (by simp [hlen]) (regSlice_nodup _) (work_disjoint_slice hm hstart hend ws).symm x
  exact ⟨y, by simpa using hy, hmap, hmem,
    fun i hi => hf i fun h => by grind [regSlice_bounds h]⟩

private theorem exec_work_sub {d a m w T : ℕ} (hm : m ≤ osWorkSize d a)
    {c : Code .exact m} {x : Data (oversampleRegs d a)} {z : Data m}
    (hz : ExecWithin w c (x.comap (workEmbed d a m hm)) z T) :
    let y := z.extend (workEmbed d a m hm) x
    ExecWithin w (c.rename (workEmbed d a m hm)) x y T ∧ y.mem = z.mem ∧
      (∀ k : Fin m, y.regs (workEmbed d a m hm k) = z.regs k) ∧
      ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → y.regs i = x.regs i := by
  have hinj := workEmbed_injective d a m hm
  exact ⟨hz.rename hinj, rfl, fun k => hinj.extend_apply z.regs x.regs k,
    fun i hi => Function.extend_apply' z.regs x.regs i fun ⟨_, hk⟩ => by grind⟩

/-! ## Section 3: Gadget code definitions and deterministic specs -/

private theorem add_fits_work (d a : ℕ) : 3 * (d + 1) + 5 ≤ osWorkSize d a := by grind

private theorem lt_fits_work (d a : ℕ) : 2 * (oversampleDigits d a + 1) + 5 ≤ osWorkSize d a := by
  grind

private abbrev dmEmb (d a : ℕ) := workEmbed d a (osWorkSize d a) le_rfl
private abbrev addEmb (d a : ℕ) := workEmbed d a (3 * (d + 1) + 5) (add_fits_work d a)
private abbrev ltEmb (d a : ℕ) :=
  workEmbed d a (2 * (oversampleDigits d a + 1) + 5) (lt_fits_work d a)

private def radixPredSetup (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let e4 := workEmbed d a 4 (by grind)
  .seq ((radixSetupCode (r := 0)).rename e4) <|
  .seq (.op (.exactBin .sub (osRadixPred d a) (e4 Multiword.Workspace.base)
    (e4 Multiword.Workspace.carry))) <|
  .seq (.op (.const (osZero d a) 0)) <|
  .op (.const (oversampleDone d a) 0)

private def computeModPrepCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let e := addEmb d a
  .seq (copyPadCode (oversampleIn d a) ((binFlagLeft (d + 1)).map e)) <|
  .seq (.op (.const (e ⟨4 + (d + 1), by omega⟩) 1)) <|
  clearCode (((binFlagRight (d + 1)).map e).drop 1)

private def computeModCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let e := addEmb d a
  .seq (computeModPrepCode d a) <|
  .seq ((addCode (d + 1)).rename e) <|
  copyCode ((binFlagOut (d + 1)).map e) (osMod d a)

private def runDivModPrepCode (d a : ℕ) (topBit : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  let e := dmEmb d a
  let dvd := (divModDividend (K + 1) (d + 1)).map e
  .seq (if topBit = 1 then
      .seq (clearCode (dvd.take K)) (.op (.const (e ⟨4 + K, by grind⟩) 1))
    else copyPadCode (osDraw d a) dvd) <|
  copyCode (osMod d a) ((divModDivisor (K + 1) (d + 1)).map e)

private def runDivModCode (d a : ℕ) (topBit : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  .seq (runDivModPrepCode d a topBit) ((divModCode (K + 1) (d + 1)).rename (dmEmb d a))

/-- Deterministic setup phase computing `b + 1` and `qMax = β ^ K / (b + 1)`. -/
def oversampleSetupCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  .seq (radixPredSetup d a) <|
  .seq (computeModCode d a) <|
  .seq (runDivModCode d a 1) <|
  copyCode ((divModQuot (K + 1) (d + 1)).map (dmEmb d a)) (osQMax d a)

/-- Unrolled sequence of uniform digit draws into a list of registers. -/
@[expose] def sampleDigitsCode {n : ℕ} (boundReg : Fin n) : List (Fin n) → Code .exact n
  | [] => .skip
  | r :: rs => .seq (.rand r boundReg) (sampleDigitsCode boundReg rs)

private def compareQuotCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  let el := ltEmb d a
  .seq (copyCode (osQuot d a) ((cmpLeft (K + 1)).map el)) <|
  .seq (copyCode (osQMax d a) ((cmpRight (K + 1)).map el)) <|
  .seq ((ltCode (K + 1)).rename el) <|
  .op (.copy (oversampleDone d a) (el (cmpOut (K + 1))))

/-- Deterministic trial check computing quotient, remainder, and acceptance flag. -/
def oversampleCheckCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  let e := dmEmb d a
  .seq (runDivModCode d a 0) <|
  .seq (copyCode (((divModRem (K + 1) (d + 1)).take d).map e) (oversampleOut d a)) <|
  .seq (copyCode ((divModQuot (K + 1) (d + 1)).map e) (osQuot d a)) <|
  compareQuotCode d a

/-- One oversampling rejection trial: sample digits then run the check gadget. -/
@[expose] def oversampleTrialCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  .seq (sampleDigitsCode (osRadixPred d a) (osDraw d a)) (oversampleCheckCode d a)

/-- Full register-only oversampling rejection sampler looping until `oversampleDone d a ≠ 0`. -/
@[expose] def oversampleCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  .seq (oversampleSetupCode d a)
    (.loop (.eq (oversampleDone d a) (osZero d a)) (oversampleTrialCode d a))

/-- Worst-case instruction count of the setup phase of `oversampleCode d a`. -/
abbrev oversampleSetupSteps (d a : ℕ) : ℕ :=
  let K := oversampleDigits d a
  divModSteps (K + 1) (d + 1) + 2 * K + 8 * d + 25

/-- Worst-case instruction count of one trial of `oversampleCode d a`. -/
abbrev oversampleTrialSteps (d a : ℕ) : ℕ :=
  let K := oversampleDigits d a
  divModSteps (K + 1) (d + 1) + 9 * K + 2 * d + 11

/-- Worst-case instruction count when `oversampleCode d a` accepts on the first trial. -/
abbrev oversampleFirstTrySteps (d a : ℕ) : ℕ :=
  oversampleSetupSteps d a + oversampleTrialSteps d a + 4

/-- Unconditional width-uniform expected instruction bound for `oversampleCode d a` and every
`a : ℕ` (constant in `w₂` for fixed `d` and `a`, scaling with `divModSteps (d + 3 * a + 1) (d + 1)`,
using acceptance probability `> 1 / 2`). -/
abbrev oversampleExpectedSteps (d a : ℕ) : ℕ :=
  oversampleSetupSteps d a + 2 * (oversampleTrialSteps d a + 2) + 2

/-- Loop invariant preserved across setup and rejection trials of `oversampleCode`. -/
structure OversampleInv (d a w₂ b : ℕ) (baseMem : ℕ → ℕ)
    (z : Data (oversampleRegs d a)) : Prop where
  mem_eq : z.mem = baseMem
  radixPred_eq : z.regs (osRadixPred d a) = radix w₂ - 1
  zero_eq : z.regs (osZero d a) = 0
  in_bounded : Bounded (radix w₂) z (oversampleIn d a)
  in_val : value (radix w₂) z (oversampleIn d a) = b
  mod_bounded : Bounded (radix w₂) z (osMod d a)
  mod_val : value (radix w₂) z (osMod d a) = b + 1
  qMax_bounded : Bounded (radix w₂) z (osQMax d a)
  qMax_val : value (radix w₂) z (osQMax d a) = radix w₂ ^ oversampleDigits d a / (b + 1)

/-- Preserve `OversampleInv` across updates touching only registers outside the invariant band. -/
theorem oversampleInv_of_eq {d a w₂ b : ℕ} {baseMem : ℕ → ℕ}
    {x y : Data (oversampleRegs d a)} (hinv : OversampleInv d a w₂ b baseMem x)
    (hym : y.mem = x.mem)
    (heq : ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val →
      i.val < osWorkSize d a + 5 + 3 * d + 3 * a → i ≠ oversampleDone d a → y.regs i = x.regs i) :
    OversampleInv d a w₂ b baseMem y := by
  have hslice {s len : ℕ} (hs : osWorkSize d a + 3 ≤ s)
      (he : s + len ≤ osWorkSize d a + 5 + 3 * d + 3 * a)
      (hb : s + len ≤ oversampleRegs d a) : (regSlice s len hb).map y.regs =
        (regSlice s len hb).map x.regs :=
    map_regs_bounds (fun _ h => regSlice_bounds h) fun i _ _ =>
      heq i (by grind) (by grind) (by grind)
  have hin : (oversampleIn d a).map y.regs = (oversampleIn d a).map x.regs :=
    oversampleIn_eq d a ▸ hslice le_rfl (by omega) _
  have hmod : (osMod d a).map y.regs = (osMod d a).map x.regs := hslice (by omega) (by omega) _
  have hqm : (osQMax d a).map y.regs = (osQMax d a).map x.regs := hslice (by omega) (by grind) _
  exact ⟨hym.trans hinv.mem_eq,
    (heq _ (by grind) (by grind) (by grind)).trans hinv.radixPred_eq,
    (heq _ (by grind) (by grind) (by grind)).trans hinv.zero_eq,
    bounded_of_map_eq hin hinv.in_bounded, (value_of_map_eq hin).trans hinv.in_val,
    bounded_of_map_eq hmod hinv.mod_bounded, (value_of_map_eq hmod).trans hinv.mod_val,
    bounded_of_map_eq hqm hinv.qMax_bounded, (value_of_map_eq hqm).trans hinv.qMax_val⟩

/-- `oversampleSetupCode` uses only register instructions. -/
theorem oversampleSetupCode_isRegOnly (d a : ℕ) :
    IsRegOnlyCode (oversampleSetupCode d a) := by
  dsimp [oversampleSetupCode, radixPredSetup, computeModCode, computeModPrepCode, runDivModCode,
    runDivModPrepCode]
  exact ⟨⟨isRegOnlyCode_rename _ _ radixSetupCode_isRegOnlyCode, trivial, trivial, trivial⟩,
    ⟨⟨isRegOnly_copyPadCode _ _, trivial, isRegOnly_clearCode _⟩,
      isRegOnlyCode_rename _ _ (addCode_isRegOnlyCode _), isRegOnly_copyCode _ _⟩,
    ⟨⟨⟨isRegOnly_clearCode _, trivial⟩, isRegOnly_copyCode _ _⟩,
      isRegOnlyCode_rename _ _ (divModCode_isRegOnlyCode _ _)⟩,
    isRegOnly_copyCode _ _⟩

/-- `oversampleCheckCode` uses only register instructions. -/
theorem oversampleCheckCode_isRegOnly (d a : ℕ) :
    IsRegOnlyCode (oversampleCheckCode d a) := by
  dsimp [oversampleCheckCode, runDivModCode, runDivModPrepCode, compareQuotCode]
  exact ⟨⟨⟨isRegOnly_copyPadCode _ _, isRegOnly_copyCode _ _⟩,
      isRegOnlyCode_rename _ _ (divModCode_isRegOnlyCode _ _)⟩,
    isRegOnly_copyCode _ _, isRegOnly_copyCode _ _,
    ⟨isRegOnly_copyCode _ _, isRegOnly_copyCode _ _,
      isRegOnlyCode_rename _ _ (ltCode_isRegOnlyCode _), trivial⟩⟩

private theorem radixPredSetup_exec {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (oversampleRegs d a)) :
    ∃ y, ExecWithin w₂ (radixPredSetup d a) x y 8 ∧
      (y.regs (osRadixPred d a) = radix w₂ - 1 ∧ y.regs (osZero d a) = 0 ∧
        y.regs (oversampleDone d a) = 0) ∧
      y.mem = x.mem ∧
      ∀ i : Fin (oversampleRegs d a), osWorkSize d a + 3 ≤ i.val → y.regs i = x.regs i := by
  have hW : 4 ≤ osWorkSize d a := by grind
  obtain ⟨u, hu, hub, huc, hr⟩ := radixSetupCode_exec (r := 0) hw₂ (x.comap (workEmbed d a 4 hW))
  obtain ⟨h1, hm, hreg1, hfr⟩ := exec_work_sub hW hu
  have h1ex : ∃ y, ExecWithin w₂ ((radixSetupCode (r := 0)).rename (workEmbed d a 4 hW)) x y 5 ∧
      y = u.extend (workEmbed d a 4 hW) x := ⟨_, h1, rfl⟩
  refine WP.exists_execWithin ?_
  dsimp only [radixPredSetup]
  wram_call h1ex with _ rfl
  wram_exec [hreg1, hub, huc, (radix_fits hw₂).of_le (Nat.sub_le _ _), (one_lt_radix hw₂).le]
  exact ⟨⟨by grind, by grind, by grind⟩, hm.trans hr.1, fun i hi => by grind [hfr i (by omega)]⟩

private theorem computeMod_prepare {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (oversampleRegs d a))
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    ∃ u, ExecWithin w₂ (computeModPrepCode d a) x u (2 * d + 2) ∧
      (Bounded (radix w₂) (u.comap (addEmb d a)) (binFlagLeft (d + 1)) ∧
        Bounded (radix w₂) (u.comap (addEmb d a)) (binFlagRight (d + 1))) ∧
      (value (radix w₂) (u.comap (addEmb d a)) (binFlagLeft (d + 1)) =
          value (radix w₂) x (oversampleIn d a) ∧
        value (radix w₂) (u.comap (addEmb d a)) (binFlagRight (d + 1)) = 1) ∧
      (u.mem = x.mem ∧
        ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → u.regs i = x.regs i) := by
  let e := addEmb d a
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  obtain ⟨u1, hp1⟩ := exec_copyPad_to_work (w₂ := w₂) (add_fits_work d a)
    (s := 0) (l := d + 1) (by omega) (oversampleIn d a) (oversampleIn_eq d a) (by omega)
    (Nat.le_succ d) x hin
  let pR := e ⟨4 + (d + 1), by omega⟩
  obtain ⟨u3, hu3, hu3z, hm3, hu3f⟩ := exec_clearCode (w := w₂)
    (((binFlagRight (d + 1)).map e).drop 1) (u1.set pR 1)
  have hndrop {p : Fin (oversampleRegs d a)}
      (hp : p.val < 4 + (d + 1) + 1 ∨ osWorkSize d a ≤ p.val) :
      p ∉ ((binFlagRight (d + 1)).map e).drop 1 := fun hm => by
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hm
    have hv := congrArg Fin.val hke
    simp only [List.length_drop, List.length_map, List.getElem_drop, List.getElem_map,
      binFlagRight, Multiword.Schoolbook.registers, List.length_ofFn, List.getElem_ofFn,
      e, addEmb] at hk hv
    have := add_fits_work d a
    omega
  have hlm : (binFlagLeft (d + 1)).map (u3.comap e).regs =
      (binFlagLeft (d + 1)).map (u1.comap e).regs :=
    List.map_congr_left fun i hi => by
      have := Multiword.Schoolbook.registers_bounds hi
      grind [hu3f (e i) (hndrop (Or.inl (by grind)))]
  let r0 : Fin (3 * (d + 1) + 5) :=
    (binFlagRight (d + 1))[0]'(by simp [binFlagRight, Multiword.Schoolbook.registers])
  have hspr : r0 :: (binFlagRight (d + 1)).drop 1 = binFlagRight (d + 1) :=
    List.cons_getElem_drop_succ
  have hr0 : (u3.comap e).regs r0 = 1 := by
    have heq : e r0 = pR := Fin.ext (by simp [r0, pR, e])
    grind [hu3f pR (hndrop (Or.inl (by grind)))]
  have hrtail : ∀ i ∈ (binFlagRight (d + 1)).drop 1, (u3.comap e).regs i = 0 := fun i hi =>
    hu3z (e i) (List.map_drop ▸ List.mem_map_of_mem hi)
  refine ⟨u3, (hp1.exec.seq ((ExecWithin.const (fits_one (by omega))).seq hu3)).mono
      (by grind [Multiword.Schoolbook.registers]),
    ⟨bounded_of_map_eq hlm hp1.bdd, fun i hi => by
      rcases List.mem_cons.mp (hspr ▸ hi) with rfl | h <;> grind⟩,
    ⟨(value_of_map_eq hlm).trans hp1.val,
      by rw [← hspr, value_cons, hr0, value_eq_zero_of_forall hrtail, mul_zero, add_zero]⟩,
    ⟨hm3.trans hp1.mem, fun i hi => by
      have := add_fits_work d a
      grind [hu3f i (hndrop (Or.inr hi)), hp1.frame i (Or.inr (by omega))]⟩⟩

private theorem computeModCode_exec {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (oversampleRegs d a))
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    ∃ y, ExecWithin w₂ (computeModCode d a) x y (7 * d + 14) ∧
      Bounded (radix w₂) y (osMod d a) ∧
      value (radix w₂) y (osMod d a) = value (radix w₂) x (oversampleIn d a) + 1 ∧
      (y.mem = x.mem ∧ ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → i ∉ osMod d a →
        y.regs i = x.regs i) := by
  let e := addEmb d a
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  obtain ⟨u3, hu3, hbdd3, hval3, hmf3⟩ := computeMod_prepare hw₂ x hin
  obtain ⟨z, hz, hzb, hrestA⟩ := addCode_exec hw₂ (d + 1) (u3.comap e) hbdd3.1 hbdd3.2
  obtain ⟨_, hzeq, hzmem, _⟩ := hrestA
  obtain ⟨hu4, hm4, hu4in, hu4out⟩ := exec_work_sub (add_fits_work d a) hz
  obtain ⟨y, hy, hym, hmy, hyf⟩ := exec_copy_from_work (w₂ := w₂) (add_fits_work d a)
    (binFlagOut (d + 1)) (osMod d a) rfl (by omega)
    (by simp [Multiword.Schoolbook.registers]) (z.extend e u3)
  have hmap_o : (osMod d a).map y.regs = (binFlagOut (d + 1)).map z.regs :=
    hym.trans (by simp [e, hu4in])
  rw [hval3.1, hval3.2] at hzeq
  have hcarry0 : z.regs (binFlagBit (d + 1)) = 0 := eq_zero_of_add_mul_lt (by
    rw [hzeq, pow_succ]
    have := Nat.mul_le_mul_left (radix w₂ ^ d) hβ
    have := value_oversampleIn_lt hin
    omega)
  rw [hcarry0, zero_mul, add_zero] at hzeq
  exact ⟨y, (hu3.seq (hu4.seq hy)).mono (by omega), bounded_of_map_eq hmap_o hzb,
    (value_of_map_eq hmap_o).trans hzeq,
    ⟨hmy.trans (hm4.trans (hzmem.trans hmf3.1)),
      fun i hi hnot => (hyf i (by grind [mem_regSlice_iff])).trans
        ((hu4out i hi).trans (hmf3.2 i hi))⟩⟩

private theorem runDivMod_prepare {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (topBit : ℕ) (htb : topBit ≤ 1)
    (x : Data (oversampleRegs d a)) (hmod : Bounded (radix w₂) x (osMod d a))
    (hsrc : topBit = 0 → Bounded (radix w₂) x (osDraw d a)) :
    ∃ u, ExecWithin w₂ (runDivModPrepCode d a topBit) x u (oversampleDigits d a + d + 2) ∧
      (Bounded (radix w₂) (u.comap (dmEmb d a))
          (divModDividend (oversampleDigits d a + 1) (d + 1)) ∧
        Bounded (radix w₂) (u.comap (dmEmb d a))
          (divModDivisor (oversampleDigits d a + 1) (d + 1))) ∧
      (value (radix w₂) (u.comap (dmEmb d a))
          (divModDividend (oversampleDigits d a + 1) (d + 1)) =
        (if topBit = 1 then radix w₂ ^ oversampleDigits d a else value (radix w₂) x (osDraw d a)) ∧
        value (radix w₂) (u.comap (dmEmb d a))
          (divModDivisor (oversampleDigits d a + 1) (d + 1)) = value (radix w₂) x (osMod d a)) ∧
      (u.mem = x.mem ∧
        ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → u.regs i = x.regs i) := by
  set K := oversampleDigits d a
  let e := dmEmb d a
  let dvdWs := divModDividend (K + 1) (d + 1)
  let pTop := e ⟨4 + K, by grind⟩
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  obtain ⟨u1, hu1, hb1, hv1, hmf1⟩ :
      ∃ u1, ExecWithin w₂ (if topBit = 1 then
            .seq (clearCode ((dvdWs.map e).take K)) (.op (.const pTop 1))
          else copyPadCode (osDraw d a) (dvdWs.map e)) x u1 (K + 1) ∧
        Bounded (radix w₂) (u1.comap e) dvdWs ∧
        value (radix w₂) (u1.comap e) dvdWs =
          (if topBit = 1 then radix w₂ ^ K else value (radix w₂) x (osDraw d a)) ∧
        (u1.mem = x.mem ∧
          ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → u1.regs i = x.regs i) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp htb with rfl | rfl
    · obtain ⟨u1, hp⟩ := exec_copyPad_to_work (w₂ := w₂) (hm := le_rfl)
        (s := 0) (l := K + 1) (by omega) (osDraw d a) rfl (by omega) (Nat.le_succ K) x (hsrc rfl)
      exact ⟨u1, by simpa using hp.exec, hp.bdd, by simpa using hp.val,
        ⟨hp.mem, fun i hi => hp.frame i (Or.inr (by grind))⟩⟩
    · obtain ⟨u0, hu0, hz, hm0, hf0⟩ := exec_clearCode (w := w₂) ((dvdWs.map e).take K) x
      have hlen : dvdWs.length = K + 1 := by simp [dvdWs, Multiword.Schoolbook.registers]
      have hsp : dvdWs.take K ++ [dvdWs[K]'(by omega)] = dvdWs := by
        rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le hlen.le]
      have hlo : ∀ i ∈ dvdWs.take K, (u0.set pTop 1).regs (e i) = 0 := fun i hi => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
        have hmem : e (dvdWs.take K)[k] ∈ (dvdWs.map e).take K :=
          List.map_take ▸ List.mem_map_of_mem (List.getElem_mem hk)
        rw [List.length_take_of_le (by omega)] at hk
        have hne : e (dvdWs[k]'(by omega)) ≠ pTop := Fin.ne_of_val_ne (by
          simp only [dvdWs, Multiword.Schoolbook.registers, List.getElem_ofFn, pTop, e]
          omega)
        rw [List.getElem_take] at hmem ⊢
        grind [hz _ hmem]
      have htop : (u0.set pTop 1).regs (e (dvdWs[K]'(by omega))) = 1 := by
        grind [Multiword.Schoolbook.registers]
      refine ⟨u0.set pTop 1,
        by simpa using (hu0.seq (ExecWithin.const (fits_one (by omega)))).mono (by simp [hlen, K]),
        fun i hi => by
          rcases List.mem_append.mp (hsp.symm ▸ hi) with h | h
          · exact lt_of_eq_of_lt (hlo i h) (by omega)
          · exact lt_of_eq_of_lt (List.mem_singleton.mp h ▸ htop) (by omega),
        by
          simpa [Data.comap_regs, htop, value_eq_zero_of_forall (x := (u0.set pTop 1).comap e) hlo]
            using value_pad_snoc (β := radix w₂) (x := (u0.set pTop 1).comap e) (k := K) hlen,
        ⟨hm0, fun i hi => by
          grind [hf0 i fun hm => not_mem_workMap le_rfl _ hi (List.mem_of_mem_take hm)]⟩⟩
  obtain ⟨u3, hu3, hdvs, hm3, hf3⟩ := exec_copy_to_work (w₂ := w₂) (hm := le_rfl)
    (s := K + 1) (l := d + 1) (by omega) (osMod d a) rfl (by omega) rfl u1
  have hdm : dvdWs.map (u3.comap e).regs = dvdWs.map (u1.comap e).regs :=
    List.map_congr_left fun i hi => hf3 (e i) (Or.inl (by
      grind [Multiword.Schoolbook.registers_bounds hi]))
  have hvm : (divModDivisor (K + 1) (d + 1)).map (u3.comap e).regs = (osMod d a).map x.regs :=
    hdvs.trans (map_regs_bounds (fun _ h => regSlice_bounds h) fun i _ _ => hmf1.2 i (by omega))
  exact ⟨u3, (hu1.seq hu3).mono (by omega), ⟨bounded_of_map_eq hdm hb1, bounded_of_map_eq hvm hmod⟩,
    ⟨(value_of_map_eq hdm).trans hv1, value_of_map_eq hvm⟩,
    ⟨hm3.trans hmf1.1, fun i hi => (hf3 i (Or.inr (by grind))).trans (hmf1.2 i hi)⟩⟩

private structure DivModWorkPost (d a w₂ topBit : ℕ) (x y : Data (oversampleRegs d a)) : Prop where
  exec : ExecWithin w₂ (runDivModCode d a topBit) x y
    (divModSteps (oversampleDigits d a + 1) (d + 1) + oversampleDigits d a + d + 2)
  bddQ : Bounded (radix w₂) y ((divModQuot (oversampleDigits d a + 1) (d + 1)).map (dmEmb d a))
  bddR : Bounded (radix w₂) y ((divModRem (oversampleDigits d a + 1) (d + 1)).map (dmEmb d a))
  valQ : value (radix w₂) y ((divModQuot (oversampleDigits d a + 1) (d + 1)).map (dmEmb d a)) =
    (if topBit = 1 then radix w₂ ^ oversampleDigits d a else value (radix w₂) x (osDraw d a)) /
      value (radix w₂) x (osMod d a)
  valR : value (radix w₂) y ((divModRem (oversampleDigits d a + 1) (d + 1)).map (dmEmb d a)) =
    (if topBit = 1 then radix w₂ ^ oversampleDigits d a else value (radix w₂) x (osDraw d a)) %
      value (radix w₂) x (osMod d a)
  mem : y.mem = x.mem
  frame : ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → y.regs i = x.regs i

private theorem runDivModCode_exec {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (topBit : ℕ) (htb : topBit ≤ 1)
    (x : Data (oversampleRegs d a)) (hmod : Bounded (radix w₂) x (osMod d a))
    (hmpos : 0 < value (radix w₂) x (osMod d a))
    (hsrc : topBit = 0 → Bounded (radix w₂) x (osDraw d a)) :
    ∃ y, DivModWorkPost d a w₂ topBit x y := by
  set K := oversampleDigits d a
  let e := dmEmb d a
  obtain ⟨u3, hu3, hbdd3, hval3, hmf3⟩ := runDivMod_prepare hw₂ topBit htb x hmod hsrc
  obtain ⟨z, hz, hzq, hzr, hrestD⟩ := divModCode_exec hw₂ (K + 1) (d + 1) (u3.comap e)
    hbdd3.1 hbdd3.2 (hval3.2 ▸ hmpos)
  obtain ⟨hzvq, hzvr, hzmem, _⟩ := hrestD
  obtain ⟨hy, hmy, hyin, hyout⟩ := exec_work_sub le_rfl hz
  have hmq : ((divModQuot (K + 1) (d + 1)).map e).map (z.extend e u3).regs =
      (divModQuot (K + 1) (d + 1)).map z.regs := by simp [e, hyin]
  have hmr : ((divModRem (K + 1) (d + 1)).map e).map (z.extend e u3).regs =
      (divModRem (K + 1) (d + 1)).map z.regs := by simp [e, hyin]
  exact ⟨z.extend e u3, (hu3.seq hy).mono (by grind),
    bounded_of_map_eq hmq hzq, bounded_of_map_eq hmr hzr,
    (value_of_map_eq hmq).trans (by rw [hzvq, hval3.1, hval3.2]),
    (value_of_map_eq hmr).trans (by rw [hzvr, hval3.1, hval3.2]),
    hmy.trans (hzmem.trans hmf3.1), fun i hi => (hyout i hi).trans (hmf3.2 i hi)⟩

/-- Deterministic specification of `oversampleSetupCode`. -/
theorem oversampleSetupCode_exec {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    ∃ y, ExecWithin w₂ (oversampleSetupCode d a) x y (oversampleSetupSteps d a) ∧
      OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem y ∧
      y.regs (oversampleDone d a) = 0 := by
  let K := oversampleDigits d a
  set b := value (radix w₂) x (oversampleIn d a)
  obtain ⟨u1, hu1, hregs1, hm1, hf1⟩ := radixPredSetup_exec hw₂ x
  obtain ⟨hrp1, hz1, hd1⟩ := hregs1
  have hmap1 : (oversampleIn d a).map u1.regs = (oversampleIn d a).map x.regs :=
    oversampleIn_eq d a ▸ map_regs_bounds (fun _ h => regSlice_bounds h) fun i hlo _ => hf1 i hlo
  obtain ⟨u2, hu2, hmodb2, hmodv2, hmf2⟩ := computeModCode_exec hw₂ u1 (bounded_of_map_eq hmap1 hin)
  have hmodv : value (radix w₂) u2 (osMod d a) = b + 1 := by
    simpa [value_of_map_eq hmap1] using hmodv2
  obtain ⟨u3, hp3⟩ := runDivModCode_exec hw₂ 1 le_rfl u2 hmodb2 (hmodv ▸ Nat.succ_pos b) (by simp)
  have hqv : value (radix w₂) u3 ((divModQuot (K + 1) (d + 1)).map (dmEmb d a)) =
      radix w₂ ^ K / (b + 1) := by simpa only [↓reduceIte, hmodv] using hp3.valQ
  obtain ⟨y, hy, hym, hmy, hfy⟩ := exec_copy_from_work (w₂ := w₂) le_rfl
    (divModQuot (K + 1) (d + 1)) (osQMax d a) rfl (by omega)
    (by simp [Multiword.Schoolbook.registers, K]) u3
  have hpres (i : Fin (oversampleRegs d a)) (hlo : osWorkSize d a ≤ i.val)
      (hhi : i.val < osWorkSize d a + 4 + 2 * d) : y.regs i = u2.regs i :=
    (hfy i (Or.inl hhi)).trans (hp3.frame i hlo)
  have hpres1 (i : Fin (oversampleRegs d a)) (hlo : osWorkSize d a ≤ i.val)
      (hhi : i.val < osWorkSize d a + 3 + d) : y.regs i = u1.regs i :=
    (hpres i hlo (by omega)).trans (hmf2.2 i hlo fun hm => by grind [regSlice_bounds hm])
  have hmap_in : (oversampleIn d a).map y.regs = (oversampleIn d a).map x.regs :=
    (oversampleIn_eq d a ▸ map_regs_bounds (fun _ h => regSlice_bounds h) fun i _ hhi =>
      hpres1 i (by omega) hhi).trans hmap1
  have hmap_mod : (osMod d a).map y.regs = (osMod d a).map u2.regs :=
    map_regs_bounds (fun _ h => regSlice_bounds h) fun i _ _ => hpres i (by omega) (by omega)
  exact ⟨y, (hu1.seq (hu2.seq (hp3.exec.seq hy))).mono (by grind),
    ⟨hmy.trans (hp3.mem.trans (hmf2.1.trans hm1)),
      (hpres1 _ (by grind) (by grind)).trans hrp1,
      (hpres1 _ (by grind) (by grind)).trans hz1,
      bounded_of_map_eq hmap_in hin, value_of_map_eq hmap_in,
      bounded_of_map_eq hmap_mod hmodb2, (value_of_map_eq hmap_mod).trans hmodv,
      bounded_of_map_eq hym hp3.bddQ, (value_of_map_eq hym).trans hqv⟩,
    (hpres1 _ (by grind) (by grind)).trans hd1⟩

private theorem compareQuotCode_exec {d a w₂ : ℕ} (x : Data (oversampleRegs d a))
    (hq : Bounded (radix w₂) x (osQuot d a)) (hqm : Bounded (radix w₂) x (osQMax d a)) :
    ∃ y, ExecWithin w₂ (compareQuotCode d a) x y (6 * oversampleDigits d a + 8) ∧
      (y.regs (oversampleDone d a) ≤ 1 ∧
        (y.regs (oversampleDone d a) = 1 ↔
          value (radix w₂) x (osQuot d a) < value (radix w₂) x (osQMax d a))) ∧
      y.mem = x.mem ∧
      ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val →
        i ≠ oversampleDone d a → y.regs i = x.regs i := by
  set K := oversampleDigits d a
  let el := ltEmb d a
  have hltW := lt_fits_work d a
  obtain ⟨u1, hu1, hm1, hmem1, hf1⟩ := exec_copy_to_work (w₂ := w₂) hltW
    (s := 0) (l := K + 1) (by omega) (osQuot d a) rfl (by omega) rfl x
  obtain ⟨u2, hu2, hm2, hmem2, hf2⟩ := exec_copy_to_work (w₂ := w₂) hltW
    (s := K + 1) (l := K + 1) (by omega) (osQMax d a) rfl (by omega) rfl u1
  have hl2 : (cmpLeft (K + 1)).map (u2.comap el).regs = (osQuot d a).map x.regs :=
    (List.map_congr_left fun i hi => hf2 (el i) (Or.inl (by
      grind [Multiword.Schoolbook.registers_bounds hi]))).trans hm1
  have hr2 : (cmpRight (K + 1)).map (u2.comap el).regs = (osQMax d a).map x.regs :=
    hm2.trans (map_regs_bounds (fun _ h => regSlice_bounds h) fun i hlo _ =>
      hf1 i (Or.inr (by omega)))
  obtain ⟨z, hz, hzle, hziff, hrestL⟩ := ltCode_exec (w := w₂) (K + 1) (u2.comap el)
    (bounded_of_map_eq hl2 hq) (bounded_of_map_eq hr2 hqm)
  obtain ⟨hu3, hmem3, hu3in, hu3out⟩ := exec_work_sub hltW hz
  have hu4 := hu3in (cmpOut (K + 1)) ▸ ExecWithin.copy (B := .exact) (w := w₂)
    (d := oversampleDone d a) (s := el (cmpOut (K + 1))) (x := z.extend el u2)
  exact ⟨_, (hu1.seq (hu2.seq (hu3.seq hu4))).mono (by omega),
    ⟨by simpa using hzle, by simpa [value_of_map_eq hl2, value_of_map_eq hr2] using hziff⟩,
    hmem3.trans (hrestL.1.trans (hmem2.trans hmem1)), fun i hi hne =>
      (Function.update_of_ne hne _ _).trans ((hu3out i hi).trans
        ((hf2 i (Or.inr (by omega))).trans (hf1 i (Or.inr (by omega)))))⟩

/-- Deterministic specification of `oversampleCheckCode`. -/
theorem oversampleCheckCode_exec {d a w₂ b : ℕ} {baseMem : ℕ → ℕ} (hw₂ : 2 ≤ w₂)
    (hb : b < radix w₂ ^ d) {x : Data (oversampleRegs d a)}
    (hinv : OversampleInv d a w₂ b baseMem x) (hdraw : Bounded (radix w₂) x (osDraw d a)) :
    let xVal := value (radix w₂) x (osDraw d a)
    ∃ y, ExecWithin w₂ (oversampleCheckCode d a) x y
        (divModSteps (oversampleDigits d a + 1) (d + 1) + 8 * oversampleDigits d a + 2 * d + 11) ∧
      OversampleInv d a w₂ b baseMem y ∧ (osDraw d a).map y.regs = (osDraw d a).map x.regs ∧
      Bounded (radix w₂) y (oversampleOut d a) ∧
      value (radix w₂) y (oversampleOut d a) = xVal % (b + 1) ∧
      y.regs (oversampleDone d a) ≤ 1 ∧
      (y.regs (oversampleDone d a) = 1 ↔
        xVal / (b + 1) < radix w₂ ^ oversampleDigits d a / (b + 1)) := by
  set K := oversampleDigits d a
  let e := dmEmb d a
  obtain ⟨u1, hp1⟩ := runDivModCode_exec hw₂ 0 (Nat.zero_le 1) x
    hinv.mod_bounded (hinv.mod_val ▸ Nat.succ_pos b) fun _ => hdraw
  have hqv : value (radix w₂) u1 ((divModQuot (K + 1) (d + 1)).map e) =
      value (radix w₂) x (osDraw d a) / (b + 1) := by
    simpa only [Nat.zero_ne_one, ↓reduceIte, hinv.mod_val] using hp1.valQ
  have hrv : value (radix w₂) u1 ((divModRem (K + 1) (d + 1)).map e) =
      value (radix w₂) x (osDraw d a) % (b + 1) := by
    simpa only [Nat.zero_ne_one, ↓reduceIte, hinv.mod_val] using hp1.valR
  obtain ⟨u2, hu2, hm2, hmem2, hf2⟩ := exec_copy_from_work (w₂ := w₂) le_rfl
    ((divModRem (K + 1) (d + 1)).take d) (oversampleOut d a) (oversampleOut_eq d a) (by omega)
    (by simp [divModRem, Multiword.Schoolbook.registers]) u1
  obtain ⟨u3, hu3, hm3, hmem3, hf3⟩ := exec_copy_from_work (w₂ := w₂) le_rfl
    (divModQuot (K + 1) (d + 1)) (osQuot d a) rfl (by omega)
    (by simp [Multiword.Schoolbook.registers, K]) u2
  have hq3 : (osQuot d a).map u3.regs = ((divModQuot (K + 1) (d + 1)).map e).map u1.regs :=
    hm3.trans (List.map_congr_left fun i hi => hf2 i (Or.inl (by grind [workReg_bounds le_rfl hi])))
  have hpre3 (i : Fin (oversampleRegs d a)) (hlo : osWorkSize d a ≤ i.val)
      (hhi : i.val < osWorkSize d a + 5 + 4 * d + 6 * a) : u3.regs i = x.regs i :=
    (hf3 i (Or.inl hhi)).trans ((hf2 i (Or.inl (by omega))).trans (hp1.frame i hlo))
  have hqm3 : (osQMax d a).map u3.regs = (osQMax d a).map x.regs :=
    map_regs_bounds (fun _ h => regSlice_bounds h) fun i _ _ => hpre3 i (by omega) (by grind)
  obtain ⟨y, hy, hdone, hmy, hfy⟩ := compareQuotCode_exec u3
    (bounded_of_map_eq hq3 hp1.bddQ) (bounded_of_map_eq hqm3 hinv.qMax_bounded)
  have hout_map : (oversampleOut d a).map y.regs =
      (((divModRem (K + 1) (d + 1)).take d).map e).map u1.regs :=
    (oversampleOut_eq d a ▸ map_regs_bounds (fun _ h => regSlice_bounds h) fun i _ _ =>
      (hfy i (by omega) (by grind)).trans (hf3 i (Or.inr (by grind)))).trans hm2
  have hsp := value_pad_snoc (β := radix w₂) (x := u1) (ds := (divModRem (K + 1) (d + 1)).map e)
    (k := d) (by simp [divModRem, Multiword.Schoolbook.registers])
  have hrem_top : u1.regs (((divModRem (K + 1) (d + 1)).map e)[d]'(by
      simp [divModRem, Multiword.Schoolbook.registers])) = 0 :=
    eq_zero_of_add_mul_lt (by
      rw [mul_comm, ← hsp, hrv]
      exact (Nat.mod_lt _ (Nat.succ_pos b)).trans_le (Nat.succ_le_of_lt hb))
  rw [hrem_top, mul_zero, add_zero, ← List.map_take] at hsp
  exact ⟨y, (hp1.exec.seq (hu2.seq (hu3.seq hy))).mono (by grind),
    oversampleInv_of_eq hinv (hmy.trans (hmem3.trans (hmem2.trans hp1.mem)))
      (fun i h1 h2 hne => (hfy i h1 hne).trans (hpre3 i h1 (by omega))),
    map_regs_bounds (fun _ h => regSlice_bounds h) fun i _ _ =>
      (hfy i (by omega) (by grind)).trans (hpre3 i (by omega) (by grind)),
    bounded_of_map_eq hout_map fun i hi => hp1.bddR i (List.mem_of_mem_take (List.map_take ▸ hi)),
    (value_of_map_eq hout_map).trans (hsp.symm.trans hrv), hdone.1, by
      simpa only [value_of_map_eq hq3, value_of_map_eq hqm3, hqv, hinv.qMax_val] using hdone.2⟩


end Cslib.WordRAM.WordSize
