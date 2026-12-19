/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import CslibFrontier.Computability.WordRAM.FourRussians.Table
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
public import CslibFrontier.Computability.WordRAM.StoreFree
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width

/-!
# Extended Word RAM, Certified Table Banks, and Relocated Lowering

Provides computable (`LookupEmitter.wordAligned`) and existential
(`StorageBackend.exists_lookupEmitter`) lookup-emitter witnesses for `extendBitOps`-extended bases
(`CslibFrontier/Computability/WordRAM/FourRussians/Defs.lean`), together with unshifted and
relocated lowering (`compileCode`, `compileCodeReloc`).

## Main definitions

* `Cslib.WordRAM.FourRussians.prefixIndex`: `2 ^ k + x` prefix-sentinel encoding into
  `[1, 2 ^ (k + 1))`.
* `Cslib.WordRAM.FourRussians.TableBank`, `Cslib.WordRAM.FourRussians.TableBank.Ok`,
  `Cslib.WordRAM.FourRussians.TableBank.Rep`, `Cslib.WordRAM.FourRussians.TableBank.region`,
  `Cslib.WordRAM.FourRussians.TableBank.env`: multi-table storage bank and invariants.
* `Cslib.WordRAM.FourRussians.LookupEmitter`,
  `Cslib.WordRAM.FourRussians.StorageBackend.wordAligned`,
  `Cslib.WordRAM.FourRussians.LookupEmitter.wordAligned`: lookup code emitter interface and
  word-aligned backend witness.
* `Cslib.WordRAM.FourRussians.compileCode`, `Cslib.WordRAM.FourRussians.compileCodeReloc`,
  `Cslib.WordRAM.FourRussians.relocEmb`: unshifted and relocated lowering compilers and embedding.

## Main results

* `Cslib.WordRAM.FourRussians.StorageBackend.exists_lookupEmitter`: every `StorageBackend` admits a
  `LookupEmitter`.
* `Cslib.WordRAM.FourRussians.lift_stdAlu_eval`: generic ALU lifting across register-preserving
  data embeddings.
* `Cslib.WordRAM.FourRussians.compileCode_traceExec`: write-disjoint unshifted compilation.
* `Cslib.WordRAM.FourRussians.compileCodeReloc_execBounded`,
  `Cslib.WordRAM.FourRussians.compileCodeReloc_execRandBounded`: deterministic and randomized
  relocated compilation without table write-avoidance obligations.
* `Cslib.WordRAM.FourRussians.relocEmb_regs_natAdd`: public `Fin.natAdd` register characterization
  for `relocEmb`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Probability
open scoped ENNReal

/-! ## §1. `prefixIndex` -/

/-- Prefix-sentinel index `2 ^ k + x` mapping `(k, x)` for `x < 2 ^ k` into `[1, 2 ^ (k + 1))`. -/
@[expose, scoped grind =] def prefixIndex (k x : ℕ) : ℕ := 2 ^ k + x

/-- Every prefix-sentinel index is at least `1`. -/
theorem one_le_prefixIndex (k x : ℕ) : 1 ≤ prefixIndex k x :=
  Nat.one_le_two_pow.trans (Nat.le_add_right _ _)

scoped grind_pattern one_le_prefixIndex => prefixIndex k x

/-- For `x < 2 ^ k`, `prefixIndex k x` lies strictly below `2 ^ (k + 1)`. -/
theorem prefixIndex_lt_two_pow_succ {k x : ℕ} (hx : x < 2 ^ k) :
    prefixIndex k x < 2 ^ (k + 1) := by
  rw [prefixIndex, pow_succ']
  omega

scoped grind_pattern prefixIndex_lt_two_pow_succ => prefixIndex k x

/-- For `k ≤ kMax` and `x < 2 ^ k`, `prefixIndex k x` lies strictly below `2 ^ (kMax + 1)`. -/
theorem prefixIndex_lt {k x kMax : ℕ} (hk : k ≤ kMax) (hx : x < 2 ^ k) :
    prefixIndex k x < 2 ^ (kMax + 1) :=
  (prefixIndex_lt_two_pow_succ hx).trans_le
    (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hk 1))

/-! ## §2. `TableBank`, `LookupEmitter`, & Word-Aligned Backend -/

/-- Collection of `q` precomputed lookup tables stored below `tableEnd`. -/
structure TableBank (S : StorageBackend) (q : ℕ) where
  /-- Physical layout of each sub-table. -/
  layouts : Fin q → TableLayout
  /-- Width cap `kMax` of each sub-table. -/
  caps : Fin q → ℕ
  /-- Semantic `BitOp` implemented by each sub-table. -/
  ops : Fin q → BitOp
  /-- Frontier above all table regions. -/
  tableEnd : ℕ

/-- Structural admissibility of `B : TableBank S q` at word width `w`. -/
@[expose] def TableBank.Ok {S : StorageBackend} {q : ℕ} (B : TableBank S q) (w : ℕ) : Prop :=
  Fits w B.tableEnd ∧
    ∀ i, (B.layouts i).wordWidth = w ∧ (B.layouts i).Ok S.toStorageOps B.tableEnd ∧
      (B.layouts i).numEntries = 2 ^ (B.caps i + 1) ∧ B.caps i + 1 < w

/-- Semantic invariant asserting that `mem` stores every table entry `k ≤ B.caps i`. -/
@[expose] def TableBank.Rep {S : StorageBackend} {q : ℕ}
    (B : TableBank S q) (mem : ℕ → ℕ) : Prop :=
  ∀ i k (x : Fin (2 ^ k)), k ≤ B.caps i →
    S.read (B.layouts i) mem (prefixIndex k x.val) = B.ops i k x

/-- Union of memory addresses occupied by all sub-tables of `B`. -/
@[expose] def TableBank.region {S : StorageBackend} {q : ℕ} (B : TableBank S q) : Set ℕ :=
  ⋃ i, S.toStorageOps.region (B.layouts i)

/-- Flattened read-only environment: `4 * q` layout words followed by `tableEnd`. -/
@[expose] def TableBank.env {S : StorageBackend} {q : ℕ} (B : TableBank S q) :
    Fin (4 * q + 1) → ℕ :=
  Fin.addCases
    (fun u => tableLayoutWords (B.layouts ⟨u.val / 4, Nat.div_lt_of_lt_mul u.isLt⟩)
      ⟨u.val % 4, Nat.mod_lt _ (by omega)⟩)
    (fun _ => B.tableEnd)

/-- `TableBank.env` stores the `j`-th layout word of sub-table `i` at index `4 * i + j`. -/
theorem TableBank.env_layout {S : StorageBackend} {q : ℕ} (B : TableBank S q)
    (i : Fin q) (j : Fin 4) :
    B.env (Fin.castAdd 1 ⟨4 * i.val + j.val, by omega⟩) =
      tableLayoutWords (B.layouts i) j := by
  simp only [TableBank.env, Fin.addCases_left]
  grind

@[simp] theorem TableBank.env_end {S : StorageBackend} {q : ℕ} (B : TableBank S q) :
    B.env (Fin.natAdd (4 * q) 0) = B.tableEnd := by
  simp [TableBank.env, Fin.addCases_right]

theorem TableBank.env_bounded {S : StorageBackend} {q w : ℕ} {B : TableBank S q}
    (hok : B.Ok w) (u : Fin (4 * q + 1)) : Fits w (B.env u) := by
  refine Fin.addCases (fun v => ?_)
    (fun _ => by simpa [TableBank.env, Fin.addCases_right] using hok.1) u
  simp only [TableBank.env, Fin.addCases_left]
  obtain ⟨hw, ⟨_, heb, hfr⟩, hnum, hcap⟩ := hok.2 ⟨v.val / 4, Nat.div_lt_of_lt_mul v.isLt⟩
  have h4 : ∀ j : Fin 4,
      Fits w (tableLayoutWords (B.layouts ⟨v.val / 4, Nat.div_lt_of_lt_mul v.isLt⟩) j) := by
    intro j
    fin_cases j
    · change Fits w (tableLayoutWords _ 0)
      rw [tableLayoutWords_coord_0]
      exact (Nat.le_trans (Nat.le_add_right _ _) hfr).trans_lt hok.1
    · change Fits w (tableLayoutWords _ 1)
      rw [tableLayoutWords_coord_1, hnum]
      exact Nat.pow_lt_pow_right Nat.one_lt_two hcap
    · change Fits w (tableLayoutWords _ 2)
      rw [tableLayoutWords_coord_2]
      exact (heb.trans hw.le).trans_lt Nat.lt_two_pow_self
    · change Fits w (tableLayoutWords _ 3)
      rw [tableLayoutWords_coord_3, hw]
      exact Nat.lt_two_pow_self
  exact h4 ⟨v.val % 4, Nat.mod_lt _ (by omega)⟩

/-- Computable inline table-lookup code emitter for a `StorageBackend S`. -/
structure LookupEmitter (S : StorageBackend) where
  /-- Number of scratch registers required. -/
  nScr : ℕ
  /-- Upper bound on instructions executed. -/
  cost : ℕ
  /-- Emit lookup code computing `S.read L d.mem (prefixIndex k x)` into `dst`. -/
  emit : ∀ {r : ℕ}, (layout : Fin 4 → Fin r) → (frontier rk rx dst : Fin r) →
    (scr : Fin nScr → Fin r) → Code .standard r
  /-- Emitted lookup code never reads the word width. -/
  not_readsWidth : ∀ {r} lay fr rk rx dst scr, ¬(emit (r := r) lay fr rk rx dst scr).ReadsWidth
  /-- Frontier-bounded execution contract for `emit`. -/
  execBounded : ∀ {r w} (lay : Fin 4 → Fin r) (fr rk rx dst : Fin r) (scr : Fin nScr → Fin r)
    (L : TableLayout) (kMax k : ℕ) (x : Fin (2 ^ k)) (d : Data r),
    Function.Injective scr →
    (∀ j, scr j ≠ fr ∧ scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ lay u) →
    d.Bounded w → d.regs ∘ lay = tableLayoutWords L → L.wordWidth = w →
    L.Ok S.toStorageOps (d.regs fr) → L.numEntries = 2 ^ (kMax + 1) → kMax + 1 < w →
    k ≤ kMax → d.regs rk = k → d.regs rx = x.val →
    ∃ y, ExecBounded w (d.regs fr) (emit lay fr rk rx dst scr) d y cost ∧
      y.mem = d.mem ∧ y.regs dst = S.read L d.mem (prefixIndex k x.val) ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg

/-- 3-instruction prefix index encoder `dst := 2 ^ rk + rx`. -/
private def prefixIndexCode {r : ℕ} (rx rk dst : Fin r) : Code .standard r :=
  .seq (.op (.const dst 1))
    (.seq (.op (Op.bin .shiftLeft dst dst rk)) (.op (Op.bin .add dst dst rx)))

private theorem prefixIndexCode_not_readsWidth {r : ℕ} (rx rk dst : Fin r) :
    ¬(prefixIndexCode rx rk dst).ReadsWidth := by
  intro h
  simp only [prefixIndexCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin] at h
  rcases h with h | h | h <;> cases h

private theorem prefixIndexCode_execBounded {r w L k : ℕ} (rx rk dst : Fin r) (x : Fin (2 ^ k))
    (d : Data r) (hdk : dst ≠ rk) (hdx : dst ≠ rx)
    (hk1 : k + 1 < w) (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) :
    ExecBounded w L (prefixIndexCode rx rk dst) d (d.set dst (prefixIndex k x.val)) 3 := by
  have h1f : Fits w (1 : ℕ) := Nat.one_lt_two_pow_iff.mpr (by omega)
  have h2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpfx : Fits w (prefixIndex k x.val) :=
    (prefixIndex_lt_two_pow_succ x.isLt).trans (Nat.pow_lt_pow_right (by omega) hk1)
  have hshl : (1 <<< k) = 2 ^ k := by simp [Nat.shiftLeft_eq]
  have h1 : ExecBounded (B := .standard) w L (.op (.const dst 1)) d (d.set dst 1) 1 := .const h1f
  have h2 : ExecBounded (B := .standard) w L (.op (Op.bin .shiftLeft dst dst rk)) (d.set dst 1)
      (d.set dst (2 ^ k)) 1 := by
    have hbin := ExecBounded.bin (w := w) (L := L) (f := .shiftLeft) (d := dst) (i := dst)
      (j := rk) (x := d.set dst 1) (by simp [BinOp.eval, Data.set, hdk.symm, hrk, hshl, h2k])
    simpa [BinOp.eval, Data.set, hdk.symm, hrk, hshl] using hbin
  have h3 : ExecBounded (B := .standard) w L (.op (Op.bin .add dst dst rx))
      (d.set dst (2 ^ k)) (d.set dst (prefixIndex k x.val)) 1 := by
    have hbin := ExecBounded.bin (w := w) (L := L) (f := .add) (d := dst) (i := dst) (j := rx)
      (x := d.set dst (2 ^ k))
      (by simpa [BinOp.eval, Data.set, hdx.symm, hrx, prefixIndex] using hpfx)
    simpa [BinOp.eval, Data.set, hdx.symm, hrx, prefixIndex] using hbin
  exact h1.seq (h2.seq h3)

end Cslib.WordRAM.FourRussians
end

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

private abbrev wordAlignedOps : StorageOps where
  words numEntries _ _ := numEntries
  read L mem i := mem (L.base + i)
  write L mem i v := Function.update mem (L.base + i) v
  lookupCost := 1
  writeCost := 1
  lookupProg := fun (L, i) => Memory.read (L.base + i)
  writeProg := fun ((L, i), v) => Memory.write (L.base + i) v

private theorem wordAligned_addr_lt {L : TableLayout} {fr i : ℕ}
    (hok : L.Ok wordAlignedOps fr) (hi : i < L.numEntries) : L.base + i < fr :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hok.2.2

private theorem wordAligned_realizes_lookup :
    RealizesBounded .exact wordAlignedOps.lookupProg
      (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w (L, i) s => L.wordWidth = w ∧ L.Ok wordAlignedOps s.frontier ∧ i < L.numEntries)
      (fun _ _ => 0) := by
  realize
  exact (wordAligned_addr_lt h.2.1 h.2.2).trans (h.1 ▸ hmem.frontier_fits)

private theorem wordAligned_realizes_write :
    RealizesBounded .exact wordAlignedOps.writeProg
      (appendWords (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ)))
        (WordEncoding.encode (α := ℕ))) (WordEncoding.encode (α := Unit))
      (fun w ((L, i), v) s => L.wordWidth = w ∧ L.Ok wordAlignedOps s.frontier ∧
        i < L.numEntries ∧ v < 2 ^ L.entryBits) (fun _ _ => 0) := by
  realize
  exact (wordAligned_addr_lt h.2.1 h.2.2.1).trans (h.1 ▸ hmem.frontier_fits)

public section

/-- Word-aligned backend storing entry `i < L.numEntries` at address `L.base + i` with
`1`-query lookup and write. -/
def StorageBackend.wordAligned : StorageBackend where
  toStorageOps := wordAlignedOps
  read_congr {_ _ _ _} _ hi hmem := hmem _ ⟨Nat.le_add_right _ _, by
    dsimp only [wordAlignedOps]
    omega⟩
  read_write_self {_ _ _ _} _ _ _ _ := Function.update_self ..
  read_write_of_ne {_ _ _ _ _} _ _ _ _ hne := Function.update_of_ne (by omega) ..
  realizes_lookup := wordAligned_realizes_lookup
  triple_lookup {_ _ _} hok hi := Memory.FramedTriple.read (wordAligned_addr_lt hok hi) ⟨rfl, rfl⟩
  realizes_write := wordAligned_realizes_write
  triple_write {L i v s} hok hi hv hwf :=
    let ⟨_, hkw, _⟩ := hok
    have ha := wordAligned_addr_lt hok hi
    have hfit : Fits L.wordWidth v := hv.trans_le (Nat.pow_le_pow_right two_pos hkw)
    Memory.FramedTriple.write ha hfit ⟨Nat.le_add_right _ _, by
      dsimp only [wordAlignedOps]
      omega⟩ ⟨rfl, hwf.step (o := .write (L.base + i) v) ⟨ha, hfit⟩, rfl⟩

/-- `StorageBackend.wordAligned` allocates `numEntries` machine words. -/
@[simp] theorem StorageBackend.wordAligned_words (n k w : ℕ) :
    StorageBackend.wordAligned.words n k w = n := by rfl
/-- `StorageBackend.wordAligned` reads address `L.base + i`. -/
@[simp] theorem StorageBackend.wordAligned_read (L : TableLayout) (mem : ℕ → ℕ) (i : ℕ) :
    StorageBackend.wordAligned.read L mem i = mem (L.base + i) := by rfl
/-- `StorageBackend.wordAligned` writes `v` at address `L.base + i`. -/
@[simp] theorem StorageBackend.wordAligned_write (L : TableLayout) (mem : ℕ → ℕ) (i v : ℕ) :
    StorageBackend.wordAligned.write L mem i v = Function.update mem (L.base + i) v := by rfl
/-- `StorageBackend.wordAligned` performs lookups in `1` memory query. -/
@[simp] theorem StorageBackend.wordAligned_lookupCost :
    StorageBackend.wordAligned.lookupCost = 1 := by rfl
/-- `StorageBackend.wordAligned` performs writes in `1` memory query. -/
@[simp] theorem StorageBackend.wordAligned_writeCost :
    StorageBackend.wordAligned.writeCost = 1 := by rfl
/-- `StorageBackend.wordAligned` executes `writeProg` as `Memory.write (L.base + i) v`. -/
@[simp] theorem StorageBackend.wordAligned_writeProg (L : TableLayout) (i v : ℕ) :
    StorageBackend.wordAligned.writeProg ((L, i), v) = Memory.write (L.base + i) v := by rfl
/-- `TableLayout.Ok` specialized to `StorageBackend.wordAligned`. -/
@[simp] theorem StorageBackend.wordAligned_ok (L : TableLayout) (fr : ℕ) :
    L.Ok StorageBackend.wordAligned.toStorageOps fr ↔
      0 < L.wordWidth ∧ L.entryBits ≤ L.wordWidth ∧ L.base + L.numEntries ≤ fr := Iff.rfl

/-- Every `StorageBackend.wordAligned` write issues at least one memory query. -/
theorem StorageBackend.wordAligned_one_le_writeMem (x : (TableLayout × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (StorageBackend.wordAligned.writeProg x) s := by
  rcases x with ⟨⟨L, i⟩, v⟩
  simp [StorageBackend.wordAligned_writeProg, memoryCost, Memory.write,
    StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift,
    StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil, Memory.charge]

end
end Cslib.WordRAM.FourRussians

public section
namespace Cslib.WordRAM.FourRussians
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.Probability
open scoped ENNReal

attribute [local grind =] Data.set_regs_self Data.set_regs_of_ne

private theorem wordAligned_execBounded {r w : ℕ} (lay : Fin 4 → Fin r)
    (fr rk rx dst : Fin r) (scr : Fin 1 → Fin r) (L : TableLayout) (kMax k : ℕ)
    (x : Fin (2 ^ k)) (d : Data r)
    (hscr : ∀ j, scr j ≠ fr ∧ scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ lay u)
    (hd : d.Bounded w) (hlay : d.regs ∘ lay = tableLayoutWords L)
    (hok : L.Ok StorageBackend.wordAligned.toStorageOps (d.regs fr))
    (hnum : L.numEntries = 2 ^ (kMax + 1)) (hk1w : kMax + 1 < w) (hk : k ≤ kMax)
    (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) :
    ∃ y, ExecBounded w (d.regs fr)
        (.seq (prefixIndexCode rx rk (scr 0))
          (.seq (.op (Op.bin .add (scr 0) (lay 0) (scr 0))) (.op (.load dst (scr 0)))))
        d y 5 ∧
      y.mem = d.mem ∧
      y.regs dst = StorageBackend.wordAligned.read L d.mem (prefixIndex k x.val) ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  let s := scr 0
  obtain ⟨_, hsrk, hsrx, _, hslay⟩ := hscr 0
  have hk1 : k + 1 < w := by omega
  have h1 := prefixIndexCode_execBounded (w := w) (L := d.regs fr) (k := k)
    rx rk s x d hsrk hsrx hk1 hrk hrx
  set d₁ := d.set s (prefixIndex k x.val)
  have hlt_num : prefixIndex k x.val < L.numEntries := by
    rw [hnum]
    exact prefixIndex_lt hk x.isLt
  have hok' := (StorageBackend.wordAligned_ok L (d.regs fr)).mp hok
  have hl0 : d₁.regs (lay 0) = L.base := by
    rw [Data.set_regs, Function.update_of_ne (hslay 0).symm]
    exact (congrFun hlay 0).trans (tableLayoutWords_coord_0 L)
  have haddr_lt : L.base + prefixIndex k x.val < d.regs fr :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_num L.base) hok'.2.2
  have haddr_fit : Fits w (L.base + prefixIndex k x.val) := haddr_lt.trans (hd.1 fr)
  have hs1 : d₁.regs s = prefixIndex k x.val := by simp [d₁, Data.set]
  set d₂ := d₁.set s (L.base + prefixIndex k x.val)
  have h2 : ExecBounded (B := .standard) w (d.regs fr) (.op (Op.bin .add s (lay 0) s))
      d₁ d₂ 1 := by
    simpa [d₂, BinOp.eval, hs1, hl0] using ExecBounded.bin (w := w) (L := d.regs fr) (f := .add)
      (d := s) (i := lay 0) (j := s) (x := d₁) (by simpa [BinOp.eval, hs1, hl0] using haddr_fit)
  have hload_lt : d₂.regs s < d.regs fr := by simpa [d₂, Data.set] using haddr_lt
  have h3 : ExecBounded (B := .standard) w (d.regs fr) (.op (.load dst s))
      d₂ (d₂.set dst (d₂.mem (d₂.regs s))) 1 :=
    ExecBounded.load (B := .standard) (w := w) (L := d.regs fr) (d := dst) (a := s) hload_lt
  refine ⟨d₂.set dst (d₂.mem (d₂.regs s)), h1.seq (h2.seq h3), rfl, ?_, ?_⟩
  · simp [d₂, d₁, Data.set, StorageBackend.wordAligned_read]
  · intro reg hdst hreg
    have hsr : s ≠ reg := fun h => hreg 0 h
    simp [d₂, d₁, Data.set, hdst, hsr.symm]

/-- Computable 5-instruction, 1-scratch lookup emitter for `StorageBackend.wordAligned`. -/
def LookupEmitter.wordAligned : LookupEmitter StorageBackend.wordAligned where
  nScr := 1
  cost := 5
  emit lay _ rk rx dst scr :=
    let s := scr 0
    .seq (prefixIndexCode rx rk s)
      (.seq (.op (Op.bin .add s (lay 0) s)) (.op (.load dst s)))
  not_readsWidth _ _ rk rx _ scr h := by
    rcases h with h | h | h
    · exact prefixIndexCode_not_readsWidth rx rk (scr 0) h
    · cases h
    · cases h
  execBounded {r w} lay fr rk rx dst scr L kMax k x d _ hscr hd hlay _ hok hnum hcap hk hrk
      hrx := by
    exact wordAligned_execBounded lay fr rk rx dst scr L kMax k x d hscr hd hlay hok hnum hcap
      hk hrk hrx

/-- `LookupEmitter.wordAligned` uses one scratch register. -/
@[simp] theorem LookupEmitter.wordAligned_nScr : LookupEmitter.wordAligned.nScr = 1 := by rfl

/-- `LookupEmitter.wordAligned` executes in at most `5` steps. -/
@[simp] theorem LookupEmitter.wordAligned_cost : LookupEmitter.wordAligned.cost = 5 := by rfl

/-- Code emitted by `LookupEmitter.wordAligned` contains no `Op.store`. -/
theorem LookupEmitter.wordAligned_storeFree {r : ℕ} (lay : Fin 4 → Fin r)
    (fr rk rx dst : Fin r) (scr : Fin LookupEmitter.wordAligned.nScr → Fin r) :
    (LookupEmitter.wordAligned.emit lay fr rk rx dst scr).StoreFree :=
  ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩

private theorem emitter_cases_inj {n r : ℕ} {fr : Fin r} {scr : Fin n → Fin r}
    (hscr : Function.Injective scr) (hfr : ∀ j, scr j ≠ fr) :
    Function.Injective (Fin.cases fr scr) :=
  (show (Fin.cases fr scr : Fin (n + 1) → Fin r) = Fin.cons fr scr from funext fun _ => rfl) ▸
    Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => hfr j hj, hscr⟩

private theorem emitter_append_src {r n : ℕ} {fr : Fin r} {scr : Fin (5 + (1 + n + 1)) → Fin r}
    {lay : Fin 4 → Fin r} {d d₁ d₂ : Data r} {L : TableLayout} {k : ℕ} {x : Fin (2 ^ k)}
    (hscr : Function.Injective scr) (hlay : d.regs ∘ lay = tableLayoutWords L)
    (h1_lay : ∀ u : Fin 4, d₁.regs (scr ⟨u.val, by omega⟩) = d.regs (lay u))
    (hd₂ : d₂ = d₁.set (scr 4) (prefixIndex k x.val)) :
    (d₂.comap (Fin.cases fr scr)).regs ∘ (fun m : Fin 5 => (Fin.castAdd (1 + n + 1) m).succ) =
      appendWords tableLayoutWords WordEncoding.encode (L, prefixIndex k x.val) := by
  have h4 : (4 : Fin (5 + (1 + n + 1))).val = 4 :=
    Nat.mod_eq_of_lt (by omega : 4 < 5 + (1 + n + 1))
  refine funext (Fin.addCases (m := 4) (n := 1) (fun u => ?_) (fun u => ?_))
  · have hne : scr ⟨u.val, by omega⟩ ≠ scr 4 :=
      hscr.ne (Fin.ne_of_val_ne (h4.symm ▸ u.isLt.ne))
    simp only [Function.comp_def, Data.comap, Fin.cases_succ, hd₂, Data.set_regs,
      show Fin.castAdd (1 + n + 1) (Fin.castAdd 1 u) = ⟨u.val, by omega⟩ from rfl,
      Function.update_of_ne hne, h1_lay u, appendWords, Function.Embedding.trans_apply,
      Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Fin.appendEquiv, Equiv.coe_fn_mk,
      Prod.map_apply, WordEncoding.width, Fin.append_left]
    exact congrFun hlay u
  · fin_cases u
    have h4' : Fin.castAdd (1 + n + 1) (Fin.natAdd 4 (0 : Fin 1)) = (4 : Fin (5 + (1 + n + 1))) :=
      Fin.ext h4.symm
    simp only [Function.comp_def, Data.comap, Fin.cases_succ, hd₂, Data.set_regs, appendWords,
      Function.Embedding.trans_apply, Function.Embedding.prodMap, Function.Embedding.coeFn_mk,
      Fin.appendEquiv, Equiv.coe_fn_mk, Prod.map_apply, Equiv.funUnique_symm_apply,
      WordEncoding.encode, Fin.append_right]
    rw [show (Fin.natAdd 4 (⟨0, Nat.zero_lt_one⟩ : Fin 1)) = Fin.natAdd 4 (0 : Fin 1) from rfl,
      h4', Function.update_self]
    rfl

private theorem emitter_post_step {r n val : ℕ} {fr dst : Fin r}
    {scr : Fin (5 + (1 + n + 1)) → Fin r} {d d₂ : Data r} {y₃ : Data ((5 + (1 + n + 1)) + 1)}
    (hmap_inj : Function.Injective (Fin.cases fr scr))
    (hpres₂ : ∀ reg, (∀ u : Fin 4, scr ⟨u.val, by omega⟩ ≠ reg) → scr 4 ≠ reg →
      d₂.regs reg = d.regs reg)
    (hy₃_fr : y₃.regs 0 = d.regs fr) (hscr5_val : y₃.regs ⟨6, by omega⟩ = val) :
    let y := (y₃.extend (Fin.cases fr scr) d₂).set dst
      ((y₃.extend (Fin.cases fr scr) d₂).regs (scr 5))
    y.regs dst = val ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  intro y
  have hscr5 : Fin.cases fr scr ⟨6, by omega⟩ = scr 5 :=
    congrArg scr (Fin.ext (Nat.mod_eq_of_lt (by omega : 5 < 5 + (1 + n + 1))).symm)
  refine ⟨?_, fun reg hdst hscr_ne => ?_⟩
  · rw [Data.set_regs, Function.update_self, ← hscr5,
      Data.extend_regs_of_eq hmap_inj _ _ _ _ rfl, hscr5_val]
  · dsimp only [y, Data.set_regs]
    rw [Function.update_of_ne hdst]
    by_cases hrf : reg = fr
    · subst hrf
      exact (Data.extend_regs_of_eq hmap_inj y₃ d₂ 0 reg rfl).trans hy₃_fr
    · rw [Data.extend_regs_of_notMem _ _ fun ⟨k', hk'⟩ =>
          Fin.cases (motive := fun k' => Fin.cases fr scr k' = reg → False)
            (fun h => hrf h.symm) (fun j h => hscr_ne j (by simpa using h)) k' hk']
      exact hpres₂ reg (fun u => hscr_ne _) (hscr_ne 4)

private theorem emitter_emitR_disj (n : ℕ) :
    let fr₀ : Fin ((5 + (1 + n + 1)) + 1) := 0
    let src₀ : Fin 5 → Fin ((5 + (1 + n + 1)) + 1) := fun k => (Fin.castAdd (1 + n + 1) k).succ
    let tmp₀ : Fin (1 + n + 1) → Fin ((5 + (1 + n + 1)) + 1) := fun j => (Fin.natAdd 5 j).succ
    Function.Injective tmp₀ ∧ (∀ i j, src₀ i ≠ tmp₀ j) ∧
      (∀ j, tmp₀ j ≠ fr₀) ∧ (∀ i, src₀ i ≠ fr₀) :=
  ⟨fun _ _ h => Fin.natAdd_injective _ _ (Fin.succ_inj.mp h),
   fun i j h => Fin.castAdd_ne_natAdd i j (Fin.succ_inj.mp h),
   fun _ => Fin.succ_ne_zero _, fun _ => Fin.succ_ne_zero _⟩

private theorem exists_lookupEmitter_exec {S : StorageBackend} {n C : ℕ}
    (emitR : ∀ {r : ℕ}, Fin r → (Fin 5 → Fin r) → (Fin (1 + n + 1) → Fin r) →
      Code .standard r)
    (hrun₀ : Realizes.SpecBounded .standard S.lookupProg
      (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, i) s => L.wordWidth = w ∧ L.Ok S.toStorageOps s.frontier ∧ i < L.numEntries)
      (fun _ _ => 0) n C emitR)
    {r w : ℕ} (lay : Fin 4 → Fin r) (fr rk rx dst : Fin r) (scr : Fin (5 + (1 + n + 1)) → Fin r)
    (L : TableLayout) (kMax k : ℕ) (x : Fin (2 ^ k)) (d : Data r)
    (hscr : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ fr ∧ scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ lay u)
    (hd : d.Bounded w) (hlay : d.regs ∘ lay = tableLayoutWords L) (hw : L.wordWidth = w)
    (hok : L.Ok S.toStorageOps (d.regs fr)) (hnum : L.numEntries = 2 ^ (kMax + 1))
    (hcap : kMax + 1 < w) (hk : k ≤ kMax) (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) :
    let lay' : Fin 4 → Fin r := fun u => scr ⟨u.val, by omega⟩
    let fr₀ : Fin ((5 + (1 + n + 1)) + 1) := 0
    let src₀ : Fin 5 → Fin ((5 + (1 + n + 1)) + 1) := fun k => (Fin.castAdd (1 + n + 1) k).succ
    let tmp₀ : Fin (1 + n + 1) → Fin ((5 + (1 + n + 1)) + 1) := fun j => (Fin.natAdd 5 j).succ
    ∃ y, ExecBounded w (d.regs fr) (.seq (copyBank lay lay' (scr 0))
        (.seq (prefixIndexCode rx rk (scr 4))
          (.seq ((emitR fr₀ src₀ tmp₀).rename (Fin.cases fr scr)) (.op (.copy dst (scr 5))))))
        d y (9 + C * (S.lookupCost + 1)) ∧
      y.mem = d.mem ∧ y.regs dst = S.read L d.mem (prefixIndex k x.val) ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  intro lay' fr₀ src₀ tmp₀
  obtain ⟨hd1, hd2, hd3, hd4⟩ := emitter_emitR_disj n
  have hmap_inj := emitter_cases_inj hscr fun j => (hdis j).1
  obtain ⟨d₁, hcpW, hm1, h1_lay, h1_pres⟩ := copyBank_exec lay lay' (scr 0)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hscr h)))
    (fun a b => ((hdis ⟨b.val, by omega⟩).2.2.2.2 a).symm) w d
  have hcp :=
    ExecBounded.of_execWithin_regOnly (L := d.regs fr) (copyBank_isRegOnlyCode _ _ _) hcpW
  have hpi := prefixIndexCode_execBounded (L := d.regs fr) rx rk (scr 4) x d₁ (hdis 4).2.1
    (hdis 4).2.2.1 (lt_of_le_of_lt (Nat.succ_le_succ hk) hcap)
    (by rw [h1_pres rk fun u => (hdis ⟨u.val, by omega⟩).2.1, hrk])
    (by rw [h1_pres rx fun u => (hdis ⟨u.val, by omega⟩).2.2.1, hrx])
  let d₂ := d₁.set (scr 4) (prefixIndex k x.val)
  have hpres₂ : ∀ reg, (∀ u : Fin 4, lay' u ≠ reg) → scr 4 ≠ reg → d₂.regs reg = d.regs reg :=
    fun reg hnl hni => by rw [Data.set_regs, Function.update_of_ne hni.symm, h1_pres reg hnl]
  have hfr₂ : d₂.regs fr = d.regs fr :=
    hpres₂ fr (fun u => (hdis ⟨u.val, by omega⟩).1) (hdis 4).1
  have hpfx_num := (prefixIndex_lt hk x.isLt).trans_eq hnum.symm
  have hms : memoryState fr₀ (d₂.comap (Fin.cases fr scr)) = memoryState fr d₂ := rfl
  have hfr_comap : (d₂.comap (Fin.cases fr scr)).regs fr₀ = d.regs fr := hfr₂
  have htr := hw ▸ S.triple_lookup (s := memoryState fr₀ (d₂.comap (Fin.cases fr scr)))
    (by simpa only [memoryState, hfr_comap] using hok) hpfx_num
  obtain ⟨hvh, _, hcs⟩ := Memory.triple_iff.mp htr
  obtain ⟨y₃, hy₃, hst₃, hout₃, _⟩ := (hrun₀ fr₀ src₀ tmp₀ hd1 hd2 hd3 hd4).2
    w (L, prefixIndex k x.val) (d₂.comap (Fin.cases fr scr))
    (((hcp.seq hpi).bounded hd).comap (Fin.cases fr scr))
    (emitter_append_src hscr hlay h1_lay rfl)
    ⟨hw, by simpa only [memoryState, hfr_comap] using hok, hpfx_num⟩ hvh
  have hy₃_fr : y₃.regs fr₀ = d.regs fr :=
    (congrArg Memory.State.frontier (hst₃.trans hcs.2.2)).trans hfr_comap
  have hout0 : y₃.regs ⟨6, by omega⟩ = S.read L d.mem (prefixIndex k x.val) := by
    have ho := hout₃ 0
    rw [hcs.2.1] at ho
    rw [show (tmp₀ (Fin.castAdd (n + 1) 0) : Fin ((5 + (1 + n + 1)) + 1)) = ⟨6, by omega⟩ from
      Fin.ext (by simp [tmp₀])] at ho
    simpa [WordEncoding.encode, hms, memoryState, d₂, Data.set, hm1] using ho
  obtain ⟨hy_dst, hy_pres⟩ := emitter_post_step (dst := dst) hmap_inj hpres₂ hy₃_fr hout0
  exact ⟨(y₃.extend (Fin.cases fr scr) d₂).set dst ((y₃.extend (Fin.cases fr scr) d₂).regs (scr 5)),
    (hcp.seq (hpi.seq ((hy₃_fr ▸ ExecBounded.rename hmap_inj hy₃).seq ExecBounded.copy))).mono
      (by nlinarith only [memoryCost_eq_totalCost w _ _ ▸ htr.cost_le]),
    by simpa [hms, memoryState, Data.extend, d₂, Data.set, hm1] using
      congrArg Memory.State.mem (hst₃.trans hcs.2.2), hy_dst, hy_pres⟩

/-- Every `StorageBackend` admits a `LookupEmitter` (derived from `S.realizes_lookup`). -/
theorem StorageBackend.exists_lookupEmitter (S : StorageBackend) :
    Nonempty (LookupEmitter S) := by
  obtain ⟨n, C, emitR, hrun₀⟩ := S.realizes_lookup.mapSimulates .exactStandard
  let fr₀ : Fin ((5 + (1 + n + 1)) + 1) := 0
  let src₀ : Fin 5 → Fin ((5 + (1 + n + 1)) + 1) := fun k => (Fin.castAdd (1 + n + 1) k).succ
  let tmp₀ : Fin (1 + n + 1) → Fin ((5 + (1 + n + 1)) + 1) := fun j => (Fin.natAdd 5 j).succ
  obtain ⟨hd1, hd2, hd3, hd4⟩ := emitter_emitR_disj n
  have hnw₀ : ¬(emitR fr₀ src₀ tmp₀).ReadsWidth := (hrun₀ fr₀ src₀ tmp₀ hd1 hd2 hd3 hd4).1
  refine ⟨⟨5 + (1 + n + 1), 9 + C * (S.lookupCost + 1), fun lay fr rk rx dst scr =>
    .seq (copyBank lay (fun u => scr ⟨u.val, by omega⟩) (scr 0))
      (.seq (prefixIndexCode rx rk (scr 4))
        (.seq ((emitR fr₀ src₀ tmp₀).rename (Fin.cases fr scr)) (.op (.copy dst (scr 5))))),
    fun lay fr rk rx dst scr => not_or.mpr ⟨copyBank_not_readsWidth _ _ _,
      not_or.mpr ⟨prefixIndexCode_not_readsWidth rx rk (scr 4),
        not_or.mpr ⟨mt (Code.readsWidth_rename _ _).mp hnw₀, id⟩⟩⟩,
    exists_lookupEmitter_exec emitR hrun₀⟩⟩

/-! ## §3. Unshifted Lowering (`compileCode`) -/

/-- Single-instruction unshifted compilation for `extendBitOps`. -/
private def compileCustomOp {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ} :
    Op (extendBitOps .standard ops caps?) r → Code .standard (r + (4 * q + 1 + E.nScr))
  | .const d v => .op (.const (Fin.castAdd _ d) v)
  | .copy d s => .op (.copy (Fin.castAdd _ d) (Fin.castAdd _ s))
  | .load d a => .op (.load (Fin.castAdd _ d) (Fin.castAdd _ a))
  | .store a s => .op (.store (Fin.castAdd _ a) (Fin.castAdd _ s))
  | .alu (Sum.inl f) d args => .op (.alu f (Fin.castAdd _ d) (Fin.castAdd _ ∘ args))
  | .alu (Sum.inr i) d args =>
    let lift := Fin.castAdd (4 * q + 1 + E.nScr)
    let lay (u : Fin 4) : Fin (r + (4 * q + 1 + E.nScr)) :=
      Fin.natAdd r (Fin.castAdd E.nScr (Fin.castAdd 1 ⟨4 * i.val + u.val, by
        have hi : i.val < q := i.isLt
        have hu : u.val < 4 := u.isLt
        omega⟩))
    let fr : Fin (r + (4 * q + 1 + E.nScr)) :=
      Fin.natAdd r (Fin.castAdd E.nScr (Fin.natAdd (4 * q) 0))
    let scr (j : Fin E.nScr) : Fin (r + (4 * q + 1 + E.nScr)) :=
      Fin.natAdd r (Fin.natAdd (4 * q + 1) j)
    let a0 := args ⟨0, by simp [extendBitOps]⟩
    let a1 := args ⟨1, by simp [extendBitOps]⟩
    .seq (E.emit lay fr (lift a0) (lift a1) (lift d) scr)
      (clearScratchCode r (4 * q + 1) E.nScr)

/-- Compile an `extendBitOps`-extended `Code` into `Code .standard` using an unshifted
`TableBank` (requires memory accesses / probes to avoid `bank.region`). -/
def compileCode {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : Code (extendBitOps .standard ops caps?) r) :
    Code .standard (r + (4 * q + 1 + E.nScr)) :=
  expandCode (compileCustomOp E q) (Fin.castAdd (4 * q + 1 + E.nScr)) c

private theorem compileCustomOp_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    (q : ℕ) {r : ℕ} {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (o : Op (extendBitOps .standard ops caps?) r) (ho : ¬o.ReadsWidth) :
    ¬(compileCustomOp E q o).ReadsWidth := by
  cases o with
  | const | copy | load | store => exact id
  | alu f _ _ =>
    cases f with
    | inl g =>
      dsimp only [compileCustomOp, Code.ReadsWidth, Op.ReadsWidth, extendBitOps,
        Basis.ReadsWidth] at ho ⊢
      exact ho
    | inr i =>
      exact not_or.mpr ⟨E.not_readsWidth _ _ _ _ _ _, clearScratchCode_not_readsWidth _ _ _⟩

theorem compileCode_not_readsWidth {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : Code (extendBitOps .standard ops caps?) r) (hc : ¬c.ReadsWidth) :
    ¬(compileCode E q c).ReadsWidth :=
  expandCode_not_readsWidth (compileCustomOp_not_readsWidth E q) hc

/-- Generic ALU evaluation lifts through a register-update-commuting data embedding
(used here and by downstream `Lowering`). -/
theorem lift_stdAlu_eval {B : Basis} {r r' w : ℕ} (lift : Fin r → Fin r') (emb : Data r → Data r')
    {g : B.Op} {d : Fin r} {args : Fin (B.Arity g) → Fin r} {x y : Data r}
    (hset : ∀ (i : Fin r) v, (emb x).set (lift i) v = emb (x.set i v))
    (ho : (Op.alu g d args : Op B r).eval w x = some y) :
    (Op.alu g (lift d) (lift ∘ args) : Op B r').eval w (emb x) = some (emb y) := by
  rcases Option.bind_eq_some_iff.mp ho with ⟨val, hv, hp⟩
  dsimp only [Data.put] at hp
  split_ifs at hp with hfit
  obtain rfl := Option.some.inj hp
  have hval : (emb x).regs ∘ (lift ∘ args) = x.regs ∘ args := funext fun a => by
    have h := congrArg (fun z => z.regs (lift (args a))) (hset (args a) (x.regs (args a))).symm
    have hself : x.set (args a) (x.regs (args a)) = x :=
      Data.ext (Function.update_eq_self (args a) x.regs) rfl
    simpa [hself] using h
  dsimp only [Op.eval, Bind.bind, Option.bind, Data.put]
  rw [hval, hv]
  simpa [hfit] using congrArg some (hset d val)

private theorem compileAluLookup_post_eq {r nPre nExtra nScr : ℕ}
    (env : Fin nPre → ℕ) (scr : Fin nScr → Fin (r + (nPre + nExtra)))
    (hscr_ge : ∀ j, r + nPre ≤ (scr j).val)
    {d : Fin r} {val : ℕ} {x : Data r} {tabMem : ℕ → ℕ} {z : Data (r + (nPre + nExtra))}
    (hzm : z.mem = tabMem)
    (hzd : z.regs (Fin.castAdd (nPre + nExtra) d) = val)
    (hzpres : ∀ reg, reg ≠ Fin.castAdd (nPre + nExtra) d → (∀ j, scr j ≠ reg) →
      z.regs reg = ({ embedData (Fin.append env (fun _ : Fin nExtra => 0)) x with
        mem := tabMem } : Data (r + (nPre + nExtra))).regs reg) :
    let scr' : Fin nExtra → ℕ := fun k => z.regs (Fin.natAdd r (Fin.natAdd nPre k))
    z = { embedData (Fin.append env scr') (x.set d val) with mem := tabMem } := by
  refine Data.ext (funext fun u => ?_) hzm
  refine Fin.addCases (fun a => ?_) (Fin.addCases (fun u => ?_) (fun k => ?_)) u
  · have hne : ∀ j, scr j ≠ Fin.castAdd (nPre + nExtra) a := fun j => by grind
    by_cases had : a = d
    · subst had
      grind
    · have := hzpres (Fin.castAdd (nPre + nExtra) a) (by grind) hne
      grind
  · have := hzpres (Fin.natAdd r (Fin.castAdd nExtra u)) (by grind) (fun j => by grind)
    simpa [embedData, Fin.append_right, Fin.append_left] using this
  · simp [embedData, Fin.append_right]

private theorem compileAluLookup_execBounded {S : StorageBackend} (E : LookupEmitter S)
    {q r w nExtra nPre : ℕ} (bank : TableBank S q)
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) (env : Fin nPre → ℕ) (henv_bd : ∀ u, Fits w (env u))
    (hpre : 4 * q + 1 ≤ nPre)
    (henv_lay : ∀ (i : Fin q) (j : Fin 4),
      env ⟨4 * i.val + j.val, by linarith [i.isLt, j.isLt]⟩ = tableLayoutWords (bank.layouts i) j)
    (henv_fr : env ⟨4 * q, by omega⟩ = bank.tableEnd)
    (hscr_le : E.nScr ≤ nExtra)
    {i : Fin q} {d : Fin r}
    {args : Fin ((extendBitOps .standard ops caps?).Arity (Sum.inr i)) → Fin r}
    {x y : Data r} {tabMem : ℕ → ℕ}
    (hrep : bank.Rep tabMem) (htab_bd : ∀ a, Fits w (tabMem a)) (hx : x.Bounded w)
    (he : Op.eval w (Op.alu (.inr i) d args :
      Op (extendBitOps .standard ops caps?) r) x = some y) :
    let lift : Fin r → Fin (r + (nPre + nExtra)) := Fin.castAdd (nPre + nExtra)
    let lay (u : Fin 4) : Fin (r + (nPre + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra ⟨4 * i.val + u.val, by linarith [i.isLt, u.isLt]⟩)
    let fr : Fin (r + (nPre + nExtra)) := Fin.natAdd r (Fin.castAdd nExtra ⟨4 * q, by omega⟩)
    let scr (j : Fin E.nScr) : Fin (r + (nPre + nExtra)) :=
      Fin.natAdd r (Fin.natAdd nPre ⟨j.val, lt_of_lt_of_le j.isLt hscr_le⟩)
    let a0 := args ⟨0, by simp [extendBitOps]⟩
    let a1 := args ⟨1, by simp [extendBitOps]⟩
    let x' : Data (r + (nPre + nExtra)) :=
      { embedData (Fin.append env (fun _ : Fin nExtra => 0)) x with mem := tabMem }
    let y' : Data (r + (nPre + nExtra)) :=
      { embedData (Fin.append env (fun _ : Fin nExtra => 0)) y with mem := tabMem }
    ExecBounded w bank.tableEnd (.seq (E.emit lay fr (lift a0) (lift a1) (lift d) scr)
      (clearScratchCode r nPre nExtra)) x' y' (E.cost + nExtra) := by
  intro lift lay fr scr a0 a1 x' y'
  obtain ⟨val, hval, hput⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨hcap_all, hxlt, rfl⟩ := extendBitOps_interp_inr_eq_some.mp hval
  obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hput
  obtain ⟨cap, hcap_eq, hcap_le⟩ := hcaps i
  have hk_le : x.regs a0 ≤ bank.caps i := (hcap_all cap hcap_eq).trans hcap_le
  have hfr_eq : x'.regs fr = bank.tableEnd := by
    simp only [x', fr, embedData_regs_natAdd, Fin.append_left, henv_fr]
  have hextra_bd : ∀ j : Fin (nPre + nExtra), Fits w (Fin.append env (fun _ => 0) j) :=
    Fin.addCases (fun u => by simpa [Fin.append_left] using henv_bd u)
      (fun _ => by simp [Fin.append_right])
  obtain ⟨hw, hlok, hnum, hcapw⟩ := hok.2 i
  obtain ⟨z, hz, hzm, hzd, hzpres⟩ := E.execBounded lay fr (lift a0) (lift a1) (lift d)
    scr (bank.layouts i) (bank.caps i) (x.regs a0) ⟨x.regs a1, hxlt⟩ x'
    (fun a b h => Fin.ext (by grind))
    (fun j => ⟨by grind, by grind, by grind, by grind, fun _ => by grind⟩)
    ⟨(embedData_bounded hextra_bd hx).1, htab_bd⟩
    (funext fun u => by
      simp only [x', lay, Function.comp_apply, embedData_regs_natAdd, Fin.append_left, henv_lay])
    hw (hfr_eq ▸ hlok) hnum hcapw hk_le (by simp [x', lift]) (by simp [x', lift])
  have hval_eq : z.regs (lift d) = ops i (x.regs a0) ⟨x.regs a1, hxlt⟩ := by
    rw [hzd]
    simpa [hops, x'] using hrep i (x.regs a0) ⟨x.regs a1, hxlt⟩ hk_le
  have hz_eq := compileAluLookup_post_eq env scr (fun j => by grind) hzm hval_eq hzpres
  have hclr' : ExecBounded (B := .standard) w bank.tableEnd
      (clearScratchCode r nPre nExtra) z y' nExtra := by
    rw [hz_eq]
    exact ExecBounded.of_execWithin_regOnly (clearScratchCode_isRegOnly r nPre nExtra)
      (clearScratchCode_execWithin { x.set d _ with mem := tabMem } env _)
  rw [hfr_eq] at hz
  exact hz.seq hclr'

private theorem customOp_eval_mem_eq {q r w : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} {i : Fin q} {d : Fin r}
    {args : Fin ((extendBitOps .standard ops caps?).Arity (.inr i)) → Fin r} {x y : Data r}
    (ho : (Op.alu (.inr i) d args : Op (extendBitOps .standard ops caps?) r).eval w x = some y) :
    y.mem = x.mem := by
  obtain ⟨_, _, hput⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hput
  rfl

private theorem compileCustomOp_execBounded {S : StorageBackend} (E : LookupEmitter S)
    {q r w : ℕ} (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {o : Op (extendBitOps .standard ops caps?) r} {x y : Data r}
    (hrep : bank.Rep x.mem) (hx : x.Bounded w) (hro : IsRegOnlyOp o)
    (ho : o.eval w x = some y) :
    ∃ y', ExecBounded w bank.tableEnd (compileCustomOp E q o)
      (embedData (Fin.append bank.env (fun _ => 0)) x) y' (max 1 (E.cost + E.nScr)) ∧
      y' = embedData (Fin.append bank.env (fun _ => 0)) y := by
  let extra : Fin (4 * q + 1 + E.nScr) → ℕ := Fin.append bank.env (fun _ => 0)
  cases o with
  | const d v =>
    simp only [Op.eval_const, Data.put] at ho
    split_ifs at ho with hv
    obtain rfl := Option.some.inj ho
    exact ⟨_, (ExecBounded.const hv).mono (Nat.le_max_left 1 _), by simp [embedData_set]⟩
  | copy d s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    exact ⟨_, ExecBounded.copy.mono (Nat.le_max_left 1 _), by simp⟩
  | load _ _ | store _ _ => exact hro.elim
  | alu f d args =>
    cases f with
    | inl g =>
      have ho' := lift_stdAlu_eval (B := .standard) (Fin.castAdd (4 * q + 1 + E.nScr))
        (embedData extra) (fun i v => (embedData_set extra x i v).symm)
        (show (Op.alu g d args : Op .standard r).eval w x = some y from ho)
      exact ⟨_, (ExecBounded.op (L := bank.tableEnd)
        (Op.BoundedAccess.of_isRegOnly (by simp [IsRegOnlyOp])) ho').mono
        (Nat.le_max_left 1 _), rfl⟩
    | inr i =>
      have hym := customOp_eval_mem_eq ho
      have halu := compileAluLookup_execBounded E bank hops hcaps hok bank.env
        (bank.env_bounded hok) (le_refl _) (fun i' j => bank.env_layout i' j) bank.env_end
        (le_refl _) hrep hx.2 hx ho
      exact ⟨_, halu.mono (Nat.le_max_right 1 _), Data.ext rfl hym.symm⟩

theorem compileCode_traceExec {S : StorageBackend} (E : LookupEmitter S) {q r w : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {c : Code (extendBitOps .standard ops caps?) r}
    {x y : Data r} {n : ℕ} {ts : List Probe}
    (hrep : bank.Rep x.mem) (hx : x.Bounded w) (ht : TraceExec w c x y n ts)
    (hdisj : ∀ a ∈ Probe.writes ts, a ∉ bank.region) :
    ExecWithin w (compileCode E q c) (embedData (Fin.append bank.env (fun _ => 0)) x)
      (embedData (Fin.append bank.env (fun _ => 0)) y) (max 1 (E.cost + E.nScr) * n) := by
  let Inv : List Probe → Data r → Prop :=
    fun us d => bank.Rep d.mem ∧ d.Bounded w ∧ ∀ a ∈ Probe.writes us, a ∉ bank.region
  refine expandCode_traceExec (embedData (Fin.append bank.env (fun _ => 0))) Inv
    (Nat.le_max_left 1 _) (fun t d => by rw [Cond.holds_rename, comap_embedData])
    (fun o x₀ y₀ us ho ⟨hrep₀, hx₀, hnw⟩ => ?_) ht ⟨hrep, hx, hdisj⟩
  have hdisj_o : ∀ a ∈ Probe.writes (o.probes x₀), a ∉ bank.region := fun a ha =>
    hnw a (by
      rw [Probe.writes_append]
      exact Finset.mem_union_left _ ha)
  have hrep₁ : bank.Rep y₀.mem := fun i k arg hk => by
    have hm := Op.eval_modifies ho
    rw [S.read_congr (hok.2 i).2.1.1 ((prefixIndex_lt hk arg.isLt).trans_eq (hok.2 i).2.2.1.symm)
      fun a ha => hm a fun hm' => hdisj_o a hm' (Set.mem_iUnion.mpr ⟨i, ha⟩)]
    exact hrep₀ i k arg hk
  have hnw₁ : ∀ a ∈ Probe.writes us, a ∉ bank.region := fun a ha =>
    hnw a (by
      rw [Probe.writes_append]
      exact Finset.mem_union_right _ ha)
  have hx₁ : y₀.Bounded w := (Exec.op ho).bounded hx₀
  cases o with
  | store a s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    exact ⟨ExecWithin.mono (by
        simpa [compileCustomOp, embedData, Data.write] using
          ExecWithin.store (B := .standard) (w := w)
            (x := embedData (Fin.append bank.env fun _ : Fin E.nScr => 0) x₀)
            (a := Fin.castAdd _ a) (s := Fin.castAdd _ s))
        (Nat.le_max_left 1 _),
      hrep₁, hx₁, hnw₁⟩
  | load d a =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    let x' := embedData (Fin.append bank.env fun _ : Fin E.nScr => 0) x₀
    have hld : ExecWithin (B := .standard) w
        (Code.op (.load (Fin.castAdd _ d) (Fin.castAdd _ a)))
        x' (x'.set (Fin.castAdd _ d) (x₀.mem (x₀.regs a))) 1 := by
      simpa [x', show x'.mem = x₀.mem from rfl] using
        ExecWithin.load (B := .standard) (w := w) (x := x')
          (d := Fin.castAdd (4 * q + 1 + E.nScr) d)
          (a := Fin.castAdd (4 * q + 1 + E.nScr) a)
    exact ⟨(embedData_set _ x₀ d (x₀.mem (x₀.regs a))).symm ▸ hld.mono (Nat.le_max_left 1 _),
      hrep₁, hx₁, hnw₁⟩
  | const d v | copy d s | alu _ _ _ =>
    have hbo := compileCustomOp_execBounded E bank hops hcaps hok hrep₀ hx₀ (by simp [IsRegOnlyOp])
      ho
    obtain ⟨_, hy', rfl⟩ := hbo
    exact ⟨hy'.toExecWithin, hrep₁, hx₁, hnw₁⟩

/-! ## §4. Relocated Lowering (`compileCodeReloc`) -/

/-- Relocated read-only environment: `bank.env` followed by `[base, len]`. -/
private def TableBank.relocEnv {S : StorageBackend} {q : ℕ} (B : TableBank S q) (base len : ℕ) :
    Fin (4 * q + 3) → ℕ :=
  Fin.append (m := 4 * q + 1) (n := 2) B.env ![base, len]

private theorem TableBank.relocEnv_bounded {S : StorageBackend} {q w : ℕ} {B : TableBank S q}
    (hok : B.Ok w) {base len : ℕ} (hb : Fits w base) (hl : Fits w len)
    (u : Fin (4 * q + 3)) : Fits w ((B.relocEnv base len) u) := by
  refine Fin.addCases (m := 4 * q + 1) (n := 2)
    (fun v => by simpa [TableBank.relocEnv, Fin.append_left] using B.env_bounded hok v)
    (fun j => by fin_cases j <;> simp [TableBank.relocEnv, Fin.append_right, hb, hl]) u

/-- 3-step address relocation gadget: `dst := if aReg < rBase then aReg else aReg + rLen`. -/
private def shiftAddrCode {r : ℕ} (aReg rBase rLen dst : Fin r) : Code .standard r :=
  .branch (.lt aReg rBase) (.op (.copy dst aReg)) (.op (Op.bin .add dst aReg rLen))

private theorem shiftAddrCode_not_readsWidth {r : ℕ} (aReg rBase rLen dst : Fin r) :
    ¬(shiftAddrCode aReg rBase rLen dst).ReadsWidth := by
  intro h
  simp only [shiftAddrCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin] at h
  rcases h with h | h <;> cases h

private theorem shiftAddrCode_execBounded {r w L : ℕ} (aReg rBase rLen dst : Fin r) (d : Data r)
    (base len : ℕ) (hb : d.regs rBase = base) (hl : d.regs rLen = len)
    (hfit : Fits w (shiftAddr base len (d.regs aReg))) :
    ExecBounded w L (shiftAddrCode aReg rBase rLen dst) d
      (d.set dst (shiftAddr base len (d.regs aReg))) 3 := by
  by_cases ha : d.regs aReg < base
  · have hcond : (Cond.lt aReg rBase).Holds d := by simpa [Cond.Holds, hb] using ha
    have hst : ExecBounded w L (.op (.copy (B := .standard) dst aReg)) d
        (d.set dst (shiftAddr base len (d.regs aReg))) 1 := by
      rw [shiftAddr_lt ha]
      exact ExecBounded.copy
    exact (ExecBounded.branch_pos hcond hst).mono (by omega)
  · have hcond : ¬(Cond.lt aReg rBase).Holds d := by simpa [Cond.Holds, hb] using ha
    have hadd : ExecBounded w L (Code.op (B := .standard) (Op.bin .add dst aReg rLen)) d
        (d.set dst (shiftAddr base len (d.regs aReg))) 1 := by
      rw [shiftAddr_ge (Nat.not_lt.mp ha)]
      simpa [BinOp.eval, hl] using ExecBounded.bin (w := w) (L := L)
        (f := .add) (d := dst) (i := aReg) (j := rLen) (x := d)
        (by simpa [BinOp.eval, hl, shiftAddr_ge (Nat.not_lt.mp ha)] using hfit)
    exact (ExecBounded.branch_neg hcond hadd).mono (by omega)

/-- Single-instruction relocated compilation for `extendBitOps`. -/
private def compileCustomOpReloc {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ} :
    Op (extendBitOps .standard ops caps?) r → Code .standard (r + (4 * q + 3 + max 1 E.nScr))
  | .const d v => .op (.const (Fin.castAdd _ d) v)
  | .copy d s => .op (.copy (Fin.castAdd _ d) (Fin.castAdd _ s))
  | .load d a =>
    let lift := Fin.castAdd (4 * q + 3 + max 1 E.nScr)
    let rBase : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2)))
    let rLen : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
    let s0 : Fin (r + (4 * q + 3 + max 1 E.nScr)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
    .seq (shiftAddrCode (lift a) rBase rLen s0)
      (.seq (.op (.load (lift d) s0)) (.op (.const s0 0)))
  | .store a s =>
    let lift := Fin.castAdd (4 * q + 3 + max 1 E.nScr)
    let rBase : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2)))
    let rLen : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
    let s0 : Fin (r + (4 * q + 3 + max 1 E.nScr)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
    .seq (shiftAddrCode (lift a) rBase rLen s0)
      (.seq (.op (.store s0 (lift s))) (.op (.const s0 0)))
  | .alu (Sum.inl f) d args => .op (.alu f (Fin.castAdd _ d) (Fin.castAdd _ ∘ args))
  | .alu (Sum.inr i) d args =>
    let lift := Fin.castAdd (4 * q + 3 + max 1 E.nScr)
    let lay (u : Fin 4) : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.castAdd 3 ⟨4 * i.val + u.val, by
        have hi : i.val < q := i.isLt
        have hu : u.val < 4 := u.isLt
        omega⟩))
    let fr : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) ⟨4 * q, by omega⟩)
    let scr (j : Fin E.nScr) : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.natAdd (4 * q + 3) ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right _ _)⟩)
    let a0 := args ⟨0, by simp [extendBitOps]⟩
    let a1 := args ⟨1, by simp [extendBitOps]⟩
    .seq (E.emit lay fr (lift a0) (lift a1) (lift d) scr)
      (clearScratchCode r (4 * q + 3) (max 1 E.nScr))

/-- Compile an `extendBitOps`-extended `Code` with address relocation around
`[base, base + len)`, removing table write-avoidance obligations. -/
def compileCodeReloc {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : Code (extendBitOps .standard ops caps?) r) :
    Code .standard (r + (4 * q + 3 + max 1 E.nScr)) :=
  expandCode (compileCustomOpReloc E q) (Fin.castAdd (4 * q + 3 + max 1 E.nScr)) c

private theorem compileCustomOpReloc_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    (q : ℕ) {r : ℕ} {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (o : Op (extendBitOps .standard ops caps?) r) (ho : ¬o.ReadsWidth) :
    ¬(compileCustomOpReloc E q o).ReadsWidth := by
  cases o with
  | const | copy => exact id
  | load _ _ | store _ _ =>
    intro h
    rcases h with h | (h | h)
    · exact shiftAddrCode_not_readsWidth _ _ _ _ h
    · cases h
    · cases h
  | alu f _ _ =>
    cases f with
    | inl g =>
      dsimp only [compileCustomOpReloc, Code.ReadsWidth, Op.ReadsWidth, extendBitOps,
        Basis.ReadsWidth] at ho ⊢
      exact ho
    | inr i =>
      exact not_or.mpr ⟨E.not_readsWidth _ _ _ _ _ _, clearScratchCode_not_readsWidth _ _ _⟩

theorem compileCodeReloc_not_readsWidth {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : Code (extendBitOps .standard ops caps?) r) (hc : ¬c.ReadsWidth) :
    ¬(compileCodeReloc E q c).ReadsWidth :=
  expandCode_not_readsWidth (compileCustomOpReloc_not_readsWidth E q) hc

/-- Relocated machine-state embedding inserting read-only table memory at `[base, base + len)`
and storing `bank.relocEnv base len` in fresh registers. -/
def relocEmb {S : StorageBackend} {q r : ℕ} (E : LookupEmitter S)
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) :
    Data (r + (4 * q + 3 + max 1 E.nScr)) :=
  { embedData (Fin.append (bank.relocEnv base len) (fun _ => 0)) x with
    mem := memInsert base len tabMem x.mem }

/-- `relocEmb` preserves original client registers at `Fin.castAdd`. -/
@[simp] theorem relocEmb_regs_castAdd {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (i : Fin r) :
    (relocEmb E bank base len tabMem x).regs (Fin.castAdd (4 * q + 3 + max 1 E.nScr) i) =
      x.regs i := by
  simp [relocEmb, embedData]

/-- `relocEmb` stores `bank.env`, `[base, len]`, and zeroed scratch at `Fin.natAdd`. -/
@[simp] theorem relocEmb_regs_natAdd {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r)
    (u : Fin (4 * q + 3 + max 1 E.nScr)) :
    (relocEmb E bank base len tabMem x).regs (Fin.natAdd r u) =
      Fin.append (Fin.append bank.env ![base, len]) (fun _ => 0) u := by
  simp [relocEmb, TableBank.relocEnv]

/-- `relocEmb` inserts `tabMem` over `[base, base + len)` into memory. -/
@[simp] theorem relocEmb_mem {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) :
    (relocEmb E bank base len tabMem x).mem = memInsert base len tabMem x.mem := by rfl

private theorem relocEmb_set {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (z : Data r) (d : Fin r) (v : ℕ) :
    (relocEmb E bank base len tabMem z).set (Fin.castAdd (4 * q + 3 + max 1 E.nScr) d) v =
      relocEmb E bank base len tabMem (z.set d v) :=
  Data.ext (by
    have h := congrArg Data.regs
      (embedData_set
        (Fin.append (bank.relocEnv base len) (fun _ : Fin (max 1 E.nScr) => 0)) z d v).symm
    simpa [relocEmb, Data.set] using h) rfl

private theorem relocEmb_holds {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (t : Cond r) (z : Data r) :
    (t.rename (Fin.castAdd (4 * q + 3 + max 1 E.nScr))).Holds
      (relocEmb E bank base len tabMem z) ↔ t.Holds z := by
  cases t <;> simp [Cond.Holds, Cond.rename, relocEmb, embedData]

private theorem relocEmb_reset_s0 {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (addr : ℕ) :
    ((relocEmb E bank base len tabMem x).set
      (Fin.natAdd r (Fin.natAdd (4 * q + 3)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)) addr).set
      (Fin.natAdd r (Fin.natAdd (4 * q + 3)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)) 0 =
      relocEmb E bank base len tabMem x := by
  let s0 : Fin (r + (4 * q + 3 + max 1 E.nScr)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
  change ((relocEmb E bank base len tabMem x).set s0 addr).set s0 0 =
    relocEmb E bank base len tabMem x
  have hs0 : (relocEmb E bank base len tabMem x).regs s0 = 0 :=
    (relocEmb_regs_natAdd E bank base len tabMem x _).trans (Fin.append_right _ _ _)
  rw [Data.set_set, ← hs0, Data.set_eq_self]

private theorem reloc_shift_seq_const {S : StorageBackend} (E : LookupEmitter S) {q r w L' : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x y : Data r) (aReg : Fin r)
    (mid : Code .standard (r + (4 * q + 3 + max 1 E.nScr)))
    {z : Data (r + (4 * q + 3 + max 1 E.nScr))}
    (hfit : Fits w (shiftAddr base len (x.regs aReg)))
    (hmid : ExecBounded w L' mid
      ((relocEmb E bank base len tabMem x).set
        (Fin.natAdd r (Fin.natAdd (4 * q + 3)
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩))
        (shiftAddr base len (x.regs aReg))) z 1)
    (heq : z.set (Fin.natAdd r (Fin.natAdd (4 * q + 3)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)) 0 =
      relocEmb E bank base len tabMem y) :
    ExecBounded w L'
      (.seq (shiftAddrCode (Fin.castAdd (4 * q + 3 + max 1 E.nScr) aReg)
          (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2))))
          (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2))))
          (Fin.natAdd r (Fin.natAdd (4 * q + 3)
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)))
        (.seq mid (.op (.const (Fin.natAdd r (Fin.natAdd (4 * q + 3)
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)) 0))))
      (relocEmb E bank base len tabMem x) (relocEmb E bank base len tabMem y) 5 := by
  have hxa : (relocEmb E bank base len tabMem x).regs
      (Fin.castAdd (4 * q + 3 + max 1 E.nScr) aReg) = x.regs aReg :=
    relocEmb_regs_castAdd E bank base len tabMem x aReg
  have hs := shiftAddrCode_execBounded (L := L')
    (Fin.castAdd (4 * q + 3 + max 1 E.nScr) aReg)
    (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2))))
    (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2))))
    (Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩))
    (relocEmb E bank base len tabMem x) base len (by simp) (by simp) (by simpa [hxa] using hfit)
  exact heq ▸ (hxa ▸ hs).seq (hmid.seq (ExecBounded.const (fits_zero w)))

private theorem reloc_load_step {S : StorageBackend} (E : LookupEmitter S) {q r w L' : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (aReg d : Fin r)
    (ha_lt : shiftAddr base len (x.regs aReg) < L')
    (hfit : Fits w (shiftAddr base len (x.regs aReg))) :
    let nExtra := max 1 E.nScr
    let lift := Fin.castAdd (4 * q + 3 + nExtra)
    let rBase : Fin (r + (4 * q + 3 + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra (Fin.natAdd (4 * q + 1) (0 : Fin 2)))
    let rLen : Fin (r + (4 * q + 3 + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
    let s0 : Fin (r + (4 * q + 3 + nExtra)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
    ExecBounded w L' (.seq (shiftAddrCode (lift aReg) rBase rLen s0)
        (.seq (.op (.load (lift d) s0)) (.op (.const s0 0))))
      (relocEmb E bank base len tabMem x)
      (relocEmb E bank base len tabMem (x.set d (x.mem (x.regs aReg)))) 5 := by
  intro nExtra lift rBase rLen s0
  let x1 := (relocEmb E bank base len tabMem x).set s0 (shiftAddr base len (x.regs aReg))
  refine reloc_shift_seq_const E bank base len tabMem x _ aReg (.op (.load (lift d) s0))
    (z := x1.set (lift d) (x.mem (x.regs aReg))) hfit ?_ ?_
  · have hmem : x1.mem (x1.regs s0) = x.mem (x.regs aReg) := by
      simp only [x1, Data.set_mem, Data.set_regs, Function.update_self, relocEmb_mem,
        memInsert_shiftAddr]
    exact hmem ▸ ExecBounded.load (B := .standard) (w := w) (L := L') (d := lift d) (a := s0)
      (x := x1) (by simpa only [x1, Data.set_regs, Function.update_self] using ha_lt)
  · have hcomm : (x1.set (lift d) (x.mem (x.regs aReg))).set s0 0 =
        (x1.set s0 0).set (lift d) (x.mem (x.regs aReg)) :=
      Data.ext (Function.update_comm (Fin.castAdd_ne_natAdd d _) _ _ _) rfl
    rw [hcomm, relocEmb_reset_s0 E bank base len tabMem x, relocEmb_set]

private theorem reloc_store_step {S : StorageBackend} (E : LookupEmitter S) {q r w L' : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (aReg s : Fin r)
    (ha_lt : shiftAddr base len (x.regs aReg) < L')
    (hfit : Fits w (shiftAddr base len (x.regs aReg))) :
    let nExtra := max 1 E.nScr
    let lift := Fin.castAdd (4 * q + 3 + nExtra)
    let rBase : Fin (r + (4 * q + 3 + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra (Fin.natAdd (4 * q + 1) (0 : Fin 2)))
    let rLen : Fin (r + (4 * q + 3 + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
    let s0 : Fin (r + (4 * q + 3 + nExtra)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
    ExecBounded w L' (.seq (shiftAddrCode (lift aReg) rBase rLen s0)
        (.seq (.op (.store s0 (lift s))) (.op (.const s0 0))))
      (relocEmb E bank base len tabMem x)
      (relocEmb E bank base len tabMem (x.write (x.regs aReg) (x.regs s))) 5 := by
  intro nExtra lift rBase rLen s0
  let x1 := (relocEmb E bank base len tabMem x).set s0 (shiftAddr base len (x.regs aReg))
  let x2 := x1.write (x1.regs s0) (x1.regs (lift s))
  refine reloc_shift_seq_const E bank base len tabMem x _ aReg (.op (.store s0 (lift s)))
    hfit (ExecBounded.store (B := .standard) (w := w) (L := L') (a := s0) (s := lift s)
      (x := x1) (by simpa only [x1, Data.set_regs, Function.update_self] using ha_lt)) ?_
  have hmem :
      x2.mem = (relocEmb E bank base len tabMem (x.write (x.regs aReg) (x.regs s))).mem := by
    dsimp only [x2, x1, Data.write_mem, Data.set_regs]
    rw [Function.update_self, Function.update_of_ne (Fin.castAdd_ne_natAdd s _),
      relocEmb_regs_castAdd]
    exact memInsert_update_shiftAddr base len tabMem x.mem (x.regs aReg) (x.regs s)
  exact Data.ext (by
      dsimp only [x2, x1, Data.set_regs, Data.write_regs]
      exact congrArg Data.regs (relocEmb_reset_s0 E bank base len tabMem x _))
    hmem

private theorem reloc_shiftAddr_bounds {w L L' base len : ℕ} {x_a : ℕ}
    (hL_le : L + len ≤ L') (hL_fit : Fits w (L + len)) (hx : Fits w x_a) (hb : x_a < L) :
    shiftAddr base len x_a < L' ∧ Fits w (shiftAddr base len x_a) := by
  grind [Fits]

private theorem relocEmb_tab_rep {S : StorageBackend} (E : LookupEmitter S) {q r w : ℕ}
    (bank : TableBank S q) (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ)
    (hrep : bank.Rep tabMem) (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (x : Data r) : bank.Rep (relocEmb E bank base len tabMem x).mem := fun i₀ k x₀ hk => by
  rw [relocEmb_mem, S.read_congr (hok.2 i₀).2.1.1
    ((prefixIndex_lt hk x₀.isLt).trans_eq (hok.2 i₀).2.2.1.symm) fun a ha =>
    memInsert_tab tabMem x.mem (hreg a (Set.mem_iUnion.mpr ⟨i₀, ha⟩)).1
      (hreg a (Set.mem_iUnion.mpr ⟨i₀, ha⟩)).2]
  exact hrep i₀ k x₀ hk

private theorem relocEmb_mem_bounded {S : StorageBackend} (E : LookupEmitter S) {q r w : ℕ}
    (bank : TableBank S q) {base len : ℕ} (tabMem : ℕ → ℕ)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    {x : Data r} (hx : x.Bounded w) (a : ℕ) :
    Fits w ((relocEmb E bank base len tabMem x).mem a) := by
  rw [relocEmb_mem]
  have := hx.2 a
  have := hx.2 (a - len)
  have := htab_bd a
  grind

private theorem relocEnv_env_layout {S : StorageBackend} {q : ℕ} (bank : TableBank S q)
    (base len : ℕ) (i : Fin q) (j : Fin 4) :
    (bank.relocEnv base len) ⟨4 * i.val + j.val, by omega⟩ =
      tableLayoutWords (bank.layouts i) j := by
  rw [show (⟨4 * i.val + j.val, by omega⟩ : Fin (4 * q + 3)) =
      Fin.castAdd 2 (Fin.castAdd 1 ⟨4 * i.val + j.val, by omega⟩) from rfl,
    TableBank.relocEnv, Fin.append_left]
  exact bank.env_layout i j

private theorem relocEnv_env_end {S : StorageBackend} {q : ℕ} (bank : TableBank S q)
    (base len : ℕ) :
    (bank.relocEnv base len) ⟨4 * q, by omega⟩ = bank.tableEnd := by
  rw [show (⟨4 * q, by omega⟩ : Fin (4 * q + 3)) =
      Fin.castAdd 2 (Fin.natAdd (4 * q) 0) from rfl,
    TableBank.relocEnv, Fin.append_left]
  exact bank.env_end

private theorem reloc_aluInr_execBounded {S : StorageBackend} (E : LookupEmitter S) {q r w L' : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    (hle : bank.tableEnd ≤ L') (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (hfb : Fits w base) (hfl : Fits w len)
    {i : Fin q} {d : Fin r}
    {args : Fin ((extendBitOps .standard ops caps?).Arity (Sum.inr i)) → Fin r}
    {x y : Data r} (hx : x.Bounded w)
    (ho : Op.eval w (Op.alu (.inr i) d args : Op (extendBitOps .standard ops caps?) r) x =
      some y) :
    ExecBounded w L' (compileCustomOpReloc E q (Op.alu (.inr i) d args))
      (relocEmb E bank base len tabMem x) (relocEmb E bank base len tabMem y)
      (max 5 (E.cost + max 1 E.nScr)) := by
  have hym := customOp_eval_mem_eq ho
  have halu := compileAluLookup_execBounded E bank hops hcaps hok (bank.relocEnv base len)
    (bank.relocEnv_bounded hok hfb hfl) (by omega)
    (relocEnv_env_layout bank base len) (relocEnv_env_end bank base len)
    (le_max_right 1 E.nScr) (relocEmb_tab_rep E bank hok tabMem hrep hreg x)
    (relocEmb_mem_bounded E bank tabMem htab_bd hx) hx ho
  have heq : { embedData (Fin.append (bank.relocEnv base len) fun _ => 0) y with
      mem := (relocEmb E bank base len tabMem x).mem } = relocEmb E bank base len tabMem y :=
    Data.ext rfl (by simp [relocEmb, hym])
  exact heq ▸ (halu.mono_bound hle).mono (le_max_right 5 _)

private theorem reloc_op_execBounded {S : StorageBackend} (E : LookupEmitter S) {q r w L L' : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    (hle : bank.tableEnd ≤ L') (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (hfb : Fits w base) (hfl : Fits w len) (hL_le : L + len ≤ L') (hL_fit : Fits w (L + len))
    {o : Op (extendBitOps .standard ops caps?) r} {x y : Data r}
    (hx : x.Bounded w) (hb : o.BoundedAccess L x) (ho : o.eval w x = some y) :
    y.Bounded w ∧ ExecBounded w L' (compileCustomOpReloc E q o)
      (relocEmb E bank base len tabMem x) (relocEmb E bank base len tabMem y)
      (max 5 (E.cost + max 1 E.nScr)) := by
  refine ⟨(Exec.op ho).bounded hx, ?_⟩
  cases o with
  | const d v =>
    simp only [Op.eval_const, Data.put] at ho
    split_ifs at ho with hv
    obtain rfl := Option.some.inj ho
    exact (relocEmb_set E bank base len tabMem x d v) ▸ (ExecBounded.const hv).mono (by omega)
  | copy d s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    have hxs := relocEmb_regs_castAdd E bank base len tabMem x s
    rw [← relocEmb_set E bank base len tabMem x d (x.regs s), ← hxs]
    exact ExecBounded.copy.mono (by omega)
  | load d a =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    obtain ⟨hsh_lt, hfit_a⟩ := reloc_shiftAddr_bounds (base := base) hL_le hL_fit (hx.1 a) hb
    exact (reloc_load_step E bank base len tabMem x a d hsh_lt hfit_a).mono (by omega)
  | store a s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    obtain ⟨hsh_lt, hfit_a⟩ := reloc_shiftAddr_bounds (base := base) hL_le hL_fit (hx.1 a) hb
    exact (reloc_store_step E bank base len tabMem x a s hsh_lt hfit_a).mono (by omega)
  | alu f d args =>
    cases f with
    | inl g =>
      have ho' := lift_stdAlu_eval (B := .standard) (Fin.castAdd (4 * q + 3 + max 1 E.nScr))
        (relocEmb E bank base len tabMem) (relocEmb_set E bank base len tabMem x)
        (show (Op.alu g d args : Op .standard r).eval w x = some y from ho)
      exact (ExecBounded.op (Op.BoundedAccess.of_isRegOnly (by simp [IsRegOnlyOp])) ho').mono
        (Nat.le_trans (by decide) (le_max_left 5 _))
    | inr i =>
      exact reloc_aluInr_execBounded E bank hops hcaps hok tabMem hrep htab_bd hle hreg hfb hfl
        hx ho

private theorem reloc_cost_cast {S : StorageBackend} (E : LookupEmitter S) :
    ((max 5 (E.cost + max 1 E.nScr) : ℕ) : ℝ≥0∞) =
      max (5 : ℝ≥0∞) ((E.cost : ℝ≥0∞) + ((max 1 E.nScr : ℕ) : ℝ≥0∞)) := by
  rcases le_total 5 (E.cost + max 1 E.nScr) with h | h
  · have h' : (5 : ℝ≥0∞) ≤ (E.cost : ℝ≥0∞) + ((max 1 E.nScr : ℕ) : ℝ≥0∞) := by
      exact_mod_cast h
    simp [h, h']
  · have h' : (E.cost : ℝ≥0∞) + ((max 1 E.nScr : ℕ) : ℝ≥0∞) ≤ 5 := by exact_mod_cast h
    simp [h, h']

theorem compileCodeReloc_execBounded {S : StorageBackend} (E : LookupEmitter S) {q r w L L' : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    (hle : bank.tableEnd ≤ L') (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (hfb : Fits w base) (hL_le : L + len ≤ L') (hL_fit : Fits w (L + len))
    {c : Code (extendBitOps .standard ops caps?) r} {x y : Data r} {T : ℕ}
    (hx : x.Bounded w) (h : ExecBounded w L c x y T) :
    ExecBounded w L' (compileCodeReloc E q c) (relocEmb E bank base len tabMem x)
      (relocEmb E bank base len tabMem y) (max 5 (E.cost + max 1 E.nScr) * T) := by
  have hfl : Fits w len := (Nat.le_add_left len L).trans_lt hL_fit
  exact (expandCode_execBounded_inv (relocEmb E bank base len tabMem)
    (fun z => z.Bounded w) (fun _ => True) (Nat.le_trans (by decide) (le_max_left 5 _))
    (fun t z => relocEmb_holds E bank base len tabMem t z)
    (fun o z u _ hb hz ho =>
      let ⟨hu, hstep⟩ := reloc_op_execBounded E bank hops hcaps hok tabMem hrep htab_bd hle hreg
        hfb hfl hL_le hL_fit hz hb ho
      ⟨hstep, hu⟩)
    (Code.allOps_true c) hx h).1

theorem compileCodeReloc_execRandBounded {S : StorageBackend} (E : LookupEmitter S) {q r w L L' : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    (hle : bank.tableEnd ≤ L') (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (hfb : Fits w base) (hL_le : L + len ≤ L') (hL_fit : Fits w (L + len))
    {c : Code (extendBitOps .standard ops caps?) r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (hx : x.Bounded w) (h : ExecRandBounded w L c x m) :
    ∃ m', ExecRandBounded w L' (compileCodeReloc E q c) (relocEmb E bank base len tabMem x) m' ∧
      (Prod.fst <$> m').eval = (Prod.fst <$> m).eval.map (relocEmb E bank base len tabMem) ∧
      (ProbComp.expect m' fun z => (z.2 : ℝ≥0∞)) ≤
        (max 5 (E.cost + max 1 E.nScr) : ℝ≥0∞) *
          (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) := by
  have hfl : Fits w len := (Nat.le_add_left len L).trans_lt hL_fit
  obtain ⟨m', hm', hev, hexp, _⟩ := expandCode_execRandBounded_inv (relocEmb E bank base len tabMem)
    (fun z => z.Bounded w) (fun _ => True)
    (Nat.le_trans (by decide) (le_max_left 5 _))
    (fun z i v => (relocEmb_set E bank base len tabMem z i v).symm)
    (fun z dst src v hz hv => hz.set (lt_of_le_of_lt hv (hz.1 src)))
    (fun o z u _ hb hz ho =>
      let ⟨hu, hstep⟩ := reloc_op_execBounded E bank hops hcaps hok tabMem hrep htab_bd hle hreg
        hfb hfl hL_le hL_fit hz hb ho
      ⟨hstep, hu⟩)
    (Code.allOps_true c) hx h
  exact ⟨m', hm', hev, (reloc_cost_cast E).symm ▸ hexp⟩

end Cslib.WordRAM.FourRussians
