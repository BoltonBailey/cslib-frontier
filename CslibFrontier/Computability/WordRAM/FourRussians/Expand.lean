/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.ExpandCode
public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.Computability.WordRAM.Trace
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.SuppCases

/-!
# Macro-Expansion, Embeddings, Memory Relocation, and Flat Program Dispatch

Provides computable register/memory embeddings (`embedData`, `shiftAddr`, `memInsert`),
trailing range and scratch register zeroing (`clearRangeCode`, `clearScratchCode`), generic
macro-expansion (`expandCode`) across deterministic, bounded, trace, and randomized Word-RAM
judgments, and flat-to-structured dispatch (`ofProgramCode`).

## Main definitions

* `Cslib.WordRAM.FourRussians.embedData`, `Cslib.WordRAM.FourRussians.shiftAddr`,
  `Cslib.WordRAM.FourRussians.memInsert`: register extension, address-gap relocation, and disjoint
  table insertion.
* `Cslib.WordRAM.FourRussians.clearRangeCode`, `Cslib.WordRAM.FourRussians.clearScratchCode`:
  zeroing consecutive registers or trailing scratch registers.
* `Cslib.WordRAM.expandCode`, `Cslib.WordRAM.FourRussians.Code.AllOps`:
  basis-polymorphic macro-expansion and static operation predicate.
* `Cslib.WordRAM.FourRussians.ofProgramCode`: fixed-`p` PC-dispatch interpreter for flat programs.

## Main results

* `Cslib.WordRAM.FourRussians.clearRangeCode_execBounded`,
  `Cslib.WordRAM.FourRussians.clearScratchCode_execWithin`: scratch-clearing specifications.
* `Cslib.WordRAM.FourRussians.Code.allOps_true`,
  `Cslib.WordRAM.FourRussians.expandCode_not_readsWidth`: universal `AllOps` witness and
  width-blindness preservation under macro expansion.
* `Cslib.WordRAM.FourRussians.expandCode_traceExec`,
  `Cslib.WordRAM.FourRussians.expandCode_execBounded`,
  `Cslib.WordRAM.FourRussians.expandCode_execRandBounded_inv`,
  `Cslib.WordRAM.FourRussians.expandCode_execCodeDist_inv`: dilated semantic lifting across trace,
  bounded, and randomized Word-RAM executions.
* `Cslib.WordRAM.FourRussians.ofProgramCode_execBounded`,
  `Cslib.WordRAM.FourRussians.pc_lt_of_exec`: flat-to-structured dispatch correctness and PC
  bounds.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.Probability
open scoped ENNReal

/-! ## §1. Embeddings, `shiftAddr` / `memInsert`, and Scratch Clear -/

attribute [scoped grind =] Fin.val_castAdd Fin.val_natAdd
attribute [local grind =] Data.set_regs_self Data.set_regs_of_ne

/-- Embed `Data r` into `Data (r + s)` with appended `extra` registers and identical memory. -/
@[expose] def embedData {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) : Data (r + s) :=
  ⟨Fin.append x.regs extra, x.mem⟩

/-- `embedData` leaves memory unchanged. -/
@[simp, scoped grind =]
theorem embedData_mem {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) :
    (embedData extra x).mem = x.mem := rfl

@[simp, scoped grind =]
theorem embedData_regs_castAdd {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) (i : Fin r) :
    (embedData extra x).regs (Fin.castAdd s i) = x.regs i := by simp [embedData]

@[simp] theorem embedData_regs_natAdd {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) (j : Fin s) :
    (embedData extra x).regs (Fin.natAdd r j) = extra j := by simp [embedData]

@[simp] theorem comap_embedData {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) :
    (embedData extra x).comap (Fin.castAdd s) = x := by ext i <;> simp [Data.comap, embedData]

theorem embedData_injective {r s : ℕ} (extra : Fin s → ℕ) :
    Function.Injective (embedData (r := r) extra) := fun ⟨_, _⟩ ⟨_, _⟩ h =>
  Data.ext (funext fun i => by simpa using congrArg (fun d => d.regs (Fin.castAdd s i)) h)
    (by simpa [embedData] using congrArg Data.mem h)

private theorem embedRegs_update_left {r s : ℕ} (extra : Fin s → ℕ) (regs : Fin r → ℕ)
    (i : Fin r) (v : ℕ) : Function.update (Fin.append regs extra) (Fin.castAdd s i) v =
      Fin.append (Function.update regs i v) extra := by
  ext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;>
    simp only [Function.update_apply, Fin.append_left, Fin.append_right]
  · grind [Fin.castAdd_injective]
  · exact ite_eq_right_iff.mpr (by grind)

@[simp] theorem embedData_set {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) (i : Fin r) (v : ℕ) :
    embedData extra (x.set i v) = (embedData extra x).set (Fin.castAdd s i) v := by
  simp [embedData, Data.set, embedRegs_update_left]

theorem embedData_bounded {r s w : ℕ} {extra : Fin s → ℕ} {x : Data r}
    (he : ∀ j, Fits w (extra j)) (hx : x.Bounded w) : (embedData extra x).Bounded w :=
  ⟨Fin.addCases (fun i => by simpa [embedData] using hx.1 i)
    (fun j => by simpa [embedData] using he j), hx.2⟩

/-- Reconstruct `d` as `embedData aux (d.comap _)` when its auxiliary register tail equals
`aux`. -/
theorem embedData_eq_of {r nAux : ℕ} (aux : Fin nAux → ℕ) {d : Data (r + nAux)}
    (h : ∀ j, d.regs (Fin.natAdd r j) = aux j) :
    d = embedData aux (d.comap (Fin.castAdd nAux)) :=
  Data.ext (funext fun reg => Fin.addCases
    (fun _ => by simp only [embedData, Fin.append_left, Data.comap, Function.comp_apply])
    (fun j => by simp only [embedData, Fin.append_right, h j]) reg) rfl

/-- Open a gap `[base, base + len)` in addresses while keeping `[0, base)` unchanged. -/
@[expose, scoped grind =] def shiftAddr (base len a : ℕ) : ℕ :=
  if a < base then a else a + len

/-- `shiftAddr` leaves addresses below `base` unchanged. -/
@[scoped grind =]
theorem shiftAddr_lt {base len a : ℕ} (h : a < base) :
    shiftAddr base len a = a := by grind

/-- `shiftAddr` shifts addresses at or above `base` up by `len`. -/
@[scoped grind =]
theorem shiftAddr_ge {base len a : ℕ} (h : base ≤ a) :
    shiftAddr base len a = a + len := by grind

theorem shiftAddr_injective (base len : ℕ) : Function.Injective (shiftAddr base len) := by
  intro a b h
  grind

/-- Insert read-only `tabMem` into `[base, base + len)`, shifting virtual addresses `a ≥ base`. -/
@[expose, scoped grind =] def memInsert (base len : ℕ) (tabMem mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a < base then mem a else if a < base + len then tabMem a else mem (a - len)

/-- Reading `memInsert` at a shifted virtual address `shiftAddr base len a` recovers `mem a`. -/
@[scoped grind =]
theorem memInsert_shiftAddr (base len : ℕ) (tabMem mem : ℕ → ℕ) (a : ℕ) :
    memInsert base len tabMem mem (shiftAddr base len a) = mem a := by grind

/-- Reading `memInsert` inside `[base, base + len)` returns `tabMem a`. -/
@[scoped grind =]
theorem memInsert_tab {base len a : ℕ} (tabMem mem : ℕ → ℕ) (hlo : base ≤ a)
    (hhi : a < base + len) : memInsert base len tabMem mem a = tabMem a := by grind

theorem memInsert_injective (base len : ℕ) (tabMem : ℕ → ℕ) :
    Function.Injective (memInsert base len tabMem) := fun _ _ h =>
  funext fun a => by simpa only [memInsert_shiftAddr] using congrFun h (shiftAddr base len a)

theorem memInsert_update_shiftAddr (base len : ℕ) (tabMem mem : ℕ → ℕ) (a v : ℕ) :
    Function.update (memInsert base len tabMem mem) (shiftAddr base len a) v =
      memInsert base len tabMem (Function.update mem a v) := by
  ext b
  simp only [Function.update_apply]
  grind

/-- Zero `k` consecutive registers starting at `base`. -/
def clearRangeCode {B : Basis} {N : ℕ} (base : ℕ) : (k : ℕ) → base + k ≤ N → Code B N
  | 0, _ => .skip
  | k + 1, hk => .seq (clearRangeCode base k (by omega)) (.op (.const ⟨base + k, hk⟩ 0))

/-- Zero `nScr` trailing scratch registers `r + nEnv .. r + nEnv + nScr - 1` in `nScr` steps. -/
def clearScratchCode {B : Basis} (r nEnv : ℕ) (nScr : ℕ) : Code B (r + (nEnv + nScr)) :=
  clearRangeCode (r + nEnv) nScr (by omega)

theorem clearRangeCode_not_readsWidth {B : Basis} {N : ℕ} (base k : ℕ) (hk : base + k ≤ N) :
    ¬(clearRangeCode (B := B) base k hk).ReadsWidth := by
  induction k with
  | zero => exact id
  | succ _ ih => exact fun h => h.elim (ih _) id

theorem clearScratchCode_not_readsWidth {B : Basis} (r nEnv nScr : ℕ) :
    ¬(clearScratchCode (B := B) r nEnv nScr).ReadsWidth :=
  clearRangeCode_not_readsWidth (r + nEnv) nScr (by omega)

theorem clearRangeCode_isRegOnly {B : Basis} {N : ℕ} (base k : ℕ) (hk : base + k ≤ N) :
    IsRegOnlyCode (clearRangeCode (B := B) base k hk) := by
  induction k with
  | zero => exact trivial
  | succ _ ih => exact ⟨ih _, trivial⟩

theorem clearScratchCode_isRegOnly {B : Basis} (r nEnv nScr : ℕ) :
    IsRegOnlyCode (clearScratchCode (B := B) r nEnv nScr) :=
  clearRangeCode_isRegOnly (r + nEnv) nScr (by omega)

theorem clearRangeCode_execBounded {B : Basis} {N w L : ℕ} (base k : ℕ) (hk : base + k ≤ N)
    (d : Data N) : ∃ y, ExecBounded w L (clearRangeCode (B := B) base k hk) d y k ∧ y.mem = d.mem ∧
      (∀ i : Fin N, i.val < base ∨ base + k ≤ i.val → y.regs i = d.regs i) ∧
      (∀ j : Fin N, base ≤ j.val → j.val < base + k → y.regs j = 0) := by
  induction k with
  | zero => exact ⟨d, ExecBoundedExact.skip.within, rfl, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ k ih =>
    obtain ⟨y₁, hy₁, hm₁, hpres, hzero⟩ := ih (by omega)
    refine ⟨y₁.set ⟨base + k, hk⟩ 0, hy₁.seq (.const (fits_zero w)), hm₁,
      fun i hi => by grind, fun j hlo hhi => by grind⟩

theorem clearScratchCode_execWithin {B : Basis} {r nEnv nScr w : ℕ}
    (x : Data r) (env : Fin nEnv → ℕ) (scr : Fin nScr → ℕ) :
    ExecWithin w (clearScratchCode (B := B) r nEnv nScr)
      (embedData (Fin.append env scr) x)
      (embedData (Fin.append env (fun _ => 0)) x) nScr := by
  obtain ⟨y, hy, hm, hpres, hzero⟩ :=
    clearRangeCode_execBounded (B := B) (w := w) (L := 0) (r + nEnv) nScr (by omega)
      (embedData (Fin.append env scr) x)
  have heq : y = embedData (Fin.append env (fun _ => 0)) x := by
    refine Data.ext (funext fun i => ?_) hm
    refine Fin.addCases (fun a => ?_) (Fin.addCases (fun u => ?_) (fun v => ?_)) i
    · have := hpres (Fin.castAdd (nEnv + nScr) a) (Or.inl (by grind))
      simp_all
    · have := hpres (Fin.natAdd r (Fin.castAdd nScr u)) (Or.inl (by grind))
      simp_all
    · have := hzero (Fin.natAdd r (Fin.natAdd nEnv v)) (by grind) (by grind)
      simp_all
  exact heq ▸ hy.toExecWithin

/-! ## §2. Generic Macro-Expansion (`expandCode`) -/

/-- Predicate requiring every operation node inside `c` to satisfy `P`. -/
@[expose] def Code.AllOps {B : Basis} {r : ℕ} (P : Op B r → Prop) : Code B r → Prop
  | .skip | .rand _ _ => True
  | .op o => P o
  | .seq c₁ c₂ | .branch _ c₁ c₂ => Code.AllOps P c₁ ∧ Code.AllOps P c₂
  | .loop _ body | .loopUntil _ body => Code.AllOps P body

/-- Every `Code` satisfies the trivial all-true `Code.AllOps` predicate. -/
theorem Code.allOps_true {B : Basis} {r : ℕ} (c : Code B r) :
    Code.AllOps (fun _ => True) c := by induction c <;> simp_all [Code.AllOps]

/-- `expandCode` preserves width-blindness (`¬ReadsWidth`) when `compileOp` does on every op. -/
theorem expandCode_not_readsWidth {B B' : Basis} {r r' : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} {c : Code B r}
    (hOp : ∀ o, ¬o.ReadsWidth → ¬(compileOp o).ReadsWidth) (hc : ¬c.ReadsWidth) :
    ¬(expandCode compileOp liftReg c).ReadsWidth := by
  induction c <;> simp_all [expandCode, Code.ReadsWidth]

private theorem expandCode_traceExec_aux {B B' : Basis} {r r' w K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (Inv : List Probe → Data r → Prop) (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hOp : ∀ o x y ts, o.eval w x = some y → Inv (o.probes x ++ ts) x → ExecWithin w
      (compileOp o) (emb x) (emb y) K ∧ Inv ts y)
    {c : Code B r} {x y : Data r} {n : ℕ} {ts : List Probe} (suf : List Probe)
    (h : TraceExec w c x y n ts) (hinv : Inv (ts ++ suf) x) :
    ExecWithin w (expandCode compileOp liftReg c) (emb x) (emb y) (K * n) ∧ Inv suf y := by
  induction h generalizing suf with
  | skip => exact ⟨Cslib.Program.ExecWithin.skip, hinv⟩
  | op ho => simpa only [expandCode, Nat.mul_one] using hOp _ _ _ suf ho hinv
  | @seq _ _ _ _ _ _ _ ts₁ us₁ _ _ ih₁ ih₂ =>
    obtain ⟨he₁, hy⟩ := ih₁ (us₁ ++ suf) (List.append_assoc ts₁ us₁ suf ▸ hinv)
    obtain ⟨he₂, hz⟩ := ih₂ suf hy
    exact ⟨by simpa only [expandCode, Nat.mul_add] using he₁.seq he₂, hz⟩
  | branch_pos hc _ ih =>
    obtain ⟨he, hy⟩ := ih suf hinv
    exact ⟨.mono (.branch_pos ((hcond _ _).mpr hc) he) (by nlinarith), hy⟩
  | branch_neg hc _ ih =>
    obtain ⟨he, hy⟩ := ih suf hinv
    exact ⟨.mono (.branch_neg (mt (hcond _ _).mp hc) he) (by nlinarith), hy⟩
  | loop_exit hc => exact ⟨.mono (.loop_exit (mt (hcond _ _).mp hc)) (by nlinarith), hinv⟩
  | @loop_iter _ _ _ _ _ _ _ ts₁ us₁ hc _ _ ihb ihl =>
    obtain ⟨heb, hy⟩ := ihb (us₁ ++ suf) (List.append_assoc ts₁ us₁ suf ▸ hinv)
    obtain ⟨hel, hz⟩ := ihl suf hy
    exact ⟨.mono (.loop_iter ((hcond _ _).mpr hc) heb hel) (by nlinarith), hz⟩
  | loopUntil_exit hc =>
    exact ⟨.mono (Cslib.Program.ExecWithin.loopUntil_exit ((hcond _ _).mpr hc)) (by nlinarith),
      hinv⟩
  | @loopUntil_iter _ _ _ _ _ _ _ ts₁ us₁ hc _ _ ihb ihl =>
    obtain ⟨heb, hy⟩ := ihb (us₁ ++ suf) (List.append_assoc ts₁ us₁ suf ▸ hinv)
    obtain ⟨hel, hz⟩ := ihl suf hy
    exact ⟨.mono (Cslib.Program.ExecWithin.loopUntil_iter (mt (hcond _ _).mp hc) heb hel)
      (by nlinarith), hz⟩

theorem expandCode_traceExec {B B' : Basis} {r r' w K : ℕ} {compileOp : Op B r → Code B' r'}
    {liftReg : Fin r → Fin r'} (emb : Data r → Data r') (Inv : List Probe → Data r → Prop)
    (hK : 1 ≤ K) (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hOp : ∀ o x y ts, o.eval w x = some y → Inv (o.probes x ++ ts) x →
      ExecWithin w (compileOp o) (emb x) (emb y) K ∧ Inv ts y)
    {c : Code B r} {x y : Data r} {n : ℕ} {ts : List Probe} (h : TraceExec w c x y n ts)
    (hinv : Inv ts x) : ExecWithin w (expandCode compileOp liftReg c) (emb x) (emb y) (K * n) :=
  (expandCode_traceExec_aux emb Inv hK hcond hOp [] h (by simpa using hinv)).1

theorem expandCode_execBounded_inv {B B' : Basis} {r r' w L L' K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (Inv : Data r → Prop) (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hOp : ∀ o x y, OpOk o → o.BoundedAccess L x → Inv x → o.eval w x = some y →
      ExecBounded w L' (compileOp o) (emb x) (emb y) K ∧ Inv y)
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x y : Data r} {T : ℕ} (hinv : Inv x)
    (h : ExecBounded w L c x y T) :
    ExecBounded w L' (expandCode compileOp liftReg c) (emb x) (emb y) (K * T) ∧ Inv y := by
  rcases h with ⟨n, hn, hex⟩
  suffices hmain :
      ExecBounded w L' (expandCode compileOp liftReg c) (emb x) (emb y) (K * n) ∧ Inv y from
    ⟨ExecBounded.mono hmain.1 (Nat.mul_le_mul_left K hn), hmain.2⟩
  induction hex with
  | skip => exact ⟨ExecBoundedExact.skip.within, hinv⟩
  | op hb ho =>
    obtain ⟨hy', hy⟩ := hOp _ _ _ hCode hb hinv ho
    exact ⟨by simpa only [expandCode, Nat.mul_one] using hy', hy⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, hy⟩ := ih₁ hCode.1 hinv (by omega)
    obtain ⟨h2, hz⟩ := ih₂ hCode.2 hy (by omega)
    exact ⟨by simpa only [expandCode, Nat.mul_add] using h1.seq h2, hz⟩
  | branch_pos hc _ ih =>
    obtain ⟨hb, hy⟩ := ih hCode.1 hinv (by omega)
    exact ⟨.mono (.branch_pos ((hcond _ _).mpr hc) hb) (by nlinarith), hy⟩
  | branch_neg hc _ ih =>
    obtain ⟨hb, hy⟩ := ih hCode.2 hinv (by omega)
    exact ⟨.mono (.branch_neg (mt (hcond _ _).mp hc) hb) (by nlinarith), hy⟩
  | loop_exit hc => exact ⟨.mono (.loop_exit (mt (hcond _ _).mp hc)) (by nlinarith), hinv⟩
  | loop_iter hc _ _ ihb ihl =>
    obtain ⟨hb, hy⟩ := ihb hCode hinv (by omega)
    obtain ⟨hl, hz⟩ := ihl hCode hy (by omega)
    exact ⟨.mono (.loop_iter ((hcond _ _).mpr hc) hb hl) (by nlinarith), hz⟩
  | loopUntil_exit hc =>
    exact ⟨.mono (Cslib.Program.ExecWithin.loopUntil_exit ((hcond _ _).mpr hc)) (by nlinarith),
      hinv⟩
  | loopUntil_iter hc _ _ ihb ihl =>
    obtain ⟨hb, hy⟩ := ihb hCode hinv (by omega)
    obtain ⟨hl, hz⟩ := ihl hCode hy (by omega)
    exact ⟨.mono (Cslib.Program.ExecWithin.loopUntil_iter (mt (hcond _ _).mp hc) hb hl)
      (by nlinarith), hz⟩

theorem expandCode_execBounded {B B' : Basis} {r r' w L L' K : ℕ} {compileOp : Op B r → Code B' r'}
    {liftReg : Fin r → Fin r'} (emb : Data r → Data r') (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hOp : ∀ o x y, o.BoundedAccess L x → o.eval w x = some y →
      ExecBounded w L' (compileOp o) (emb x) (emb y) K)
    {c : Code B r} {x y : Data r} {T : ℕ} (h : ExecBounded w L c x y T) :
    ExecBounded w L' (expandCode compileOp liftReg c) (emb x) (emb y) (K * T) :=
  (expandCode_execBounded_inv emb (fun _ => True) (fun _ => True) hK hcond
    (fun o x y _ hb _ ho => ⟨hOp o x y hb ho, trivial⟩) (Code.allOps_true c) trivial h).1

private theorem nat_le_mul_of_one_le {c K : ℕ} (hK : 1 ≤ K) : (c : ℝ≥0∞) ≤ (K : ℝ≥0∞) * c := by
  simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hK : (1 : ℝ≥0∞) ≤ K) (by positivity)

private def RandMatch {α β : Type} (emb : α → β) (Q : α → Prop) (K : ℕ)
    (m : ProbComp (α × ℕ)) (m' : ProbComp (β × ℕ)) : Prop :=
  (Prod.fst <$> m').eval = (Prod.fst <$> m).eval.map emb ∧
  ProbComp.expect m' (fun z : β × ℕ => (z.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) *
    ProbComp.expect m (fun z : α × ℕ => (z.2 : ℝ≥0∞)) ∧
  (∀ z' ∈ m'.support, ∃ z ∈ m.support, z'.1 = emb z.1 ∧ z'.2 ≤ K * z.2 ∧ Q z.1) ∧
  ∀ z ∈ m.support, Q z.1

private theorem bind_step_expect_le {α β : Type} (emb : α → β) {K : ℕ} (hK : 1 ≤ K) (c : ℕ)
    (m₁ : ProbComp (α × ℕ)) (m₁' : ProbComp (β × ℕ)) (m₂ : α → ProbComp (α × ℕ))
    (m₂' : β → ProbComp (β × ℕ)) (heval : (Prod.fst <$> m₁').eval = (Prod.fst <$> m₁).eval.map emb)
    (hexp₁ : ProbComp.expect m₁' (fun z : β × ℕ => (z.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) *
      ProbComp.expect m₁ (fun z : α × ℕ => (z.2 : ℝ≥0∞)))
    (hexp₂ : ∀ a ∈ (Prod.fst <$> m₁).eval.support,
      ProbComp.expect (m₂' (emb a)) (fun u : β × ℕ => (u.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) *
        ProbComp.expect (m₂ a) (fun u : α × ℕ => (u.2 : ℝ≥0∞))) :
    ProbComp.expect (do let z ← m₁'; let u ← m₂' z.1; pure (u.1, z.2 + u.2 + c))
        (fun u : β × ℕ => (u.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) * ProbComp.expect (do
      let z ← m₁; let u ← m₂ z.1; pure (u.1, z.2 + u.2 + c)) (fun u : α × ℕ => (u.2 : ℝ≥0∞)) := by
  simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
    ProbComp.expect_const]
  have hExp {γ : Type} (m : ProbComp (γ × ℕ)) (f : γ → ℝ≥0∞) :
      ProbComp.expect m (fun z => f z.1) = ∑' x, (Prod.fst <$> m).eval x * f x :=
    (ProbComp.expect_map Prod.fst m f).symm
  have h2 : ProbComp.expect m₁' (fun z => ProbComp.expect (m₂' z.1) fun u => (u.2 : ℝ≥0∞)) ≤
      (K : ℝ≥0∞) *
        ProbComp.expect m₁ (fun z => ProbComp.expect (m₂ z.1) fun u => (u.2 : ℝ≥0∞)) := by
    rw [hExp m₁' (fun b => ProbComp.expect (m₂' b) fun u => (u.2 : ℝ≥0∞)),
      hExp m₁ (fun a => ProbComp.expect (m₂ a) fun u => (u.2 : ℝ≥0∞)),
      heval, Cslib.Probability.PMF.tsum_map_mul, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ (Prod.fst <$> m₁).eval.support
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hexp₂ a ha) (by positivity)
    · simp only [not_not.mp (mt (PMF.mem_support_iff _ _).mpr ha), zero_mul, mul_zero, le_refl]
  rw [add_right_comm, mul_add, mul_add, add_right_comm ((K : ℝ≥0∞) * _)]
  exact add_le_add (add_le_add hexp₁ (nat_le_mul_of_one_le (c := c) hK)) h2

private theorem bind_eval_fst_map {α β : Type} (emb : α → β) (c : ℕ) (m₁ : ProbComp (α × ℕ))
    (m₁' : ProbComp (β × ℕ)) (m₂ : α → ProbComp (α × ℕ)) (m₂' : β → ProbComp (β × ℕ))
    (hm₁' : (Prod.fst <$> m₁').eval = (Prod.fst <$> m₁).eval.map emb) (hm₂' : ∀ z ∈ m₁.support,
      (Prod.fst <$> m₂' (emb z.1)).eval = (Prod.fst <$> m₂ z.1).eval.map emb) :
    (Prod.fst <$> (do let z ← m₁'; let u ← m₂' z.1; pure (u.1, z.2 + u.2 + c))).eval = (Prod.fst <$>
      (do let z ← m₁; let u ← m₂ z.1; pure (u.1, z.2 + u.2 + c))).eval.map emb := by
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  have hl : (m₁'.eval.bind fun a => (m₂' a.1).eval.bind fun a => PMF.pure a.1) =
      (Prod.fst <$> m₁').eval.bind fun b => PMF.map Prod.fst (m₂' b).eval := by
    simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    rfl
  have hr : (m₁.eval.bind fun a => (m₂ a.1).eval.bind fun a => PMF.pure (emb a.1)) =
      (Prod.fst <$> m₁).eval.bind fun a => PMF.map emb (PMF.map Prod.fst (m₂ a).eval) := by
    simp only [ProbComp.eval_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  rw [hl, hr, hm₁', PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  simpa only [Function.comp_def, ProbComp.eval_map] using hm₂' z (ProbComp.support_eval m₁ ▸ hz)

private theorem bind_rand_witness {α β : Type} (emb : α → β) (Q : α → Prop)
    {P : β → ProbComp (β × ℕ) → Prop} {R : ProbComp (β × ℕ) → Prop} {K : ℕ} (c : ℕ)
    (hK : 1 ≤ K) {m₁ : ProbComp (α × ℕ)} {m₁' : ProbComp (β × ℕ)} {m₂ : α → ProbComp (α × ℕ)}
    (hm₁' : RandMatch emb Q K m₁ m₁')
    (hP_uniq : ∀ d' m₁ m₂, P d' m₁ → P d' m₂ → m₁ = m₂)
    (hmk : ∀ m₂' : β → ProbComp (β × ℕ), (∀ z' ∈ m₁'.support, P z'.1 (m₂' z'.1)) →
      R (do let z ← m₁'; let u ← m₂' z.1; pure (u.1, z.2 + u.2 + c)))
    (ih₂ : ∀ z ∈ m₁.support, Q z.1 → ∃ m₂', P (emb z.1) m₂' ∧ RandMatch emb Q K (m₂ z.1) m₂') :
    ∃ m'', R m'' ∧ RandMatch emb Q K
      (do let z ← m₁; let u ← m₂ z.1; pure (u.1, z.2 + u.2 + c)) m'' := by
  classical
  let m₂' : β → ProbComp (β × ℕ) := fun d' =>
    if hd : ∃ z ∈ m₁.support, Q z.1 ∧ emb z.1 = d' then
      Classical.choose (ih₂ hd.choose hd.choose_spec.1 hd.choose_spec.2.1)
    else pure (d', 0)
  have hm₂'_at : ∀ z ∈ m₁.support, Q z.1 → P (emb z.1) (m₂' (emb z.1)) ∧
      RandMatch emb Q K (m₂ z.1) (m₂' (emb z.1)) := fun z hz hq => by
    have hd : ∃ z₀ ∈ m₁.support, Q z₀.1 ∧ emb z₀.1 = emb z.1 := ⟨z, hz, hq, rfl⟩
    have hP_ch : P (emb z.1) (m₂' (emb z.1)) := by
      have hm_ch : m₂' (emb z.1) =
          Classical.choose (ih₂ hd.choose hd.choose_spec.1 hd.choose_spec.2.1) := by
        simp only [m₂', dite_eq_left_of_eq_true (eq_true hd)]
      have h1 : P (emb hd.choose.1) (m₂' (emb z.1)) := by
        rw [hm_ch]
        exact (Classical.choose_spec (ih₂ hd.choose hd.choose_spec.1 hd.choose_spec.2.1)).1
      exact Eq.subst (motive := fun d' => P d' (m₂' (emb z.1))) hd.choose_spec.2.2 h1
    obtain ⟨m_z, hm_z_P, hm_z_rm⟩ := ih₂ z hz hq
    have heq : m₂' (emb z.1) = m_z := hP_uniq (emb z.1) _ m_z hP_ch hm_z_P
    rw [heq]
    exact ⟨hm_z_P, hm_z_rm⟩
  refine ⟨_, hmk m₂' fun z' hz' => ?_,
    bind_eval_fst_map emb c m₁ m₁' m₂ m₂' hm₁'.1 fun z hz =>
      (hm₂'_at z hz (hm₁'.2.2.2 z hz)).2.1,
    bind_step_expect_le emb hK c m₁ m₁' m₂ m₂' hm₁'.1 hm₁'.2.1 fun a ha => ?_,
    fun u' hu' => ?_, fun u hu => ?_⟩
  · obtain ⟨z, hz, h1, _, hq⟩ := hm₁'.2.2.1 z' hz'
    exact h1 ▸ (hm₂'_at z hz hq).1
  · obtain ⟨z, hz, rfl⟩ := by simpa only [ProbComp.eval_map, PMF.mem_support_map_iff] using ha
    have hzs := ProbComp.support_eval m₁ ▸ hz
    exact (hm₂'_at z hzs (hm₁'.2.2.2 z hzs)).2.2.1
  · simp only [← ProbComp.support_eval, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hu' ⊢
    rcases hu' with ⟨z', hz', v', hv', rfl⟩
    rw [ProbComp.support_eval] at hz' hv'
    obtain ⟨z, hz, hfz, hle₁, hqz⟩ := hm₁'.2.2.1 z' hz'
    obtain ⟨v, hv, hfv, hle₂, hqv⟩ := (hm₂'_at z hz hqz).2.2.2.1 v' (hfz ▸ hv')
    exact ⟨(v.1, z.2 + v.2 + c), ⟨z, ProbComp.support_eval m₁ ▸ hz, v,
      ProbComp.support_eval (m₂ z.1) ▸ hv, rfl⟩, hfv, by nlinarith, hqv⟩
  · supp_cases hu with ⟨z, hz, v, hv, rfl⟩
    exact (hm₂'_at z hz (hm₁'.2.2.2 z hz)).2.2.2.2 v hv

private theorem map_rand_step_witness {α β : Type} (emb : α → β) (Q : α → Prop)
    {P : ProbComp (β × ℕ) → Prop} {K c : ℕ} (hK : 1 ≤ K) {m : ProbComp (α × ℕ)}
    {m' : ProbComp (β × ℕ)} (hm' : P ((fun z : β × ℕ => (z.1, z.2 + c)) <$> m'))
    (hrm : RandMatch emb Q K m m') :
    ∃ m'', P m'' ∧ RandMatch emb Q K ((fun z : α × ℕ => (z.1, z.2 + c)) <$> m) m'' := by
  refine ⟨_, hm', by simp [ProbComp.eval_map, hrm.1], ?_, fun z' hz' => ?_, fun z hz => ?_⟩
  · simp only [ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const,
      mul_add]
    exact add_le_add hrm.2.1 (nat_le_mul_of_one_le (c := c) hK)
  · rw [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff] at hz'
    rcases hz' with ⟨u, hu, rfl⟩
    obtain ⟨z, hz, hfst, hle, hqz⟩ := hrm.2.2.1 u (ProbComp.support_eval m' ▸ hu)
    refine ⟨(z.1, z.2 + c), ?_, hfst, by nlinarith, hqz⟩
    rw [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨z, ProbComp.support_eval m ▸ hz, rfl⟩
  · rw [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff] at hz
    rcases hz with ⟨u, hu, rfl⟩
    exact hrm.2.2.2 u (ProbComp.support_eval m ▸ hu)

private theorem pure_rand_witness {α β : Type} (emb : α → β) (Q : α → Prop)
    {P : ProbComp (β × ℕ) → Prop} {K n t : ℕ} (y : α) (hq : Q y) (hm' : P (pure (emb y, n)))
    (hn : n ≤ K * t) : ∃ m', P m' ∧ RandMatch emb Q K (pure (y, t) : ProbComp (α × ℕ)) m' := by
  refine ⟨pure (emb y, n), hm', by simp [ProbComp.eval_pure, PMF.pure_map], ?_,
    fun z' hz' => ?_, fun z hz => ?_⟩
  · simpa [ProbComp.expect_pure] using (Nat.cast_le (α := ℝ≥0∞).mpr hn)
  · rw [← ProbComp.support_eval, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz'
    refine ⟨(y, t), ?_, congrArg Prod.fst hz', by simp [hz', hn], hq⟩
    rw [← ProbComp.support_eval, ProbComp.eval_pure, PMF.mem_support_pure_iff]
  · rw [← ProbComp.support_eval, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    exact hz ▸ hq

private theorem unif_rand_witness {r r' K : ℕ} (emb : Data r → Data r') (liftReg : Fin r → Fin r')
    (Q : Data r → Prop) {P : ProbComp (Data r' × ℕ) → Prop} (hK : 1 ≤ K) (x : Data r)
    (dst src : Fin r) (hreg : (emb x).regs (liftReg src) = x.regs src)
    (hset : ∀ v : ℕ, emb (x.set dst v) = (emb x).set (liftReg dst) v)
    (hq : ∀ v ≤ x.regs src, Q (x.set dst v)) (hm' : P ((fun y => (y, 1)) <$>
      ((fun k : Fin ((emb x).regs (liftReg src) + 1) => (emb x).set (liftReg dst) k.val) <$>
        ProbComp.unifFin ((emb x).regs (liftReg src))))) : ∃ m', P m' ∧ RandMatch emb Q K
      ((fun y => (y, 1)) <$> ((fun k : Fin (x.regs src + 1) => x.set dst k.val) <$>
        ProbComp.unifFin (x.regs src))) m' := by
  refine ⟨_, hm', ?_, ?_, fun z' hz' => ?_, fun z hz => ?_⟩
  · simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, ← hset]
    exact congrArg (fun n => PMF.map (fun k : Fin (n + 1) => emb (x.set dst k.val))
      (ProbComp.unifFin n).eval) hreg
  · simp only [ProbComp.expect_map, Nat.cast_one, ProbComp.expect_const, mul_one]
    exact_mod_cast hK
  · simp only [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff] at hz' ⊢
    rcases hz' with ⟨y', ⟨v, _, rfl⟩, rfl⟩
    let v₀ : Fin (x.regs src + 1) := ⟨v.val, hreg ▸ v.isLt⟩
    exact ⟨(x.set dst v₀.val, 1), ⟨x.set dst v₀.val, ⟨v₀, by simp, rfl⟩, rfl⟩,
      (hset v₀.val).symm, by simpa using hK, hq v₀.val (Nat.lt_succ_iff.mp v₀.isLt)⟩
  · simp only [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff] at hz
    rcases hz with ⟨_, ⟨v, _, rfl⟩, rfl⟩
    exact hq v.val (Nat.lt_succ_iff.mp v.isLt)

private theorem expandCode_execRand_gen {B B' : Basis} {r r' w K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'}
    (evSrc : GenericOp B r → Data r → Option (Data r))
    (evDst : GenericOp B' r' → Data r' → Option (Data r'))
    (evRandSrc : GenericOp B r → Data r → Option (ProbComp (Data r)))
    (evRandDst : GenericOp B' r' → Data r' → Option (ProbComp (Data r')))
    (emb : Data r → Data r') (Inv : Data r → Prop) (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hreg : ∀ d (i : Fin r), (emb d).regs (liftReg i) = d.regs i)
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (hInv_set : ∀ d (dst src : Fin r) v, Inv d → v ≤ d.regs src → Inv (d.set dst v))
    (hOp : ∀ o x m₀, OpOk o → Inv x → evRandSrc (.inl o) x = some m₀ → ∃ y n, m₀ = pure y ∧
      n ≤ K ∧ Inv y ∧ Cslib.Program.ExecRand (I := { instructionSet w B' r' with eval := evDst })
        evRandDst (compileOp o) (emb x) (pure (emb y, n)))
    (hRand : ∀ (dst src : Fin r) x m₀, evRandSrc (.inr (dst, src)) x = some m₀ →
      Fits w (x.regs src) ∧ m₀ = ((fun k => x.set dst k.val) <$> ProbComp.unifFin (x.regs src)) ∧
      evRandDst (.inr (liftReg dst, liftReg src)) (emb x) = some ((fun k =>
        (emb x).set (liftReg dst) k.val) <$> ProbComp.unifFin ((emb x).regs (liftReg src))))
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x : Data r} (hinv : Inv x) {m}
    (h : Cslib.Program.ExecRand (I := { instructionSet w B r with eval := evSrc })
      evRandSrc c x m) :
    ∃ m', Cslib.Program.ExecRand (I := { instructionSet w B' r' with eval := evDst }) evRandDst
        (expandCode compileOp liftReg c) (emb x) m' ∧ RandMatch emb Inv K m m' := by
  refine Cslib.Program.ExecRand.rec (I := { instructionSet w B r with eval := evSrc })
    (evalRand := evRandSrc) (motive := fun c x m _ => Code.AllOps OpOk c → Inv x →
      ∃ m', Cslib.Program.ExecRand (I := { instructionSet w B' r' with eval := evDst }) evRandDst
        (expandCode compileOp liftReg c) (emb x) m' ∧ RandMatch emb Inv K m m')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hCode hinv
  · exact fun hCode hinv => pure_rand_witness emb Inv _ hinv .skip (by omega)
  · intro o x₀ m₀ hro hCode hinv
    cases o with
    | inl o =>
      obtain ⟨y, n, rfl, hn, hy, hrun⟩ := hOp o x₀ m₀ hCode hinv hro
      exact pure_rand_witness emb Inv y hy hrun (by simpa using hn)
    | inr draw =>
      rcases draw with ⟨dst, src⟩
      obtain ⟨_, rfl, hd⟩ := hRand dst src x₀ m₀ hro
      exact unif_rand_witness emb liftReg Inv hK x₀ dst src (hreg _ _) (hset _ _)
        (fun v hv => hInv_set _ _ _ v hinv hv) (.op hd)
  · intro _ _ _ _ _ _ _ ih₁ ih₂ hCode hinv
    obtain ⟨_, hm₁', hrm₁⟩ := ih₁ hCode.1 hinv
    exact bind_rand_witness emb Inv 0 hK hrm₁ (fun _ _ _ h₁ h₂ => h₁.unique h₂)
      (fun _ hm₂' => .seq hm₁' hm₂') fun z hz => ih₂ z hz hCode.2
  · intro _ _ _ _ _ hc _ ih hCode hinv
    obtain ⟨_, hm', hrm⟩ := ih hCode.1 hinv
    exact map_rand_step_witness emb Inv hK (.branch_pos ((hcond _ _).mpr hc) hm') hrm
  · intro _ _ _ _ _ hc _ ih hCode hinv
    obtain ⟨_, hm', hrm⟩ := ih hCode.2 hinv
    exact map_rand_step_witness emb Inv hK (.branch_neg (mt (hcond _ _).mp hc) hm') hrm
  · exact fun hc _ hinv => pure_rand_witness emb Inv _ hinv (.loop_exit (mt (hcond _ _).mp hc))
      (by nlinarith)
  · intro _ _ _ _ _ hc _ _ ih₁ ih₂ hCode hinv
    obtain ⟨_, hm₁', hrm₁⟩ := ih₁ hCode hinv
    exact bind_rand_witness emb Inv 2 hK hrm₁ (fun _ _ _ h₁ h₂ => h₁.unique h₂)
      (fun _ hm₂' => .loop_iter ((hcond _ _).mpr hc) hm₁' hm₂') fun z hz => ih₂ z hz hCode
  · exact fun hc _ hinv => pure_rand_witness emb Inv _ hinv (.loopUntil_exit ((hcond _ _).mpr hc))
      (by nlinarith)
  · intro _ _ _ _ _ hc _ _ ih₁ ih₂ hCode hinv
    obtain ⟨_, hm₁', hrm₁⟩ := ih₁ hCode hinv
    exact bind_rand_witness emb Inv 2 hK hrm₁ (fun _ _ _ h₁ h₂ => h₁.unique h₂)
      (fun _ hm₂' => .loopUntil_iter (mt (hcond _ _).mp hc) hm₁' hm₂') fun z hz =>
        ih₂ z hz hCode

private theorem evalGenericOp_rand {B : Basis} {r w : ℕ} {x : Data r} {dst src : Fin r}
    {m₀ : ProbComp (Data r)} (hro : evalGenericOp (B := B) w (.inr (dst, src)) x = some m₀) :
    Fits w (x.regs src) ∧ m₀ = ((fun k => x.set dst k.val) <$> ProbComp.unifFin (x.regs src)) := by
  simp only [evalGenericOp] at hro
  split_ifs at hro with hfit
  exact ⟨hfit, (Option.some.inj hro).symm⟩

private theorem reg_of_set_eq {r r' : ℕ} {liftReg : Fin r → Fin r'} {emb : Data r → Data r'}
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (d : Data r) (i : Fin r) : (emb d).regs (liftReg i) = d.regs i := by
  have h := congrArg (fun x => x.regs (liftReg i)) (hset d i (d.regs i))
  have hself : d.set i (d.regs i) = d := Data.ext (Function.update_eq_self i d.regs) rfl
  simpa [hself] using h

private theorem cond_of_reg_eq {r r' : ℕ} {liftReg : Fin r → Fin r'} {emb : Data r → Data r'}
    (hreg : ∀ d (i : Fin r), (emb d).regs (liftReg i) = d.regs i)
    (t : Cond r) (d : Data r) : (t.rename liftReg).Holds (emb d) ↔ t.Holds d := by
  cases t <;> simp [Cond.rename, Cond.Holds, hreg]

theorem expandCode_execRandBounded_inv {B B' : Basis} {r r' w L L' K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (Inv : Data r → Prop) (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (hInv_set : ∀ d (dst src : Fin r) v, Inv d → v ≤ d.regs src → Inv (d.set dst v))
    (hOp : ∀ o x y, OpOk o → o.BoundedAccess L x → Inv x → o.eval w x = some y →
      ExecBounded w L' (compileOp o) (emb x) (emb y) K ∧ Inv y)
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x : Data r} (hinv : Inv x)
    {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    ∃ m', ExecRandBounded w L' (expandCode compileOp liftReg c) (emb x) m' ∧
      (Prod.fst <$> m').eval = (Prod.fst <$> m).eval.map emb ∧
      (ProbComp.expect m' fun z => (z.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) *
        (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) ∧
      ∀ z' ∈ m'.support, ∃ z ∈ m.support, z'.1 = emb z.1 ∧ z'.2 ≤ K * z.2 ∧ Inv z.1 := by
  have hreg := reg_of_set_eq hset
  obtain ⟨m', hm', hrm⟩ := expandCode_execRand_gen (boundedInstructionSet w L B r).eval
    (boundedInstructionSet w L' B' r').eval (evalBoundedRandOp w L) (evalBoundedRandOp w L')
    emb Inv OpOk hK (cond_of_reg_eq hreg) hreg hset hInv_set
    (fun o x _ hok hinv hro => by
      simp only [evalBoundedRandOp, Option.map_eq_some_iff] at hro
      obtain ⟨y, hy, rfl⟩ := hro
      obtain ⟨hb, ho⟩ := boundedInstructionSet_eval_eq_some.mp hy
      obtain ⟨⟨n, hn, hex⟩, hy'⟩ := hOp o x y hok hb hinv ho
      exact ⟨y, n, rfl, hn, hy', ExecRandBounded.of_execBoundedExact hex⟩)
    (fun dst src x _ hro =>
      let ⟨hf, hm⟩ := evalGenericOp_rand (B := B) (by simpa [evalBoundedRandOp] using hro)
      ⟨hf, hm, by simp [evalBoundedRandOp, evalGenericOp, hreg, hf]⟩)
    hCode hinv h
  exact ⟨m', hm', hrm.1, hrm.2.1, hrm.2.2.1⟩

/-- Simple linear scaling inequality `K * a + 2 ≤ K * (a + 2)` in `ℝ≥0∞` for `1 ≤ K`. -/
private theorem mul_add_two_le {K : ℕ} (hK : 1 ≤ K) (a : ℝ≥0∞) :
    (K : ℝ≥0∞) * a + 2 ≤ K * (a + 2) := by
  rw [mul_add]
  exact add_le_add le_rfl (nat_le_mul_of_one_le (c := 2) hK)

/-- Linear scaling inequality for geometric-exit loop bounds in `ℝ≥0∞` for `1 ≤ K`. -/
private theorem mul_geom_bound_le {K : ℕ} (hK : 1 ≤ K) (B p : ℝ≥0∞) :
    ((K : ℝ≥0∞) * B + 2) / p + 2 ≤ (K : ℝ≥0∞) * ((B + 2) / p + 2) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_add, ← mul_assoc (K : ℝ≥0∞) (B + 2)]
  exact add_le_add (mul_le_mul_left (mul_add_two_le hK B) p⁻¹) (nat_le_mul_of_one_le (c := 2) hK)

private theorem loopExit_geom_lift {α β : Type} (hA : α → Prop) (hB' : β → Prop) (emb : α → β)
    (emb_inj : Function.Injective emb) (Inv : α → Prop) {I Q : α → Prop} {μ_body : α → PMF α}
    {T_body : α → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {K : ℕ} {x : α} {G_body : β → PMF β → ℝ≥0∞ → Prop}
    (hcond : ∀ z, hB' (emb z) ↔ hA z) (hp_pos : 0 < p_exit)
    (ih_body : ∀ z, I z → hA z → Inv z →
      G_body (emb z) ((μ_body z).map emb) ((K : ℝ≥0∞) * T_body z) ∧ ∀ y ∈ (μ_body z).support, Inv y)
    (hB : ∀ z, I z → hA z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → hA z → ∀ y ∈ (μ_body z).support, PMF.LoopStateInv hA I Q y)
    (hp_exit : ∀ z, I z → hA z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬hA y})
    (hx : PMF.LoopStateInv hA I Q x) (hinv_x : Inv x) :
    let I' : β → Prop := fun z' => ∃ z, z' = emb z ∧ I z ∧ Inv z
    let Q' : β → Prop := fun z' => ∃ z, z' = emb z ∧ Q z ∧ Inv z
    let μ' : β → PMF β := Function.extend emb (fun z => (μ_body z).map emb) PMF.pure
    let T' : β → ℝ≥0∞ := Function.extend emb (fun z => (K : ℝ≥0∞) * T_body z) (fun _ => 0)
    (∀ z', I' z' → hB' z' → G_body z' (μ' z') (T' z')) ∧
    (∀ z', I' z' → hB' z' → T' z' ≤ K * B_body) ∧
    (∀ z', I' z' → hB' z' → ∀ y' ∈ (μ' z').support, PMF.LoopStateInv hB' I' Q' y') ∧
    (∀ z', I' z' → hB' z' → p_exit ≤ (μ' z').toOuterMeasure {y' | ¬hB' y'}) ∧
    PMF.LoopStateInv hB' I' Q' (emb x) ∧
    PMF.loopExit hB' μ' (emb x) = (PMF.loopExit hA μ_body x).map emb ∧
    ∀ y ∈ (PMF.loopExit hA μ_body x).support, Inv y := by
  classical
  intro I' Q' μ' T'
  have hμ : ∀ z, μ' (emb z) = (μ_body z).map emb := fun z => emb_inj.extend_apply _ _ z
  have hinv_I : ∀ z, I z → hA z → Inv z → ∀ y ∈ (μ_body z).support, Inv y :=
    fun z hI hc hIz => (ih_body z hI hc hIz).2
  have hinv' : ∀ z', I' z' → hB' z' → ∀ y' ∈ (μ' z').support, PMF.LoopStateInv hB' I' Q' y' := by
    rintro z' ⟨z, rfl, hI, hIz⟩ hc y' hy'
    rw [hμ z, PMF.mem_support_map_iff] at hy'
    rcases hy' with ⟨y, hy, rfl⟩
    have hyI := hinv_I z hI ((hcond z).mp hc) hIz y hy
    rcases hinv z hI ((hcond z).mp hc) y hy with ⟨hyc, hyI'⟩ | ⟨hyc, hyQ⟩
    · exact Or.inl ⟨(hcond y).mpr hyc, y, rfl, hyI', hyI⟩
    · exact Or.inr ⟨mt (hcond y).mp hyc, y, rfl, hyQ, hyI⟩
  have hpx' : ∀ z', I' z' → hB' z' → p_exit ≤ (μ' z').toOuterMeasure {y' | ¬hB' y'} := by
    rintro z' ⟨z, rfl, hI, _⟩ hc
    rw [hμ z, PMF.toOuterMeasure_map_apply]
    simpa only [Set.preimage_ofPred_eq, hcond] using hp_exit z hI ((hcond z).mp hc)
  have hst' : PMF.LoopStateInv hB' I' Q' (emb x) :=
    hx.imp (fun ⟨hc, hI⟩ => ⟨(hcond x).mpr hc, x, rfl, hI, hinv_x⟩)
      (fun ⟨hc, hQ⟩ => ⟨mt (hcond x).mp hc, x, rfl, hQ, hinv_x⟩)
  refine ⟨fun z' ⟨z, hzeq, hI, hIz⟩ hc => ?_, fun z' ⟨z, hzeq, hI, _⟩ hc => ?_, hinv', hpx',
    hst', PMF.loopExit_map (cond := hA) (cond' := hB') hcond (fun z _ => hμ z) x, fun y hy => ?_⟩
  · subst hzeq
    dsimp only [T']
    rw [emb_inj.extend_apply _ _ z, hμ]
    exact (ih_body z hI ((hcond z).mp hc) hIz).1
  · subst hzeq
    dsimp only [T']
    rw [emb_inj.extend_apply _ _ z]
    exact mul_le_mul_of_nonneg_left (hB z hI ((hcond z).mp hc)) (by positivity)
  · obtain ⟨_, k, hk⟩ := PMF.mem_support_loopExit hp_pos hinv hp_exit hx hy
    exact PMF.loopIter_support_of_preserves hinv hinv_I k hx hinv_x y hk

private theorem expandCode_loop_geometric_inv {B' : Basis} {r r' w K : ℕ} {cond : Cond r}
    {body' : Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (emb_inj : Function.Injective emb) (Inv : Data r → Prop) (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    {I Q : Data r → Prop} {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
    {B_body p_exit : ℝ≥0∞} {x : Data r} (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (ih_body : ∀ z, I z → cond.Holds z → Inv z →
      ExecCodeDist w body' (emb z) ((μ_body z).map emb) ((K : ℝ≥0∞) * T_body z) ∧
        ∀ y ∈ (μ_body z).support, Inv y)
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx : PMF.LoopStateInv cond.Holds I Q x) (hinv_x : Inv x) :
    ExecCodeDist w (.loop (cond.rename liftReg) body') (emb x)
      ((PMF.loopExit cond.Holds μ_body x).map emb) ((K : ℝ≥0∞) * ((B_body + 2) / p_exit + 2)) ∧
      ∀ y ∈ (PMF.loopExit cond.Holds μ_body x).support, Inv y := by
  obtain ⟨hbody', hB', hinv', hpx', hx', heq, hsup⟩ := loopExit_geom_lift cond.Holds
    (cond.rename liftReg).Holds emb emb_inj Inv (G_body := ExecCodeDist w body')
    (hcond cond) hp_pos ih_body hB hinv hp_exit hx hinv_x
  exact ⟨(ExecCodeDist.loop_geometric _ _ hp_pos hp_top hbody' hB' hinv' hpx' hx').congr_dist
    heq (mul_geom_bound_le hK B_body p_exit), hsup⟩

/-- Lift sequential PMF composition through an injective state embedding `emb`. -/
private theorem bind_dist_step {α β : Type} {G : β → PMF β → ℝ≥0∞ → Prop}
    {R : PMF β → ℝ≥0∞ → Prop} (emb : α → β) (emb_inj : Function.Injective emb) (Inv : α → Prop)
    (K : ℕ) {μ₁ : PMF α} {μ₂ : α → PMF α} {T₂ : α → ℝ≥0∞} {T₀ T₀' : ℝ≥0∞}
    (hle : T₀ ≤ (K : ℝ≥0∞) * T₀') (hcongr : ∀ {μ₁' μ₂' T₁' T₂'}, μ₁' = μ₂' → T₁' ≤ T₂' →
      R μ₁' T₁' → R μ₂' T₂')
    (hmk : ∀ (μ₂' : β → PMF β) (T₂' : β → ℝ≥0∞),
      (∀ y' ∈ (μ₁.map emb).support, G y' (μ₂' y') (T₂' y')) →
      R ((μ₁.map emb).bind μ₂') (T₀ + ∑' y', (μ₁.map emb) y' * T₂' y'))
    (hInv₁ : ∀ y ∈ μ₁.support, Inv y)
    (ih₂ : ∀ y ∈ μ₁.support, Inv y →
      G (emb y) ((μ₂ y).map emb) ((K : ℝ≥0∞) * T₂ y) ∧ ∀ z ∈ (μ₂ y).support, Inv z) :
    R ((μ₁.bind μ₂).map emb) ((K : ℝ≥0∞) * (T₀' + ∑' y, μ₁ y * T₂ y)) ∧
      ∀ z ∈ (μ₁.bind μ₂).support, Inv z := by
  classical
  let μ₂' : β → PMF β := Function.extend emb (fun y => (μ₂ y).map emb) PMF.pure
  let T₂' : β → ℝ≥0∞ := Function.extend emb (fun y => (K : ℝ≥0∞) * T₂ y) (fun _ => 0)
  have hc_eq : (μ₁.map emb).bind μ₂' = (μ₁.bind μ₂).map emb := by
    rw [PMF.map_bind, PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun y _ =>
      emb_inj.extend_apply (fun y => (μ₂ y).map emb) PMF.pure y
  have hsum : ∑' y', (μ₁.map emb) y' * T₂' y' ≤ (K : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
    rw [← ENNReal.tsum_mul_left, Cslib.Probability.PMF.tsum_map_mul]
    refine tsum_le_tsum fun y => ?_
    dsimp only [T₂']
    rw [emb_inj.extend_apply _ _ y, mul_left_comm]
  have hbind : ∀ y' ∈ (μ₁.map emb).support, G y' (μ₂' y') (T₂' y') := fun y' hy' => by
    rw [PMF.mem_support_map_iff] at hy'
    rcases hy' with ⟨y, hy, rfl⟩
    dsimp only [μ₂', T₂']
    rw [emb_inj.extend_apply _ _ y, emb_inj.extend_apply _ _ y]
    exact (ih₂ y hy (hInv₁ y hy)).1
  refine ⟨hcongr hc_eq ?_ (hmk μ₂' T₂' hbind), fun z hz => ?_⟩
  · rw [mul_add]
    exact add_le_add hle hsum
  · rw [PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨y, hy, hzy⟩
    exact (ih₂ y hy (hInv₁ y hy)).2 z hzy

/-- Parametric distributional macro-expansion simulation lowering `ExecCodeDistBy` over a custom
source evaluator (`evSrc`/`evRandSrc`, matching `evalGenericOp` on `.inr`) into `ExecCodeDist w`
on `expandCode compileOp liftReg c`. -/
theorem expandCode_execCodeDistBy_inv {B B' : Basis} {r r' w K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'}
    (evSrc : GenericOp B r → Data r → Option (Data r))
    (evRandSrc : GenericOp B r → Data r → Option (ProbComp (Data r)))
    (emb : Data r → Data r') (emb_inj : Function.Injective emb) (Inv : Data r → Prop)
    (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (hInv_set : ∀ d (dst src : Fin r) v, Inv d → v ≤ d.regs src → Inv (d.set dst v))
    (hOp : ∀ o x m₀, OpOk o → Inv x → evRandSrc (.inl o) x = some m₀ →
      ∃ y, m₀ = pure y ∧ ExecWithin w (compileOp o) (emb x) (emb y) K ∧ Inv y)
    (hRand : ∀ (dst src : Fin r) x m₀, evRandSrc (.inr (dst, src)) x = some m₀ →
      evalGenericOp (B := B) w (.inr (dst, src)) x = some m₀)
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x : Data r} (hinv : Inv x) {μ : PMF (Data r)}
    {T : ℝ≥0∞}
    (h : ExecCodeDistBy (Cslib.Program.ExecRand
      (I := { instructionSet w B r with eval := evSrc }) evRandSrc) c x μ T) :
    ExecCodeDist w (expandCode compileOp liftReg c) (emb x) (μ.map emb) ((K : ℝ≥0∞) * T) ∧
      ∀ y ∈ μ.support, Inv y := by
  have hreg := reg_of_set_eq hset
  have hcond := cond_of_reg_eq hreg
  induction h with
  | @of_execRand _ _ m hm =>
    obtain ⟨m', hm', heval, hexp, _, hsup⟩ := expandCode_execRand_gen evSrc
      (instructionSet w B' r').eval evRandSrc (evalGenericOp w) emb Inv OpOk hK hcond hreg hset
      hInv_set
      (fun o x₁ m₁ hok hx₁ hro => by
        obtain ⟨y, rfl, ⟨n, hn, hex⟩, hy'⟩ := hOp o x₁ m₁ hok hx₁ hro
        exact ⟨y, n, rfl, hn, hy', hex.execRand⟩)
      (fun dst src x₁ m₁ hro =>
        let ⟨hf, hr⟩ := evalGenericOp_rand (B := B) (hRand dst src x₁ m₁ hro)
        ⟨hf, hr, by simp only [evalGenericOp, hreg, hf, ↓reduceIte]⟩) hCode hinv hm
    refine ⟨(ExecCodeDist.of_execRand hm').congr_dist heval hexp, fun y hy => ?_⟩
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hsup z (ProbComp.support_eval m ▸ hz)
  | mono _ hT ih =>
    exact (ih hCode hinv).imp (·.mono (mul_le_mul_of_nonneg_left hT (by positivity))) id
  | @seq _ _ _ μ₁ μ₂ _ T₂ _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hCode.1 hinv
    exact bind_dist_step emb emb_inj Inv K le_rfl (fun h1 h2 hc => hc.congr_dist h1 h2)
      (fun _ _ hb => .seq hc₁ hb) hInv₁ fun y hy => ih₂ y hy hCode.2
  | branch_pos hc _ ih =>
    obtain ⟨hb, hi⟩ := ih hCode.1 hinv
    exact ⟨(ExecCodeDist.branch_pos ((hcond _ _).mpr hc) hb).mono
      (by simpa only [mul_add, Nat.cast_one] using
        add_le_add le_rfl (nat_le_mul_of_one_le (c := 1) hK)), hi⟩
  | branch_neg hc _ ih =>
    obtain ⟨hb, hi⟩ := ih hCode.2 hinv
    exact ⟨(ExecCodeDist.branch_neg (mt (hcond _ _).mp hc) hb).mono (mul_add_two_le hK _), hi⟩
  | @loop_iter _ _ _ μ₁ μ₂ _ T₂ hc _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hCode hinv
    exact bind_dist_step emb emb_inj Inv K (mul_add_two_le hK _) (fun h1 h2 hc' =>
      hc'.congr_dist h1 h2) (fun _ _ hb => .loop_iter ((hcond _ _).mpr hc) hc₁ hb) hInv₁
      fun y hy => ih₂ y hy hCode
  | @loopUntil_iter _ _ _ μ₁ μ₂ _ T₂ hc _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hCode hinv
    exact bind_dist_step emb emb_inj Inv K (mul_add_two_le hK _) (fun h1 h2 hc' =>
      hc'.congr_dist h1 h2) (fun _ _ hb => .loopUntil_iter (mt (hcond _ _).mp hc) hc₁ hb) hInv₁
      fun y hy => ih₂ y hy hCode
  | loop_geometric I Q hp_pos hp_top _ hB hinv_l hp_exit hx ih_body =>
    exact expandCode_loop_geometric_inv emb emb_inj Inv hK hcond hp_pos hp_top
      (fun z hz hc hiz => ih_body z hz hc hCode hiz) hB hinv_l hp_exit hx hinv

theorem expandCode_execCodeDist_inv {B B' : Basis} {r r' w K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (emb_inj : Function.Injective emb) (Inv : Data r → Prop) (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (hInv_set : ∀ d (dst src : Fin r) v, Inv d → v ≤ d.regs src → Inv (d.set dst v))
    (hOp : ∀ o x y, OpOk o → Inv x → o.eval w x = some y →
      ExecWithin w (compileOp o) (emb x) (emb y) K ∧ Inv y)
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x : Data r} (hinv : Inv x) {μ : PMF (Data r)}
    {T : ℝ≥0∞} (h : ExecCodeDist w c x μ T) : ExecCodeDist w (expandCode compileOp liftReg c)
      (emb x) (μ.map emb) ((K : ℝ≥0∞) * T) ∧ ∀ y ∈ μ.support, Inv y :=
  expandCode_execCodeDistBy_inv (instructionSet w B r).eval (evalGenericOp w) emb emb_inj Inv OpOk
    hK hset hInv_set
    (fun o x₀ _ hok hx₀ hro => by
      simp only [evalGenericOp, Option.map_eq_some_iff] at hro
      obtain ⟨y, ho, rfl⟩ := hro
      exact ⟨y, rfl, hOp o x₀ y hok hx₀ ho⟩)
    (fun _ _ _ _ hro => hro) hCode hinv h

/-! ## §3. Fixed-`p` PC-Dispatch Interpreter (`ofProgramCode`) -/

/-- Compile one flat `Instr .standard r_p` into a structured `Code .standard (r_p + 3)`
step on `(r_p + 0 = pc, r_p + 1 = haltedFlag, r_p + 2 = outVal)`, advancing `pc` by `1` for
`.op`, `.rand`, and fallthrough `.branch` steps. -/
private def dispatchInstr {r_p : ℕ} (i : Instr .standard r_p) : Code .standard (r_p + 3) :=
  let rPc : Fin (r_p + 3) := Fin.natAdd r_p 0
  let rHalt : Fin (r_p + 3) := Fin.natAdd r_p 1
  let rOut : Fin (r_p + 3) := Fin.natAdd r_p 2
  match i with
  | .op o => .seq (.op (o.rename (Fin.castAdd 3)))
      (.seq (.op (.const rOut 1)) (.op (Op.bin .add rPc rPc rOut)))
  | .jump t => .op (.const rPc t)
  | .branch c t => .branch (c.rename (Fin.castAdd 3)) (.op (.const rPc t))
      (.seq (.op (.const rOut 1)) (.op (Op.bin .add rPc rPc rOut)))
  | .halt out =>
    .seq (.op (.copy rOut (Fin.castAdd 3 out))) (.seq (.op (.const rPc 0)) (.op (.const rHalt 1)))
  | .rand dst src => .seq (.rand (Fin.castAdd 3 dst) (Fin.castAdd 3 src))
      (.seq (.op (.const rOut 1)) (.op (Op.bin .add rPc rPc rOut)))

/-- Dispatch on `rPc` across `p.drop k` (`k ≤ pc < p.length`), costing `2 * (pc - k)` skipped
instructions before entering the matching `dispatchInstr`. -/
def dispatchList {r_p : ℕ} (k : ℕ) : List (Instr .standard r_p) → Code .standard (r_p + 3)
  | [] => .skip
  | [i] => dispatchInstr i
  | i :: rest =>
    let rPc : Fin (r_p + 3) := Fin.natAdd r_p 0
    let rOut : Fin (r_p + 3) := Fin.natAdd r_p 2
    .seq (.op (.const rOut k))
      (.branch (.lt rOut rPc) (dispatchList (k + 1) rest) (dispatchInstr i))

/-- Fixed-`p` structured PC-dispatch interpreter for flat `Program .standard r_p` using 3 extra
registers: `pc`, `haltedFlag`, `outVal`. Preserves `¬ReadsWidth`. -/
def ofProgramCode {r_p : ℕ} (p : Program .standard r_p) : Code .standard (r_p + 3) :=
  .loopUntil (.lt (Fin.natAdd r_p 0) (Fin.natAdd r_p 1)) (dispatchList 0 p)

private theorem dispatchList_all {r_p : ℕ} (P : Code .standard (r_p + 3) → Prop)
    (hskip : P .skip) (hconst : ∀ dst k, P (.op (.const dst k)))
    (hseq : ∀ c₁ c₂, P c₁ → P c₂ → P (.seq c₁ c₂))
    (hbranch : ∀ t c₁ c₂, P c₁ → P c₂ → P (.branch t c₁ c₂)) :
    ∀ k (q : List (Instr .standard r_p)), (∀ i ∈ q, P (dispatchInstr i)) → P (dispatchList k q)
  | _, [], _ => hskip
  | _, [i], hq => hq i List.mem_cons_self
  | k, i :: j :: rest, hq => hseq _ _ (hconst _ _) (hbranch _ _ _
      (dispatchList_all P hskip hconst hseq hbranch (k + 1) (j :: rest) fun x hx =>
        hq x (List.mem_cons_of_mem _ hx)) (hq i List.mem_cons_self))

theorem ofProgramCode_not_readsWidth {r_p : ℕ} {p : Program .standard r_p} (h : ¬p.ReadsWidth) :
    ¬(ofProgramCode p).ReadsWidth := by
  refine dispatchList_all (fun c => ¬c.ReadsWidth) id (fun _ _ => id) (fun _ _ h1 h2 =>
    not_or.mpr ⟨h1, h2⟩) (fun _ _ _ h1 h2 => not_or.mpr ⟨h1, h2⟩) 0 p fun i hi hrw => ?_
  cases i with
  | op o => exact h ⟨.op o, hi, by cases o <;> simp_all [dispatchInstr, Code.ReadsWidth,
      Instr.ReadsWidth, Op.ReadsWidth, Op.rename, Op.bin]⟩
  | _ => simp [dispatchInstr, Code.ReadsWidth, Op.ReadsWidth, Op.bin] at hrw

/-- `dispatchList 0 p` does not read the machine word width when `p` does not. -/
theorem dispatchList_not_readsWidth {r_p : ℕ} {p : Program .standard r_p} (h : ¬p.ReadsWidth) :
    ¬(dispatchList 0 p).ReadsWidth :=
  ofProgramCode_not_readsWidth h

private theorem embedData_set_slot {r_p : ℕ} (a b c a' b' c' : ℕ) (d : Data r_p) :
    (embedData ![a, b, c] d).set (Fin.natAdd r_p 0) a' = embedData ![a', b, c] d ∧
    (embedData ![a, b, c] d).set (Fin.natAdd r_p 1) b' = embedData ![a, b', c] d ∧
    (embedData ![a, b, c] d).set (Fin.natAdd r_p 2) c' = embedData ![a, b, c'] d := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · refine Data.ext (funext (Fin.addCases (fun i => ?_) (fun j => ?_))) rfl
      · grind
      · fin_cases j <;> simp [embedData, Data.set, Fin.ext_iff]

private theorem Data.extend_embedData {r s : ℕ} (extra : Fin s → ℕ) (d d' : Data r) :
    d'.extend (Fin.castAdd s) (embedData extra d) = embedData extra d' := by
  refine Data.ext (funext (Fin.addCases (fun i => ?_) (fun j => ?_))) rfl
  · simpa [Data.extend, embedData] using
      (Fin.castAdd_injective r s).extend_apply d'.regs (Fin.append d.regs extra) i
  · refine (Function.extend_apply' d'.regs (Fin.append d.regs extra) (Fin.natAdd r j)
      fun ⟨i, hi⟩ => Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r j.val))
        (congrArg Fin.val hi)).trans (by simp [embedData])

private theorem const_pc_step {r_p w L pc out t : ℕ} (d : Data r_p) (ht : Fits w t) :
    ExecBounded w L (.op (.const (B := .standard) (Fin.natAdd r_p 0) t))
      (embedData ![pc, 0, out] d) (embedData ![t, 0, out] d) 1 :=
  (embedData_set_slot pc 0 out t 0 out d).1 ▸ ExecBounded.const ht

private theorem step_pc_add_one {r_p w L pc out : ℕ} (d : Data r_p) (h1 : Fits w (1 : ℕ))
    (ht : Fits w (pc + 1)) :
    ExecBounded w L (.seq (.op (.const (B := .standard) (Fin.natAdd r_p 2) 1))
        (.op (Op.bin .add (Fin.natAdd r_p 0) (Fin.natAdd r_p 0) (Fin.natAdd r_p 2))))
      (embedData ![pc, 0, out] d) (embedData ![pc + 1, 0, 1] d) 2 := by
  have h1s : ExecBounded w L (.op (.const (B := .standard) (Fin.natAdd r_p 2) 1))
      (embedData ![pc, 0, out] d) (embedData ![pc, 0, 1] d) 1 :=
    (embedData_set_slot pc 0 out pc 0 1 d).2.2 ▸ ExecBounded.const h1
  have h2s := ExecBounded.bin (w := w) (L := L) (f := .add) (d := Fin.natAdd r_p 0)
    (i := Fin.natAdd r_p 0) (j := Fin.natAdd r_p 2) (x := embedData ![pc, 0, 1] d)
    (by simpa [embedData] using ht)
  rw [show BinOp.eval .add ((embedData ![pc, 0, 1] d).regs (Fin.natAdd r_p 0))
      ((embedData ![pc, 0, 1] d).regs (Fin.natAdd r_p 2)) = pc + 1 by simp [BinOp.eval, embedData],
    (embedData_set_slot pc 0 1 (pc + 1) 0 1 d).1] at h2s
  exact h1s.seq h2s

private theorem dispatchInstr_exec_next {r_p w₀ w : ℕ} {p : Program .standard r_p}
    (hw0 : w₀ ≤ w) {pc out : ℕ} {d : Data r_p} {s' : State r_p}
    {i : Instr .standard r_p} (hd : d.Bounded w₀) (hp : p[pc]? = some i)
    (hi_nw : ¬i.ReadsWidth) (hs' : step w₀ p ⟨pc, d⟩ = .next s') (htfit : Fits w s'.pc) :
    ∃ out', ExecBounded w (2 ^ w₀) (dispatchInstr i) (embedData ![pc, 0, out] d)
      (embedData ![s'.pc, 0, out'] s'.data) 4 ∧ s'.data.Bounded w₀ := by
  cases i with
  | op o =>
    simp only [step, hp] at hs'
    obtain ⟨d', ho, rfl⟩ : ∃ d', o.eval w₀ d = some d' ∧ State.mk (pc + 1) d' = s' := by
      cases ho : o.eval w₀ d <;> simp_all
    have hb : o.BoundedAccess (2 ^ w₀) d := by
      cases o with
      | load _ a | store a _ => exact hd.1 a
      | const | copy | alu => trivial
    have hoW : o.eval w d = some d' := Op.eval_mono_width hi_nw ho hw0
    have hren : ExecBounded w (2 ^ w₀) (.op (o.rename (Fin.castAdd 3))) (embedData ![pc, 0, out] d)
        (embedData ![pc, 0, out] d') 1 :=
      Data.extend_embedData ![pc, 0, out] d d' ▸ ExecBounded.rename (Fin.castAdd_injective r_p 3)
        (x' := embedData ![pc, 0, out] d)
        (by simpa [comap_embedData] using ExecBounded.op hb hoW)
    have h1fit : Fits w (1 : ℕ) := (Nat.succ_le_succ (Nat.zero_le pc)).trans_lt htfit
    exact ⟨1, .mono (hren.seq (step_pc_add_one d' h1fit htfit)) (by omega),
      (Exec.op ho).bounded hd⟩
  | jump t =>
    obtain rfl : State.mk t d = s' := by simpa [step, hp] using hs'
    exact ⟨out, .mono (const_pc_step d htfit) (by omega), hd⟩
  | branch c t =>
    obtain rfl : State.mk (if c.Holds d then t else pc + 1) d = s' := by simpa [step, hp] using hs'
    have hcond : (c.rename (Fin.castAdd 3)).Holds (embedData ![pc, 0, out] d) ↔ c.Holds d := by
      rw [Cond.holds_rename, comap_embedData]
    by_cases hc : c.Holds d
    · simp only [hc, ↓reduceIte] at htfit ⊢
      exact ⟨out, .mono (.branch_pos (hcond.mpr hc) (const_pc_step d htfit)) (by omega), hd⟩
    · simp only [hc, ↓reduceIte] at htfit ⊢
      have h1fit : Fits w (1 : ℕ) := (Nat.succ_le_succ (Nat.zero_le pc)).trans_lt htfit
      exact ⟨1, .mono (.branch_neg (mt hcond.mp hc) (step_pc_add_one d h1fit htfit)) (by omega),
        hd⟩
  | halt _ | rand _ _ => simp [step, hp] at hs'

private theorem dispatchInstr_exec_halt {r_p w₀ w L : ℕ} {p : Program .standard r_p} (hw : 1 ≤ w)
    (hw0 : w₀ ≤ w) {pc out v : ℕ} {d : Data r_p} {i : Instr .standard r_p} (hd : d.Bounded w₀)
    (hp : p[pc]? = some i) (hs' : step w₀ p ⟨pc, d⟩ = .halt v) :
    ExecBounded w L (dispatchInstr i) (embedData ![pc, 0, out] d) (embedData ![0, 1, v] d) 4 ∧
      Fits w v := by
  have h1fit : Fits w (1 : ℕ) := fits_one (by omega)
  cases i with
  | halt outReg =>
    obtain rfl : d.regs outReg = v := by simpa [step, hp] using hs'
    refine ⟨?_, (hd.1 outReg).mono hw0⟩
    have hc : ExecBounded w L
        (.op (.copy (B := .standard) (Fin.natAdd r_p 2) (Fin.castAdd 3 outReg)))
        (embedData ![pc, 0, out] d) (embedData ![pc, 0, d.regs outReg] d) 1 :=
      (embedData_set_slot pc 0 out pc 0 (d.regs outReg) d).2.2 ▸ by
        simpa [embedData] using ExecBounded.copy (B := .standard) (w := w) (L := L)
          (d := Fin.natAdd r_p 2) (s := Fin.castAdd 3 outReg) (x := embedData ![pc, 0, out] d)
    have h1 : ExecBounded w L (.op (.const (B := .standard) (Fin.natAdd r_p 1) 1))
        (embedData ![0, 0, d.regs outReg] d) (embedData ![0, 1, d.regs outReg] d) 1 :=
      (embedData_set_slot 0 0 (d.regs outReg) 0 1 (d.regs outReg) d).2.1 ▸
        ExecBounded.const h1fit
    exact .mono (hc.seq ((const_pc_step d (fits_zero w)).seq h1)) (by omega)
  | op o =>
    simp only [step, hp] at hs'
    cases ho : o.eval w₀ d <;> simp [ho] at hs'
  | jump _ | branch _ _ | rand _ _ => simp [step, hp] at hs'

private theorem dispatchList_exec {r_p w L : ℕ} {p : Program .standard r_p}
    (hlen : p.length ≤ 2 ^ w)
    (k : ℕ) (q : List (Instr .standard r_p)) (hkq : k + q.length ≤ p.length) :
    ∀ {pc out pc' halt' : ℕ} {d d' : Data r_p} {P : ℕ → Prop}, k ≤ pc → pc < k + q.length →
      (∀ out' i, q[pc - k]? = some i → ∃ out'', P out'' ∧
        ExecBounded w L (dispatchInstr i) (embedData ![pc, 0, out'] d)
          (embedData ![pc', halt', out''] d') 4) →
      ∃ out'', P out'' ∧ ExecBounded w L (dispatchList k q) (embedData ![pc, 0, out] d)
        (embedData ![pc', halt', out''] d') (2 * q.length + 3) := by
  induction q generalizing k with
  | nil => exact fun hk hlt _ => absurd hk (by simpa using hlt)
  | cons i rest ih =>
    intro pc out pc' halt' d d' P hk hlt hbody
    cases rest with
    | nil =>
      have hpc : pc = k := Nat.le_antisymm (Nat.le_of_lt_succ (by simpa using hlt)) hk
      obtain ⟨out'', hP, hex⟩ := hbody out i (by simp [hpc])
      exact ⟨out'', hP, .mono hex (by simp)⟩
    | cons j tail =>
      have hconst : ExecBounded w L (.op (.const (B := .standard) (Fin.natAdd r_p 2) k))
          (embedData ![pc, 0, out] d) (embedData ![pc, 0, k] d) 1 :=
        (embedData_set_slot pc 0 out pc 0 k d).2.2 ▸
          ExecBounded.const ((hk.trans_lt hlt |>.trans_le hkq).trans_le hlen)
      by_cases hlt' : k < pc
      · have hcond : (Cond.lt (Fin.natAdd r_p 2) (Fin.natAdd r_p 0)).Holds
            (embedData ![pc, 0, k] d) := by simpa [Cond.Holds, embedData] using hlt'
        obtain ⟨out'', hP, hih⟩ := ih (k + 1) (by
            simp only [List.length_cons] at hkq ⊢
            omega)
          (out := k) hlt' (by
            simp only [List.length_cons] at hlt ⊢
            omega) fun out' x hx =>
            hbody out' x (by rwa [show pc - k = (pc - (k + 1)) + 1 by omega,
              List.getElem?_cons_succ])
        exact ⟨out'', hP, .mono (hconst.seq (.branch_pos hcond hih)) (by
          simp only [List.length_cons]
          omega)⟩
      · have hpc : pc = k := by omega
        subst hpc
        have hcond : ¬(Cond.lt (Fin.natAdd r_p 2) (Fin.natAdd r_p 0)).Holds
            (embedData ![pc, 0, pc] d) := by simp [Cond.Holds, embedData]
        obtain ⟨out'', hP, hstep⟩ := hbody pc i (by simp)
        exact ⟨out'', hP, .mono (hconst.seq (.branch_neg hcond hstep)) (by
          simp only [List.length_cons]
          omega)⟩

/-- Execute one non-halting step of `p` via `dispatchList 0 p` within `2 * p.length + 3`
instructions. -/
theorem dispatchList_exec_next {r_p w₀ w pc out : ℕ} {p : Program .standard r_p} {d : Data r_p}
    {i : Instr .standard r_p} {s' : State r_p} (hw0 : w₀ ≤ w)
    (hlen : p.length ≤ 2 ^ w) (hd : d.Bounded w₀) (hp : p[pc]? = some i) (hi_nw : ¬i.ReadsWidth)
    (hs' : step w₀ p ⟨pc, d⟩ = .next s') (htfit : Fits w s'.pc) :
    ∃ out', ExecBounded w (2 ^ w₀) (dispatchList 0 p) (embedData ![pc, 0, out] d)
        (embedData ![s'.pc, 0, out'] s'.data) (2 * p.length + 3) ∧
      s'.data.Bounded w₀ := by
  have hpc : pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨out', hbd', hbody⟩ := dispatchList_exec hlen 0 p (Nat.zero_add p.length).le
    (pc := pc) (out := out) (pc' := s'.pc) (halt' := 0) (d := d) (d' := s'.data)
    (P := fun _ => s'.data.Bounded w₀) (Nat.zero_le _) ((Nat.zero_add _).symm ▸ hpc)
    fun _ x hx => by
      obtain rfl : i = x := Option.some.inj (hp.symm.trans (Nat.sub_zero pc ▸ hx))
      obtain ⟨o', ex', hb'⟩ := dispatchInstr_exec_next hw0 hd hp hi_nw hs' htfit
      exact ⟨o', hb', ex'⟩
  exact ⟨out', hbody, hbd'⟩

/-- Execute one halting step of `p` via `dispatchList 0 p` within `2 * p.length + 3`
instructions, establishing `Fits w v`. -/
theorem dispatchList_exec_halt {r_p w₀ w L pc out v : ℕ} {p : Program .standard r_p} {d : Data r_p}
    (hw : 1 ≤ w) (hw0 : w₀ ≤ w) (hlen : p.length ≤ 2 ^ w)
    (hd : d.Bounded w₀) (hhalt : step w₀ p ⟨pc, d⟩ = .halt v) :
    ExecBounded w L (dispatchList 0 p) (embedData ![pc, 0, out] d)
        (embedData ![0, 1, v] d) (2 * p.length + 3) ∧
      Fits w v := by
  have hpc_ex : ∃ i, p[pc]? = some i := by
    cases hp : p[pc]? with
    | none =>
      simp only [step, hp] at hhalt
      cases hhalt
    | some i => exact ⟨i, rfl⟩
  obtain ⟨i, hp⟩ := hpc_ex
  have hpc : pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨_, ⟨rfl, hfv⟩, hbody⟩ := dispatchList_exec (L := L) hlen 0 p (Nat.zero_add p.length).le
    (pc := pc) (out := out) (pc' := 0) (halt' := 1) (d := d) (d' := d)
    (P := fun o => o = v ∧ Fits w v) (Nat.zero_le _) ((Nat.zero_add _).symm ▸ hpc)
    fun _ x hx => by
      obtain rfl : i = x := Option.some.inj (hp.symm.trans (Nat.sub_zero pc ▸ hx))
      obtain ⟨ex', hfv⟩ := dispatchInstr_exec_halt (L := L) hw hw0 hd hp hhalt
      exact ⟨v, ⟨rfl, hfv⟩, ex'⟩
  exact ⟨hbody, hfv⟩

/-- Any execution state along a bounded run halting with `.halt v` satisfies `s.pc < p.length`. -/
theorem pc_lt_of_exec {B : Basis} {r_p w v : ℕ} {p : Program B r_p} :
    ∀ {m : ℕ} {s u : State r_p}, Runs w p s u m → step w p u = .halt v → s.pc < p.length
  | 0, s, _, .refl _, hhalt => by
    simp only [step] at hhalt
    cases hp : p[s.pc]? with
    | none => simp [hp] at hhalt
    | some _ => exact (List.getElem?_eq_some_iff.mp hp).1
  | _ + 1, s, _, hr, _ => by
    obtain ⟨_, hstep, _⟩ := hr.succ'
    simp only [Next, step] at hstep
    cases hp : p[s.pc]? with
    | none => simp [hp] at hstep
    | some _ => exact (List.getElem?_eq_some_iff.mp hp).1

private theorem ofProgramCode_loop_aux {r_p w₀ w v : ℕ} {p : Program .standard r_p}
    (hnw : ¬p.ReadsWidth) (hw : 1 ≤ w) (hw0 : w₀ ≤ w) (hlen : p.length ≤ 2 ^ w) :
    ∀ m (s u : State r_p) (out : ℕ), s.data.Bounded w₀ → s.pc < p.length →
      Runs w₀ p s u m → step w₀ p u = .halt v →
      ∃ y, ExecBounded w (2 ^ w₀) (ofProgramCode p) (embedData ![s.pc, 0, out] s.data) y
        ((2 * p.length + 6) * (m + 1)) ∧ y.regs ⟨r_p + 2, by omega⟩ = v ∧
        ∀ j : Fin 3, Fits w (y.regs ⟨r_p + j.val, by omega⟩)
  | m, s, u, out, hd, hpc, hr, hhalt => by
    have hnot : ¬(Cond.lt (Fin.natAdd r_p 0) (Fin.natAdd r_p 1)).Holds
        (embedData ![s.pc, 0, out] s.data) := by simp [Cond.Holds, embedData]
    cases m with
    | zero =>
      cases hr
      obtain ⟨hbody, hfv⟩ := dispatchList_exec_halt (L := 2 ^ w₀) (out := out) hw hw0 hlen hd
        hhalt
      refine ⟨embedData ![0, 1, v] s.data, .mono (Cslib.Program.ExecWithin.loopUntil_iter hnot
          hbody (Cslib.Program.ExecWithin.loopUntil_exit (by simp [Cond.Holds, embedData])))
          (by omega), embedData_regs_natAdd ![0, 1, v] s.data 2, fun j => ?_⟩
      change Fits w ((embedData ![0, 1, v] s.data).regs (Fin.natAdd r_p j))
      fin_cases j
      · exact (embedData_regs_natAdd ![0, 1, v] s.data 0).symm ▸ fits_zero w
      · exact (embedData_regs_natAdd ![0, 1, v] s.data 1).symm ▸ fits_one (w := w) (by omega)
      · exact (embedData_regs_natAdd ![0, 1, v] s.data 2).symm ▸ hfv
    | succ m =>
      obtain ⟨s', hstep, hrest⟩ := hr.succ'
      have hp : p[s.pc]? = some p[s.pc] := List.getElem?_eq_getElem hpc
      have hs'_pc : s'.pc < p.length := pc_lt_of_exec hrest hhalt
      have hi_nw : ¬p[s.pc].ReadsWidth := fun hrw => hnw ⟨p[s.pc], List.mem_of_getElem? hp, hrw⟩
      obtain ⟨out'', hbody, hbd'⟩ := dispatchList_exec_next (out := out) hw0 hlen hd hp hi_nw
        hstep (hs'_pc.trans_le hlen)
      obtain ⟨y, hy, hv, hfy⟩ := ofProgramCode_loop_aux hnw hw hw0 hlen m s' u out'' hbd'
        hs'_pc hrest hhalt
      exact ⟨y, .mono (Cslib.Program.ExecWithin.loopUntil_iter hnot hbody hy) (by nlinarith),
        hv, hfy⟩

/-- Frontier-bounded execution of `ofProgramCode p` with address bound `2 ^ w₀` within
`(2 * p.length + 6) * t` instructions when `p` runs at width `w₀ ≤ w` without reading `w`
(`1 ≤ w` and `p.length ≤ 2 ^ w`). -/
theorem ofProgramCode_execBounded {r_p w w₀ v t : ℕ} {p : Program .standard r_p}
    (hnw : ¬p.ReadsWidth) (hw : 1 ≤ w) (hw0 : w₀ ≤ w) (hlen : p.length ≤ 2 ^ w) {d : Data r_p}
    (hd0 : d.Bounded w₀) (he : Executes w₀ p ⟨0, d⟩ v t) :
    ∃ y, ExecBounded w (2 ^ w₀) (ofProgramCode p) (embedData ![0, 0, 0] d) y
        ((2 * p.length + 6) * t) ∧
      (∀ a, 2 ^ w₀ ≤ a → y.mem a = d.mem a) ∧ y.regs ⟨r_p + 2, by omega⟩ = v ∧
      ∀ j : Fin 3, Fits w (y.regs ⟨r_p + j.val, by omega⟩) := by
  obtain ⟨u, m, hr, hhalt, rfl⟩ := he
  have hpc0 : 0 < p.length := pc_lt_of_exec hr hhalt
  obtain ⟨y, hy, hv, hf⟩ := ofProgramCode_loop_aux hnw hw hw0 hlen m ⟨0, d⟩ u 0 hd0 hpc0 hr hhalt
  refine ⟨y, hy, fun a ha => ?_, hv, hf⟩
  obtain ⟨_, _, hex⟩ := hy
  exact hex.mem_eq_of_ge ha

end Cslib.WordRAM.FourRussians
