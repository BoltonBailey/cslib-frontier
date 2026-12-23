/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FrameHeader
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame
public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.Randomized.SymbolicExec
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.UpdateSimp
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Fixed-program guess-frame writer reading a table from memory

The writer reads a two-word descriptor for each pin from memory. The instruction sequence
of `GuessFrame.Loop.code` is independent of the frame length.

* `tag = 0`: write literal `0`;
* `tag = 1`: write literal `1`;
* `tag = 2`: draw one fair bit (`rand value one`) and write it;
* `tag = 3`: load `*arg` and write it.

## Main definitions

* `pinTag` and `pinArg` give the two words of each descriptor in `Table`.
* `Ready` tracks the loop registers of the fixed program `code`.

## Main results

* `law_and_depth` gives the memory law after writing the length word and counts fair requests.
* `Header.law_and_depth` loads the frame configuration before running the same loop.
-/

public section

namespace Cslib.WordRAM.GuessFrame

namespace Loop

open Cslib.Probability
open scoped Randomized

/-- Frame length-word address. -/
abbrev base : Fin 11 := 0
/-- Descriptor table pointer (advances by `2` per pin). -/
abbrev ptr : Fin 11 := 1
/-- Remaining pins to process. -/
abbrev remaining : Fin 11 := 2
/-- Output cursor (starts at `base + 1`, advances by `1` per pin). -/
abbrev cursor : Fin 11 := 3
/-- Constant zero. -/
abbrev zero : Fin 11 := 4
/-- Constant one. -/
abbrev one : Fin 11 := 5
/-- Constant two. -/
abbrev two : Fin 11 := 6
/-- Constant three. -/
abbrev three : Fin 11 := 7
/-- Current pin tag (`0`, `1`, `2`, or `3`). -/
private abbrev tag : Fin 11 := 8
/-- Current pin argument (`src` for `read`, `0` otherwise). -/
private abbrev arg : Fin 11 := 9
/-- Current output word. -/
private abbrev value : Fin 11 := 10

/-- First word of the memory descriptor for a `GuessFrame.Pin`. -/
@[expose] def pinTag : Pin → ℕ
  | .literal false => 0
  | .literal true => 1
  | .choose => 2
  | .read _ => 3

/-- Second word of the memory descriptor for a `GuessFrame.Pin`. -/
@[expose] def pinArg : Pin → ℕ
  | .literal _ => 0
  | .choose => 0
  | .read src => src

/-- Memory holds the two-word descriptor table for `pins` starting at `table`. -/
@[expose] def Table (mem : ℕ → ℕ) (table : ℕ) (pins : List Pin) : Prop :=
  ∀ i (hi : i < pins.length),
    mem (table + 2 * i) = pinTag pins[i] ∧ mem (table + 2 * i + 1) = pinArg pins[i]

private theorem Table.update_of_le {mem : ℕ → ℕ} {p cur : ℕ} {pins : List Pin}
    (h : Table mem p pins) (hsep : p + 2 * pins.length ≤ cur) (v : ℕ) :
    Table (Function.update mem cur v) p pins := by
  intro i hi
  update_simp using h i hi

private theorem Table.tail {mem : ℕ → ℕ} {p : ℕ} {pin : Pin} {pins : List Pin}
    (h : Table mem p (pin :: pins)) : Table mem (p + 2) pins := by
  intro i hi
  simpa only [show p + 2 * (i + 1) = p + 2 + 2 * i by omega, List.getElem_cons_succ]
    using h (i + 1) (Nat.succ_lt_succ hi)

private def readEntry : Code .exact 11 := ram_exact[
  tag ← *ptr; ptr ← ptr + one; arg ← *ptr; ptr ← ptr + one
]

private def pickValue : Code .exact 11 :=
  .branch (.lt tag two) (.op (.copy value tag))
    (.branch (.lt tag three) (.rand value one) (.op (.load value arg)))

private def writeStep : Code .exact 11 := ram_exact[
  *cursor ← value; cursor ← cursor + one; remaining ← remaining - one
]

/-- One iteration of the fixed guess-frame loop. -/
private def body : Code .exact 11 := .seq readEntry (.seq pickValue writeStep)

/-- Single constant-size exact-basis guess-frame writer, fixed before `n`. -/
def code : Code .exact 11 :=
  .seq ram_exact[
    zero ← #0; one ← #1; two ← #2; three ← #3;
    *base ← remaining; cursor ← base + one
  ] (.loop (.lt zero remaining) body)

/-- Loop invariant for `GuessFrame.Loop.code`. -/
@[expose] def Ready (x : Data 11) (cur p rem : ℕ) : Prop :=
  x.regs zero = 0 ∧ x.regs one = 1 ∧ x.regs two = 2 ∧ x.regs three = 3 ∧
    x.regs cursor = cur ∧ x.regs ptr = p ∧ x.regs remaining = rem

attribute [local grind =] pinTag pinArg Ready

private theorem exec_readEntry {w : ℕ} (pin : Pin) (x : Data 11) {cur p rem : ℕ}
    (hr : Ready x cur p rem) (hptr : Fits w (p + 2))
    (ht : x.mem p = pinTag pin) (ha : x.mem (p + 1) = pinArg pin) :
    let y := (((x.set tag (pinTag pin)).set ptr (p + 1)).set arg (pinArg pin)).set ptr (p + 2)
    ExecWithin w readEntry x y 4 ∧ Ready y cur (p + 2) rem ∧
      y.regs tag = pinTag pin ∧ y.regs arg = pinArg pin ∧ y.mem = x.mem := by
  have hp1 : Fits w (p + 1) := by fits
  rcases hr with ⟨h0, h1, h2, h3, hcur, hpr, hrem⟩
  refine ⟨?_, by grind, by grind, by grind, rfl⟩
  wram_exec [readEntry, h1, hpr, hp1, hptr, ht, ha]

private theorem exec_writeStep {w : ℕ} (x : Data 11) {cur p rem v : ℕ}
    (hr : Ready x cur p (rem + 1))
    (hv : x.regs value = v) (hcurFit : Fits w (cur + 1)) (hremFit : Fits w rem) :
    let y := (((x.write cur v).set cursor (cur + 1)).set remaining rem)
    ExecWithin w writeStep x y 3 ∧ Ready y (cur + 1) p rem ∧
      y.mem = Function.update x.mem cur v := by
  obtain ⟨h0, h1, h2, h3, hcur, hp, hrem⟩ := hr
  have hcur0 : Fits w cur := by fits
  have hsub : rem + 1 - 1 = rem := Nat.add_sub_cancel rem 1
  refine ⟨?_, by grind, rfl⟩
  wram_exec [writeStep, h1, hcur, hrem, hv, hcurFit, hcur0, hremFit, hsub]

open RegisterTrace.BinaryChoice (AtDepth)

/-- A deterministic prefix leaves the binary depth of its continuation unchanged. -/
private theorem atDepth_seq_det {B : Basis} {w r T U R d : ℕ} {a b : Code B r}
    {x y : Data r} {P : Data r → Prop} (ha : ExecWithin w a x y T)
    (hb : ExecRandWithin w b y P U R) (hd : AtDepth d (codeComp w b y)) :
    AtDepth d (codeComp w (.seq a b) x) := by
  have h := ha.execRandWithin (P := (· = y)) rfl
  simpa only [Nat.zero_add] using h.atDepth_seq h.atDepth_zero
    (fun u hu => by
      subst u
      exact hb)
    (fun u hu => by
      subst u
      exact hd)

/-- A successful loop iteration adds the depth of the body to that of the remaining loop. -/
private theorem atDepth_loop_iter {B : Basis} {r w T R T' R' : ℕ} {c : Code B r}
    {x : Data r} {P Q : Data r → Prop} {cond : Cond r} {n m : ℕ}
    (h : ExecRandWithin w c x P T R)
    (hc : cond.Holds x) (hd : AtDepth n (codeComp w c x))
    (hl : ∀ y, P y → ExecRandWithin w (.loop cond c) y Q T' R')
    (hdl : ∀ y, P y → AtDepth m (codeComp w (.loop cond c) y)) :
    AtDepth (n + m) (codeComp w (.loop cond c) x) := by
  obtain ⟨p, hp, _, hs⟩ := h
  have run (z : Data r × ℕ) (hz : z ∈ p.support) :
      ExecRand w (.loop cond c) z.1 (codeComp w (.loop cond c) z.1) :=
    codeComp_execRand ((hl z.1 (hs z hz).1).imp fun _ hq => hq.1)
  rw [hp.codeComp_eq] at hd
  rw [(ExecRand.loop_iter hc hp run).codeComp_eq]
  exact hd.bindMap (fun z hz => hdl z.1 (hs z hz).1) _

private noncomputable def pinLaw (mem : ℕ → ℕ) : Pin → PMF ℕ
  | .literal b => PMF.pure b.toNat
  | .read src => PMF.pure (mem src)
  | .choose => (PMF.uniformOfFintype (Fin 2)).map Fin.val

private theorem pick_law {w : ℕ} (pin : Pin) (y : Data 11)
    (hy1 : y.regs one = 1) (hy2 : y.regs two = 2) (hy3 : y.regs three = 3)
    (hytag : y.regs tag = pinTag pin) (hyarg : y.regs arg = pinArg pin)
    (hfit3 : Fits w 3) :
    ExecRandLaw w pickValue y (fun u => ∃ v, u = y.set value v)
      5 (choiceCount [pin]) (fun u => u.regs value) (pinLaw y.mem pin) ∧
    AtDepth (choiceCount [pin]) (codeComp w pickValue y) := by
  have det (v : ℕ) (he : ExecWithin w pickValue y (y.set value v) 5) :
      ExecRandLaw w pickValue y (fun u => ∃ a, u = y.set value a)
        5 0 (fun u => u.regs value) (PMF.pure v) ∧
      AtDepth 0 (codeComp w pickValue y) := by
    have h := ExecRandLaw.of_execWithin (P := fun u => ∃ a, u = y.set value a)
      (f := fun u => u.regs value) he ⟨v, rfl⟩
    exact ⟨h.congr_law (by wram_simp), h.execRandWithin.atDepth_zero⟩
  cases pin with
  | literal b =>
    refine det b.toNat ?_
    cases b <;> wram_exec [pickValue, hytag, hy2, pinTag] <;> rfl
  | read src =>
    refine det (y.mem src) ?_
    wram_exec [pickValue, hytag, hy2, hy3, hyarg, pinTag, pinArg]
  | choose =>
    have hc1 : ¬ (Cond.lt tag two).Holds y := by grind
    have hc2 : (Cond.lt tag three).Holds y := by grind
    have hf : Fits w (y.regs one) := by
      rw [hy1]
      fits
    have draw := ExecRandLaw.rand (B := .exact) (dst := value) (src := one)
      (P := fun u => ∃ v, u = y.set value v) (f := fun u => u.regs value)
      hf fun k => ⟨k.val, rfl⟩
    constructor
    · refine ((ExecRandLaw.branch_neg hc1 (ExecRandLaw.branch_pos hc2 draw)).mono
        (fun _ h => h) (by decide) le_rfl).congr_law ?_
      simp only [Data.set, Function.update_self, pinLaw]
      exact congrArg (fun n => (PMF.uniformOfFintype (Fin (n + 1))).map Fin.val) hy1
    · obtain ⟨m, hm, _⟩ := draw
      have he : ExecRand w pickValue y _ := ExecRand.branch_neg hc1 (ExecRand.branch_pos hc2 hm)
      rw [he.codeComp_eq]
      exact ((hm.atDepth_rand_one hy1).map _).map _

private theorem body_law {w : ℕ} (pin : Pin) (pins : List Pin) (x : Data 11) {cur p : ℕ}
    (hr : Ready x cur p (pin :: pins).length)
    (hfit3 : Fits w 3) (hptr2 : Fits w (p + 2))
    (hcur1 : Fits w (cur + 1)) (hremFit : Fits w pins.length)
    (htable : Table x.mem p (pin :: pins)) :
    ExecRandLaw w body x
      (fun z => Ready z (cur + 1) (p + 2) pins.length ∧
        ∃ v, z.mem = Function.update x.mem cur v)
      12 (choiceCount [pin]) (·.mem)
      ((pinLaw x.mem pin).bind fun v => PMF.pure (Function.update x.mem cur v)) ∧
    AtDepth (choiceCount [pin]) (codeComp w body x) := by
  have hhead := htable 0 (Nat.zero_lt_succ _)
  obtain ⟨hre, hy, hytag, hyarg, hymem⟩ := exec_readEntry pin x hr hptr2 hhead.1 hhead.2
  set y := (((x.set tag (pinTag pin)).set ptr (p + 1)).set arg (pinArg pin)).set ptr (p + 2)
  have ⟨_, hy1, hy2, hy3, _⟩ := hy
  obtain ⟨hpick, hd⟩ := pick_law pin y hy1 hy2 hy3 hytag hyarg hfit3
  rw [hymem] at hpick
  let post := fun z => Ready z (cur + 1) (p + 2) pins.length ∧
    ∃ v, z.mem = Function.update x.mem cur v
  have hwrite (u : Data 11) (hu : ∃ v, u = y.set value v) :
      ExecRandLaw w writeStep u post 3 0 (·.mem)
        (PMF.pure (Function.update x.mem cur (u.regs value))) := by
    rcases hu with ⟨v, rfl⟩
    obtain ⟨hws, hzR, hzM⟩ := exec_writeStep (y.set value v) (cur := cur) (p := p + 2)
      (rem := pins.length) (v := v) (by grind) (by grind) hcur1 hremFit
    rw [show (y.set value v).mem = x.mem from hymem] at hzM
    exact (ExecRandLaw.of_execWithin (P := post) (f := (·.mem)) hws ⟨hzR, v, hzM⟩).congr_law
      (by grind)
  have hpw := ExecRandLaw.seq (κ := fun v => PMF.pure (Function.update x.mem cur v))
    hpick hwrite
  have hpwD := hpick.execRandWithin.atDepth_seq hd (fun u hu => (hwrite u hu).execRandWithin)
    (fun u hu => (hwrite u hu).execRandWithin.atDepth_zero)
  exact ⟨ExecRandLaw.seq_det hre hpw, atDepth_seq_det hre hpw.execRandWithin hpwD⟩

private theorem loop_law {w : ℕ} (pins : List Pin) (x : Data 11) {cur p : ℕ}
    (hr : Ready x cur p pins.length)
    (hfit3 : Fits w 3) (hptr : Fits w (p + 2 * pins.length))
    (hcur : Fits w (cur + pins.length))
    (hsep : p + 2 * pins.length ≤ cur)
    (htable : Table x.mem p pins) :
    ExecRandLaw w (.loop (.lt zero remaining) body) x
      (fun y => Ready y (cur + pins.length) (p + 2 * pins.length) 0)
      (14 * pins.length + 2) (choiceCount pins) (·.mem)
      (memoryLaw pins x.mem cur) ∧
    AtDepth (choiceCount pins) (codeComp w (.loop (.lt zero remaining) body) x) := by
  induction pins generalizing x cur p with
  | nil =>
    have h := ExecRandLaw.loop_exit (w := w) (cond := .lt zero remaining) (body := body) (x := x)
      (f := (·.mem)) (P := fun u => Ready u cur p 0) (by grind) hr
    simpa [choiceCount, memoryLaw] using And.intro h h.execRandWithin.atDepth_zero
  | cons pin pins ih =>
    have hgo : (Cond.lt zero remaining).Holds x := by grind
    simp only [List.length_cons] at hcur hptr hsep ⊢
    obtain ⟨hbody, hd⟩ := body_law pin pins x hr hfit3 (by fits) (by fits) (by fits) htable
    have htail (z : Data 11) (hz : Ready z (cur + 1) (p + 2) pins.length ∧
        ∃ v, z.mem = Function.update x.mem cur v) :=
      match hz with
      | ⟨hzR, v, hzM⟩ =>
        ih z hzR (by fits) (by fits) (by omega) (hzM ▸ (htable.update_of_le hsep v).tail)
    have hc : choiceCount ([pin] ++ pins) = choiceCount [pin] + choiceCount pins := by
      simp only [choiceCount, List.filter_append, List.length_append]
    rw [show choiceCount (pin :: pins) = _ from hc]
    constructor
    · have hiter := ExecRandLaw.loop_iter (κ := fun m => memoryLaw pins m (cur + 1))
        hgo hbody fun z hz => (htail z hz).1
      refine (hiter.mono (fun z hz => by grind) (by omega) le_rfl).congr_law ?_
      cases pin <;> simp [pinLaw, memoryLaw, pmf_norm]
    · exact atDepth_loop_iter hbody.execRandWithin hgo hd
        (fun z hz => (htail z hz).1.execRandWithin) (fun z hz => (htail z hz).2)

/-- The same loop run determines the output distribution and the exact number of binary
choices used to obtain it. -/
theorem law_and_depth {w : ℕ} (pins : List Pin) (x : Data 11)
    (hrem : x.regs remaining = pins.length)
    (hfit3 : Fits w 3)
    (hbase : Fits w (x.regs base + 1 + pins.length))
    (hsep : x.regs ptr + 2 * pins.length ≤ x.regs base)
    (htable : Table x.mem (x.regs ptr) pins) :
    ExecRandLaw w code x
      (fun y => Ready y (x.regs base + 1 + pins.length) (x.regs ptr + 2 * pins.length) 0)
      (14 * pins.length + 8) (choiceCount pins) (·.mem)
      (memoryLaw pins (Function.update x.mem (x.regs base) pins.length) (x.regs base + 1)) ∧
    AtDepth (choiceCount pins) (codeComp w code x) := by
  let x1 := (((((x.set zero 0).set one 1).set two 2).set three 3).write (x.regs base)
    pins.length).set cursor (x.regs base + 1)
  have hpre : ExecWithin w ram_exact[
      zero ← #0; one ← #1; two ← #2; three ← #3;
      *base ← remaining; cursor ← base + one] x x1 6 := by
    wram_exec [x1, hrem]
  have hloop := loop_law pins x1 (cur := x.regs base + 1) (p := x.regs ptr) (by grind)
    hfit3 (by fits) hbase (by omega) (htable.update_of_le hsep pins.length)
  exact ⟨(ExecRandLaw.seq_det hpre hloop.1).mono (fun _ h => h) (by omega) le_rfl,
    atDepth_seq_det hpre hloop.1.execRandWithin hloop.2⟩

end Loop

namespace Header

open RegisterTrace.BinaryChoice
open scoped Randomized

variable {n : ℕ}

private def inputs (bank : Fin 11 ↪ Fin n) : Fin 3 ↪ Fin n :=
  (Fin.castAddEmb 8).trans bank

/-- Install a guess frame from a header at an offset in the caller's configuration. -/
def code (off : ℕ) (bank : Fin 11 ↪ Fin n) : Code .exact (2 + n) :=
  (FrameHeader.code off (inputs bank)).seq (Loop.code.rename (Fin.natAdd 2 ∘ bank))

/-- Header loading costs nine deterministic steps and leaves the law and draw depth unchanged. -/
theorem law_and_depth {w addr off dst table : ℕ} (bank : Fin 11 ↪ Fin n) (pins : List Pin)
    (x : Data (2 + n)) (hp : x.regs (FrameHeader.ptr n) = addr)
    (header : Block.HoldsList (addr + off) [dst, table, pins.length] x.mem)
    (hf : Fits w (addr + off + 2))
    (hbase : Fits w (dst + 1 + pins.length)) (hsep : table + 2 * pins.length ≤ dst)
    (ht : Loop.Table x.mem table pins) :
    ExecRandLaw w (code off bank) x (fun y => y.regs (FrameHeader.ptr n) = addr)
      (14 * pins.length + 17) (choiceCount pins) (·.mem)
      (memoryLaw pins (Function.update x.mem dst pins.length) (dst + 1)) ∧
    AtDepth (choiceCount pins) (codeComp w (code off bank) x) := by
  obtain ⟨y, hy, hyPtr, hb, ht', hl, hm⟩ := FrameHeader.exec (inputs bank) x hp header hf
  let ρ := Fin.natAdd 2 ∘ bank
  have inj : Function.Injective ρ := (Fin.natAdd_injective _ _).comp bank.injective
  change (y.comap ρ).regs Loop.base = dst at hb
  change (y.comap ρ).regs Loop.ptr = table at ht'
  have hmem : (y.comap ρ).mem = x.mem := hm
  have hfit : Fits w 3 := (show Fits 2 3 by decide).mono (hf.lt_of_pow_le (k := 1) (by omega))
  obtain ⟨law, depth⟩ := Loop.law_and_depth pins (y.comap ρ) hl hfit
    (by rwa [hb]) (by rwa [hb, ht']) (by rwa [hmem, ht'])
  refine ⟨?_, Loop.atDepth_seq_det hy (law.execRandWithin.rename inj)
    (law.execRandWithin.atDepth_rename inj depth)⟩
  rw [hb, hmem] at law
  refine (ExecRandLaw.seq_det hy (law.rename inj)).mono ?_ (by omega) le_rfl
  rintro _ ⟨z, _, rfl⟩
  exact (Data.extend_regs_of_forall_ne z y (FrameHeader.ptr n)
    fun _ => (Fin.castAdd_ne_natAdd _ _).symm).trans hyPtr

end Header

end Cslib.WordRAM.GuessFrame

end
