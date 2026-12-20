/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.Computability.WordRAM.MapOp
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.WramOmega

/-!
# High-watermark corollaries, flat program compiler, and front-door wrappers

Flat `Program` compilation, high-watermark arithmetic corollaries, and startup/IO wrappers built on
`CslibFrontier.Computability.WordRAM.WordSize.Compile`,
`CslibFrontier.Computability.WordRAM.WordSize.BitStream`, and
`CslibFrontier.Computability.WordRAM.Multiword.Exact`:

* **Contiguous bit-budget high-watermark arithmetic** (`mul_lt_two_pow_of_two_mul_le`,
  `one_add_packedWords_lt_two_pow`): turns `S * w₁ ≤ 2 ^ w₂` into the word-size fit and standalone
  `base = 1` frontier obligations (`2 ≤ w₂` already implies strict
  `1 + packedWords S w₁ w₂ < 2 ^ w₂`, with no dependence on the ratio cap `C`).
* **Uniform flat `Program` compilation** (`compileProgram`, `compileProgram_executesBounded`,
  `compileProgram_executesBounded_of_lt`): compiles arbitrary flat programs over `wordBasis isExact`
  via a static jump-offset table so per-step dilation `multiStepFactor C maxBits` is independent of
  `p.length`, `S`, `w₁`, and `w₂`, preserves explicit memory-access bounds
  `< base + packedWords S w₁ w₂` (`NextBounded` / `RunsBounded` / `ExecutesBounded`), writes the
  full logical halting value across `flatOutLimbs r C`, and halts with `min v (2 ^ w₂ - 1)` in
  `flatOutReg r C` (collapsing to `v` whenever `v < 2 ^ w₂`). Also exports generic simulation-map
  transport (`programMapSimulates`, `RunsBounded.mapSimulates`, `ExecutesBounded.mapSimulates`).
* **Startup and I/O wrappers**: fixed source width (`compileBakeWidthCode`, initializes `w₁`;
  caller still supplies `base`), custom width initializers (`compileWithWidthRule`, initializes `w₁`
  via `initW`; caller still supplies `base`), doubling (`compileDoubleCode`, sets `w₁ = 2 * w₂`;
  caller still supplies `base`), halving (`compileHalveCode`, sets `w₁ = w₂ / 2` on the
  single-register path; caller still supplies `base`), sublinear-time standalone packed entry
  (`standalonePackedCode`, sets `base = 1` and preserves `mem 0`; caller still supplies `w₁`),
  linear-time packing of disjoint word-by-word inputs (`packInputCode`), and saturating single-word
  output extraction (`extractOutputCode`).

## Width sensitivity and literal step cost

Routines that must depend on the physical word width `w₂` (`compileDoubleCode`, `compileHalveCode`,
and the underlying radix-setup and bit-stream subroutines invoked on the multi-limb path) read `w₂`
via `Op.exactWidth` so target code is uniform in `w₂`. Pure limb-moving and helper fragments (such
as `copyToScratch`, `copyFromScratch`, bitwise, copy, multiplication, and zero-divisor check
gadgets) are width-independent; no `Code.ReadsWidth` theorem is exported by this file. On the
multi-limb path, the per-step dilation factor `multiStepFactor C maxBits` includes
`(4 * (3 * C) + 1) * maxBits`, where `maxBits` is the maximum bit length `Nat.log 2 v + 1` of
compile-time `.const` immediates in the source program (and `0` when none appear).

## Main definitions

* `Cslib.WordRAM.WordSize.NextBounded`, `RunsBounded`, `ExecutesBounded`, `programMapSimulates`
* `Cslib.WordRAM.WordSize.compileProgram`, `flatBlockLen`, `flatOffset` (with `flatOffset_zero`,
  `flatOffset_succ`), `flatOutLimbs`, `flatOutReg`, `programMaxConstBits`
* `Cslib.WordRAM.WordSize.compileWithWidthRule`, `compileBakeWidthCode`, `compileDoubleCode`,
  `compileHalveCode`, `standalonePackedCode`, `packInputCode`, `extractOutputCode`

## Main results

* `Cslib.WordRAM.WordSize.mul_lt_two_pow_of_two_mul_le`,
  `Cslib.WordRAM.WordSize.one_add_packedWords_lt_two_pow`
* `Cslib.WordRAM.WordSize.compileProgram_executesBounded`,
  `Cslib.WordRAM.WordSize.compileProgram_executesBounded_of_lt`,
  `Cslib.WordRAM.WordSize.RunsBounded.mapSimulates`,
  `Cslib.WordRAM.WordSize.ExecutesBounded.mapSimulates`
* `Cslib.WordRAM.WordSize.compileWithWidthRule_execBounded`,
  `Cslib.WordRAM.WordSize.compileBakeWidthCode_execBounded`,
  `Cslib.WordRAM.WordSize.compileDoubleCode_execBounded`,
  `Cslib.WordRAM.WordSize.compileHalveCode_execBounded`,
  `Cslib.WordRAM.WordSize.standalonePackedCode_execBounded`,
  `Cslib.WordRAM.WordSize.packInputCode_execBounded`,
  `Cslib.WordRAM.WordSize.extractOutputCode_isRegOnlyCode`,
  `Cslib.WordRAM.WordSize.extractOutputCode_exec`
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword
open Cslib.WordRAM.Multiword.Schoolbook (registers)

private theorem sq_lt_two_mul_two_pow {w : ℕ} (hw : 2 ≤ w) : w * w < 2 * 2 ^ w := by
  induction w with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hw) with rfl | hk
    · decide
    · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk2
      · decide
      · have hih := ih (by omega)
        have hstep : 2 * k + 1 ≤ k * k := by nlinarith
        rw [Nat.pow_succ]
        nlinarith

/-! ## Section 1: Contiguous `M`-bit high-watermark arithmetic -/

/-- Any ratio cap `C` satisfying `max 2 (2 * C) ≤ w₂` ensures `C * w₂ < 2 ^ w₂` (so every logical
width `w₁ ≤ C * w₂` fits inside a single target word). -/
theorem mul_lt_two_pow_of_two_mul_le {C w₂ : ℕ} (hw₂ : max 2 (2 * C) ≤ w₂) : C * w₂ < 2 ^ w₂ := by
  have h1 : 2 ≤ w₂ := le_trans (le_max_left _ _) hw₂
  have h2 : 2 * C ≤ w₂ := le_trans (le_max_right _ _) hw₂
  have hsq := sq_lt_two_mul_two_pow h1
  have hmul : 2 * (C * w₂) ≤ w₂ * w₂ := by nlinarith
  omega

/-- Under a contiguous bit budget `S * w₁ ≤ 2 ^ w₂`, every target width `2 ≤ w₂` already places the
standalone `base = 1` frontier strictly below `2 ^ w₂` (`Fits w₂`). Callers with an intermediate
high-watermark `S * w₁ ≤ M ≤ 2 ^ w₂` can pass `hM.trans hwM`. -/
theorem one_add_packedWords_lt_two_pow {S w₁ w₂ : ℕ} (hM : S * w₁ ≤ 2 ^ w₂) (hw₂ : 2 ≤ w₂) :
    1 + packedWords S w₁ w₂ < 2 ^ w₂ := by
  have hwpos : 0 < w₂ := by omega
  have hdiv : packedWords S w₁ w₂ < 2 ^ w₂ - 1 := by
    unfold packedWords
    rw [Nat.div_lt_iff_lt_mul hwpos]
    have hlin : 2 * w₂ ≤ 2 ^ w₂ := by
      have hsq := sq_lt_two_mul_two_pow hw₂
      rcases eq_or_lt_of_le hw₂ with rfl | hgt
      · decide
      · rcases eq_or_lt_of_le (show 3 ≤ w₂ by omega) with rfl | h4
        · decide
        · nlinarith
    rcases eq_or_lt_of_le hw₂ with rfl | hgt
    · norm_num at hM ⊢
      omega
    · have : 2 ^ w₂ * 3 ≤ 2 ^ w₂ * w₂ := Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_sub_right_distrib, Nat.one_mul]
      omega
  omega

/-! ## Section 2: Flat programs with bounded target memory access -/

/-- One non-halting step of a flat program `p` whose data operation (if any) accesses only addresses
strictly below `L`. -/
@[expose] def NextBounded {B : Basis} {r : ℕ} (w L : ℕ) (p : Program B r) (s t : State r) : Prop :=
  Next w p s t ∧ ∀ o, p[s.pc]? = some (.op o) → o.BoundedAccess L s.data

/-- Exact-step non-halting run of `p` with every memory access strictly below `L`. -/
abbrev RunsBounded {B : Basis} {r : ℕ} (w L : ℕ) (p : Program B r) :
    State r → State r → ℕ → Prop :=
  Relation.RelatesInSteps (NextBounded w L p)

/-- Halting run of `p` returning `v` in exactly `n` instructions (including the final `halt`) with
every memory access strictly below `L`. -/
@[expose] def ExecutesBounded {B : Basis} {r : ℕ} (w L : ℕ) (p : Program B r)
    (s : State r) (v n : ℕ) : Prop :=
  ∃ t m, RunsBounded w L p s t m ∧ step w p t = .halt v ∧ n = m + 1

/-- Forget the memory-access bound on `RunsBounded`. -/
theorem RunsBounded.toRuns {B : Basis} {r w L n : ℕ} {p : Program B r} {s t : State r}
    (h : RunsBounded w L p s t n) : Runs w p s t n :=
  h.map id fun _ _ hs => hs.1

/-- Forget the memory-access bound on `ExecutesBounded`. -/
theorem ExecutesBounded.toExecutes {B : Basis} {r w L v n : ℕ} {p : Program B r} {s : State r}
    (h : ExecutesBounded w L p s v n) : Executes w p s v n :=
  let ⟨t, m, hr, hh, hn⟩ := h
  ⟨t, m, hr.toRuns, hh, hn⟩

/-- Translate a flat program along a basis simulation `ψ : B.Simulates B'`. -/
@[expose] def programMapSimulates {B B' : Basis} (ψ : B.Simulates B') {r : ℕ} (p : Program B r) :
    Program B' r :=
  p.map fun
    | .op o => .op (o.mapSimulates ψ)
    | .jump t => .jump t
    | .branch c t => .branch c t
    | .halt i => .halt i
    | .rand d s => .rand d s

/-- Lift `RunsBounded` along a basis simulation `ψ : B.Simulates B'`. -/
theorem RunsBounded.mapSimulates {B B' : Basis} (ψ : B.Simulates B') {r w L n : ℕ}
    {p : Program B r} {s t : State r} (h : RunsBounded w L p s t n) :
    RunsBounded w L (programMapSimulates ψ p) s t n := by
  refine h.map id fun a b ⟨hn, hb⟩ => ?_
  unfold Next step at hn
  rcases hget : p[a.pc]? with _ | instr
  · simp [hget] at hn
  · simp only [hget] at hn
    cases instr with
    | op o =>
      have hget' : (programMapSimulates ψ p)[a.pc]? = some (.op (o.mapSimulates ψ)) := by
        simp [programMapSimulates, hget]
      cases he : o.eval w a.data with
      | none => simp [he] at hn
      | some y =>
        simp only [he] at hn
        cases hn
        refine ⟨by simp [Next, step, hget', Op.eval_mapSimulates_of_some ψ he], fun o' ho' => ?_⟩
        cases Option.some.inj (hget'.symm.trans ho')
        exact (Op.boundedAccess_mapSimulates_iff ψ L o a.data).mpr (hb o hget)
    | jump k =>
      have hget' : (programMapSimulates ψ p)[a.pc]? = some (.jump k) := by
        simp [programMapSimulates, hget]
      exact ⟨by simpa [Next, step, hget'] using hn, fun _ ho => by simp [hget'] at ho⟩
    | branch c k =>
      have hget' : (programMapSimulates ψ p)[a.pc]? = some (.branch c k) := by
        simp [programMapSimulates, hget]
      exact ⟨by simpa [Next, step, hget'] using hn, fun _ ho => by simp [hget'] at ho⟩
    | halt _ | rand _ _ => simp at hn

/-- Lift `ExecutesBounded` along a basis simulation `ψ : B.Simulates B'`. -/
theorem ExecutesBounded.mapSimulates {B B' : Basis} (ψ : B.Simulates B') {r w L v n : ℕ}
    {p : Program B r} {s : State r} (h : ExecutesBounded w L p s v n) :
    ExecutesBounded w L (programMapSimulates ψ p) s v n := by
  obtain ⟨t, m, hr, hh, hn⟩ := h
  rcases hget : p[t.pc]? with _ | instr
  · simp [step, hget] at hh
  · cases instr with
    | halt _ =>
      exact ⟨t, m, hr.mapSimulates ψ, by simpa [step, programMapSimulates, hget] using hh, hn⟩
    | op o =>
      simp only [step, hget] at hh
      cases he : o.eval w t.data <;> simp [he] at hh
    | jump _ | branch _ _ | rand _ _ => simp [step, hget] at hh

private abbrev boundedFlatMachine (w L : ℕ) (B : Basis) (r : ℕ) :
    Cslib.Program.FlatMachine (boundedInstructionSet w L B r) where
  Instr := Instr B r
  op
    | .inl op => .op op
    | .inr (dst, src) => .rand dst src
  goto := .jump
  jumpIf := .branch
  Step p s t := NextBounded w L p ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  step_op := by
    intro p pc op x y hp h
    cases op with
    | inl op =>
      obtain ⟨hb, he⟩ := boundedInstructionSet_eval_eq_some.mp h
      exact ⟨step_op (s := ⟨pc, x⟩) hp he, fun o' ho' => by
        cases Option.some.inj (hp.symm.trans ho'); exact hb⟩
    | inr regs => cases h
  step_goto hp := ⟨step_jump hp, fun _ ho => by simp [hp] at ho⟩
  step_jumpIf_pos := by
    intro p pc target cond x hp h
    have h' : cond.Holds x := h
    exact ⟨by simpa only [Next, h', ↓reduceIte] using step_branch (w := w) (s := ⟨pc, x⟩) hp,
      fun _ ho => by simp [hp] at ho⟩
  step_jumpIf_neg := by
    intro p pc target cond x hp h
    have h' : ¬cond.Holds x := h
    exact ⟨by simpa only [Next, h', ↓reduceIte] using step_branch (w := w) (s := ⟨pc, x⟩) hp,
      fun _ ho => by simp [hp] at ho⟩

private theorem assemble_boundedFlatMachine {B : Basis} {r : ℕ} (w L : ℕ) (c : Code B r) (pc : ℕ) :
    Cslib.Program.Code.assemble (boundedFlatMachine w L B r) c pc = c.assemble pc := by
  induction c generalizing pc <;>
    simp_all [Code.assemble, Cslib.Program.Code.assemble, boundedFlatMachine, flatMachine]

private theorem ExecBoundedExact.runsBounded {B : Basis} {r w L pc n : ℕ} {c : Code B r}
    {p : Program B r} {x y : Data r} (hp : p.Contains pc (c.assemble pc))
    (h : ExecBoundedExact w L c x y n) :
    RunsBounded w L p ⟨pc, x⟩ ⟨pc + c.size, y⟩ n := by
  obtain ⟨pre, post, rfl, rfl⟩ := hp
  have run := Cslib.Program.Exec.runs (boundedFlatMachine w L B r) h pre post
  rw [assemble_boundedFlatMachine] at run
  exact run.map (r' := NextBounded w L (pre ++ c.assemble pre.length ++ post))
    (fun s : ℕ × Data r => (⟨s.1, s.2⟩ : State r)) fun _ _ hs => hs

/-! ## Section 3: Uniform flat `Program` compiler via static jump-offset table -/

/-- Maximum bit length `Nat.log 2 v + 1` of compile-time `.const` immediates in a flat program. -/
@[expose] def programMaxConstBits {B : Basis} {r : ℕ} : Program B r → ℕ
  | [] => 0
  | .op (.const _ v) :: rest => max (Nat.log 2 v + 1) (programMaxConstBits rest)
  | _ :: rest => programMaxConstBits rest

private theorem maxConstBits_le_programMaxConstBits {B : Basis} {r : ℕ} {p : Program B r}
    {pc : ℕ} {o : Op B r} (h : p[pc]? = some (.op o)) :
    maxConstBits (.op o) ≤ programMaxConstBits p := by
  induction p generalizing pc with
  | nil => simp at h
  | cons hd tl ih =>
    cases pc with
    | zero =>
      cases Option.some.inj h
      cases o <;> simp [maxConstBits, programMaxConstBits]
    | succ k =>
      have htl := ih h
      cases hd with
      | op o' => cases o' <;> simp only [programMaxConstBits] <;> omega
      | _ => exact htl

/-- Canonical output register holding `min v (2 ^ w₂ - 1)` when `compileProgram` halts. -/
abbrev flatOutReg (r C : ℕ) : Fin (multiRegs r (3 * C)) :=
  multiScratch r (3 * C) ⟨5, by grind⟩

/-- Canonical `3 * C`-limb output bank holding the full logical output `v` when `compileProgram`
halts. -/
abbrev flatOutLimbs (r C : ℕ) : List (Fin (multiRegs r (3 * C))) :=
  List.ofFn fun k : Fin (3 * C) => multiScratch r (3 * C) ⟨9 + k.val, by grind⟩

private theorem contains_prepend {B : Basis} {r base : ℕ} {p q : Program B r} (pre : Program B r)
    (h : p.Contains base q) : (pre ++ p).Contains (pre.length + base) q := by
  obtain ⟨l, post, rfl, rfl⟩ := h
  exact ⟨pre ++ l, post, by simp [List.append_assoc], by simp⟩

/-- Compiled target instruction count of one source flat instruction. Note that the `.op` and
`.branch` arms reference `(compileOpMulti ...).size` and `(compileCondMulti ...).size`, whose
underlying multi-word and bit-stream subroutines are kept opaque in their defining modules. -/
@[expose] def flatBlockLen (isExact : Bool) (C : ℕ) {r : ℕ} : Instr (wordBasis isExact) r → ℕ
  | .op o => (compileOpMulti isExact C o).size
  | .jump _ => 1
  | .branch c _ => (compileCondMulti r (3 * C) c).size + 1
  | .halt _ => 3 * C + 2
  | .rand _ _ => 1

/-- Target instruction index where compiled source block `k` starts in `compileProgram`. -/
@[expose] def flatOffset (isExact : Bool) (C : ℕ) {r : ℕ} (p : Program (wordBasis isExact) r)
    (k : ℕ) : ℕ :=
  ((p.take k).map (flatBlockLen isExact C)).sum

private def flatBlock (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ) (haltPc pos : ℕ) :
    Instr (wordBasis isExact) r → Program .exact (multiRegs r (3 * C))
  | .op o => (compileOpMulti isExact C o).assemble pos
  | .jump t => [.jump (off t)]
  | .branch c t =>
    (compileCondMulti r (3 * C) c).assemble pos ++
      [.branch (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C))) (off t)]
  | .halt out => (copyToScratch r (3 * C) out 9 (by omega)).assemble pos ++ [.jump haltPc]
  | .rand _ _ => [.rand ⟨0, by wram_omega⟩ ⟨0, by wram_omega⟩]

private theorem flatBlock_length (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ)
    (haltPc pos : ℕ) (instr : Instr (wordBasis isExact) r) :
    (flatBlock isExact C off haltPc pos instr).length = flatBlockLen isExact C instr := by
  cases instr <;> simp [flatBlock, flatBlockLen]

private def assembleFlatBlocks (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ) (haltPc : ℕ) :
    ℕ → Program (wordBasis isExact) r → Program .exact (multiRegs r (3 * C))
  | _, [] => []
  | pos, i :: rest =>
    flatBlock isExact C off haltPc pos i ++
      assembleFlatBlocks isExact C off haltPc (pos + flatBlockLen isExact C i) rest

private theorem assembleFlatBlocks_length (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ)
    (haltPc pos : ℕ) (q : Program (wordBasis isExact) r) :
    (assembleFlatBlocks isExact C off haltPc pos q).length =
      (q.map (flatBlockLen isExact C)).sum := by
  induction q generalizing pos with
  | nil => rfl
  | cons i rest ih => simp [assembleFlatBlocks, flatBlock_length, ih]

private theorem assembleFlatBlocks_contains (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ)
    (haltPc pos k : ℕ) {q : Program (wordBasis isExact) r} {instr : Instr (wordBasis isExact) r}
    (hk : q[k]? = some instr) :
    (assembleFlatBlocks isExact C off haltPc pos q).Contains
      ((q.take k).map (flatBlockLen isExact C)).sum
      (flatBlock isExact C off haltPc (pos + ((q.take k).map (flatBlockLen isExact C)).sum)
        instr) := by
  induction q generalizing pos k with
  | nil => simp at hk
  | cons i rest ih =>
    cases k with
    | zero =>
      cases Option.some.inj hk
      simpa [assembleFlatBlocks] using (Program.Contains.self _).append_left
    | succ k =>
      have hsub := ih (pos + flatBlockLen isExact C i) k (by simpa using hk)
      have hlen := flatBlock_length isExact C off haltPc pos i
      simpa [assembleFlatBlocks, hlen, Nat.add_assoc] using
        contains_prepend (flatBlock isExact C off haltPc pos i) hsub

private def flatHaltEpilogue (r d : ℕ) : Code .exact (multiRegs r d) :=
  (assembleLimbsCode d).rename (scratchEmbed r d (d + 9) (by omega))

private structure FlatEpiloguePost (r C w₂ : ℕ) (out : Fin r) (src : Data r)
    (u y : Data (multiRegs r (3 * C))) : Prop where
  exec : ExecWithin w₂ (flatHaltEpilogue r (3 * C)) u y (9 * (3 * C) + 15)
  out_eq : y.regs (flatOutReg r C) = min (src.regs out) (2 ^ w₂ - 1)
  bdd : Bounded (radix w₂) y (flatOutLimbs r C)
  val : value (radix w₂) y (flatOutLimbs r C) = src.regs out
  mem : y.mem = u.mem

private theorem flatHaltEpilogue_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (out : Fin r)
    {src : Data r} {x u : Data (multiRegs r (3 * C))} (hrel : MultiRel r (3 * C) base S w₁ w₂ src x)
    (hmap_u : (List.ofFn (scratchSlice r (3 * C) 9 (3 * C) (by omega))).map u.regs =
      (multiLimbList r (3 * C) out).map x.regs) :
    ∃ y, FlatEpiloguePost r C w₂ out src u y := by
  let d := 3 * C
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  let emb := scratchEmbed r d (d + 9) hmA
  have hemb := scratchEmbed_injective r d (d + 9) hmA
  have hmap : (assembleIn d).map (u.comap emb).regs = (multiLimbList r d out).map x.regs :=
    (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) u).trans hmap_u
  obtain ⟨z, hz, _, _, hrestA⟩ := assembleLimbsCode_exec hw₂ (u.comap emb)
    (bounded_of_map_eq hmap (hrel.limbs_bounded out))
  obtain ⟨hzout, hzm, hzpres⟩ := hrestA
  have hmap_y : (flatOutLimbs r C).map (z.extend emb u).regs =
      (multiLimbList r d out).map x.regs := by
    refine (List.ext_getElem (by simp [flatOutLimbs, assembleIn, registers, d])
      fun k hk _ => ?_).trans hmap
    have hk' : k < d := by simpa [flatOutLimbs] using hk
    simp only [flatOutLimbs, assembleIn, registers, List.getElem_map, List.getElem_ofFn,
      Data.comap_regs]
    grind [hzpres ⟨9 + k, by omega⟩ (List.mem_ofFn.mpr ⟨⟨k, hk'⟩, rfl⟩)]
  have hval : value (radix w₂) (u.comap emb) (assembleIn d) = src.regs out :=
    (congrArg (Nat.ofDigits (radix w₂)) hmap).trans (hrel.reg_eq out)
  exact ⟨z.extend emb u, hz.rename hemb, by grind,
    bounded_of_map_eq hmap_y (hrel.limbs_bounded out),
    (congrArg (Nat.ofDigits (radix w₂)) hmap_y).trans (hrel.reg_eq out), hzm⟩

/-- Compile a flat Word-RAM program over `wordBasis isExact` into a flat `Basis.exact` program
over `multiRegs r (3 * C)` via a static jump-offset table so per-step dilation is independent of
`p.length`. Runs uniformly for every `2 ≤ w₂` and `w₁ ≤ C * w₂` (reading `w₂` via
`Op.exactWidth`). -/
def compileProgram (isExact : Bool) (C : ℕ) {r : ℕ} (p : Program (wordBasis isExact) r) :
    Program .exact (multiRegs r (3 * C)) :=
  let haltPc := flatOffset isExact C p p.length
  assembleFlatBlocks isExact C (flatOffset isExact C p) haltPc 0 p ++
    (flatHaltEpilogue r (3 * C)).assemble haltPc ++ [.halt (flatOutReg r C)]

/-- Source entry PC `0` always maps to target instruction index `0`. -/
@[simp] theorem flatOffset_zero (isExact : Bool) (C : ℕ) {r : ℕ}
    (p : Program (wordBasis isExact) r) : flatOffset isExact C p 0 = 0 := rfl

/-- Successor recurrence advancing `flatOffset` across source instruction `p[k]? = some instr`. -/
theorem flatOffset_succ (isExact : Bool) (C : ℕ) {r : ℕ}
    {p : Program (wordBasis isExact) r} {k : ℕ} {instr : Instr (wordBasis isExact) r}
    (hk : p[k]? = some instr) :
    flatOffset isExact C p (k + 1) = flatOffset isExact C p k + flatBlockLen isExact C instr := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  simp [flatOffset, List.take_succ_eq_append_getElem hlt, hget]

private structure FlatSimPost {isExact : Bool} (C r base S w₁ w₂ : ℕ)
    (p : Program (wordBasis isExact) r) (a b : State r) (ta : Data (multiRegs r (3 * C)))
    (B : ℕ) (tb : Data (multiRegs r (3 * C))) (m : ℕ) : Prop where
  le : m ≤ B
  runs : RunsBounded w₂ (base + packedWords S w₁ w₂) (compileProgram isExact C p)
    ⟨flatOffset isExact C p a.pc, ta⟩ ⟨flatOffset isExact C p b.pc, tb⟩ m
  rel : MultiRel r (3 * C) base S w₁ w₂ b.data tb
  mem_below : ∀ addr < base, tb.mem addr = ta.mem addr

/-- Frontier-bounded simulation of `compileProgram`: every halting source run accessing addresses
`< S` in `n` instructions compiles to a halting target run accessing addresses
`< base + packedWords S w₁ w₂` in at most `multiStepFactor C (programMaxConstBits p) * n + 30 * C +
  18`
instructions (independent of `p.length`, `S`, `w₁`, and `w₂`). The halting state stores the full
logical output `v` across `flatOutLimbs r C` and emits scalar `min v (2 ^ w₂ - 1)`. -/
theorem compileProgram_executesBounded {isExact : Bool} {C r base S w₁ w₂ v n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {p : Program (wordBasis isExact) r} {s₀ : State r} {tgt₀ : Data (multiRegs r (3 * C))}
    (hrel₀ : MultiRel r (3 * C) base S w₁ w₂ s₀.data tgt₀)
    (h : ExecutesBounded w₁ S p s₀ v n) :
    let d := 3 * C
    let L := base + packedWords S w₁ w₂
    let cp := compileProgram isExact C p
    ∃ tFin m, m + 1 ≤ multiStepFactor C (programMaxConstBits p) * n + 10 * d + 18 ∧
      RunsBounded w₂ L cp ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ tFin m ∧
      step w₂ cp tFin = .halt (min v (2 ^ w₂ - 1)) ∧
      ExecutesBounded w₂ L cp ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ (min v (2 ^ w₂ - 1)) (m + 1) ∧
      Bounded (radix w₂) tFin.data (flatOutLimbs r C) ∧
      value (radix w₂) tFin.data (flatOutLimbs r C) = v ∧
      ∀ addr < base, tFin.data.mem addr = tgt₀.mem addr := by
  intro d L cp
  let K := multiStepFactor C (programMaxConstBits p)
  let off := flatOffset isExact C p
  let haltPc := off p.length
  let pre := assembleFlatBlocks isExact C off haltPc 0 p
  let ep := (flatHaltEpilogue r d).assemble haltPc
  have hblk {k instr} (hk : p[k]? = some instr) :
      cp.Contains (off k) (flatBlock isExact C off haltPc (off k) instr) :=
    let ⟨l, post, hcat, hlen⟩ := assembleFlatBlocks_contains isExact C off haltPc 0 k hk
    ⟨l, post ++ ep ++ [.halt (flatOutReg r C)], by
      rw [show cp = pre ++ ep ++ [.halt (flatOutReg r C)] from rfl, show pre = _ from hcat]
      simp only [List.append_assoc, off, flatOffset, Nat.zero_add], hlen⟩
  have hstep {a b : State r} {ta} (hra : MultiRel r d base S w₁ w₂ a.data ta)
      (hs : NextBounded w₁ S p a b) : ∃ tb m, FlatSimPost C r base S w₁ w₂ p a b ta K tb m := by
    obtain ⟨hn, hb⟩ := hs
    rcases hk : p[a.pc]? with _ | instr
    · simp [Next, step, hk] at hn
    · have hc := hblk hk
      simp only [Next, step, hk] at hn
      cases instr with
      | op o =>
        cases he : o.eval w₁ a.data with
        | none => simp [he] at hn
        | some yd =>
          cases (show Outcome.next ⟨a.pc + 1, yd⟩ = .next b by simpa [he] using hn)
          obtain ⟨tb, ⟨m, hm, hex⟩, hrb, hmem⟩ := compileOpMulti_execBounded hw₂ hC hfit
            (maxConstBits_le_programMaxConstBits hk) hra (hb o hk) he
          exact ⟨tb, m, hm, by simpa [off, flatOffset_succ isExact C hk, flatBlockLen] using
            ExecBoundedExact.runsBounded (by simpa [flatBlock] using hc) hex, hrb, hmem⟩
      | jump t =>
        cases hn
        exact ⟨ta, 1, by dsimp only [K]; wram_omega, .single ⟨step_jump hc.head, fun _ ho => by
          cases hc.head.symm.trans ho⟩, hra, fun _ _ => rfl⟩
      | branch cond t =>
        cases hn
        obtain ⟨tu, ⟨m, hm, hex⟩, hru, hrest⟩ :=
          compileCondMulti_execBounded (L := L) (by omega) cond hra
        obtain ⟨hmu, h1, _, hiff⟩ := hrest
        have hbr : cp[off a.pc + (compileCondMulti r d cond).size]? =
            some (.branch (.eq (multiCondReg r d) (multiOneReg r d)) (off t)) := by
          simpa [Code.length_assemble] using hc.append_right.head
        have hsb := step_branch (w := w₂) (s := ⟨_, tu⟩) hbr
        have hpc : (if cond.Holds a.data then off t
            else off a.pc + (compileCondMulti r d cond).size + 1) =
            off (if cond.Holds a.data then t else a.pc + 1) := by
          split_ifs <;> simp [d, off, flatOffset_succ isExact C hk, flatBlockLen, Nat.add_assoc]
        simp only [show Cond.Holds (.eq (multiCondReg r d) (multiOneReg r d)) tu ↔
          cond.Holds a.data by simp [Cond.Holds, h1, hiff], hpc] at hsb
        exact ⟨tu, m + 1, by dsimp only [K, d]; wram_omega,
          (ExecBoundedExact.runsBounded hc.append_left hex).trans
            (.single ⟨hsb, fun _ ho => by cases hbr.symm.trans ho⟩),
          hru, fun addr _ => congrFun hmu addr⟩
      | halt _ | rand _ _ => simp at hn
  obtain ⟨sFin, steps, hruns, hhalt, rfl⟩ := h
  have hgo {k} {a b : State r} {ta} (hr : RunsBounded w₁ S p a b k)
      (hra : MultiRel r d base S w₁ w₂ a.data ta) :
      ∃ tb m, FlatSimPost C r base S w₁ w₂ p a b ta (K * k) tb m := by
    induction hr generalizing ta with
    | refl => exact ⟨ta, 0, Nat.zero_le _, .refl _, hra, fun _ _ => rfl⟩
    | @tail _ _ _ _ hlast ih =>
      obtain ⟨tm, m₁, hp₁⟩ := ih hra
      obtain ⟨tb, m₂, hp₂⟩ := hstep hp₁.rel hlast
      exact ⟨tb, m₁ + m₂, (Nat.add_le_add hp₁.le hp₂.le).trans_eq (Nat.mul_succ K _).symm,
        hp₁.runs.trans hp₂.runs, hp₂.rel,
        fun addr ha => (hp₂.mem_below addr ha).trans (hp₁.mem_below addr ha)⟩
  obtain ⟨tMid, m₀, hp₀⟩ := hgo hruns hrel₀
  obtain ⟨out, hkh, rfl⟩ : ∃ out, p[sFin.pc]? = some (.halt out) ∧ sFin.data.regs out = v :=
    match hkh : p[sFin.pc]? with
    | none => by simp [step, hkh] at hhalt
    | some (.op o) => by cases he : o.eval w₁ sFin.data <;> simp [step, hkh, he] at hhalt
    | some (.halt out) => ⟨out, rfl, by simpa [step, hkh] using hhalt⟩
    | some (.jump _) | some (.branch _ _) | some (.rand _ _) => by simp [step, hkh] at hhalt
  obtain ⟨t1, ⟨m₁, hm₁, hex₁⟩, hm₁m, hmap₁, _⟩ :=
    copyToScratch_exec (w₂ := w₂) (L := L) (by omega : 9 + d ≤ _) out tMid
  have hjp : cp[off sFin.pc + (copyToScratch r d out 9 (by omega)).size]? =
      some (.jump haltPc) := by simpa [Code.length_assemble] using (hblk hkh).append_right.head
  obtain ⟨yFin, hpe⟩ := flatHaltEpilogue_exec hw₂ out hp₀.rel hmap₁
  obtain ⟨m₃, hm₃, hex₃⟩ := ExecBounded.of_execWithin_regOnly (L := L)
    (isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode d)) hpe.exec
  have hbl : pre.length = haltPc := by
    simpa [pre, haltPc, off, flatOffset] using assembleFlatBlocks_length isExact C off haltPc 0 p
  have hepi : cp.Contains haltPc ep := by
    simpa [cp, compileProgram, pre, ep, hbl, List.append_assoc] using
      contains_prepend pre (Program.Contains.self _).append_left
  have hhg : cp[haltPc + (flatHaltEpilogue r d).size]? = some (.halt (flatOutReg r C)) := by
    rw [show cp = pre ++ ep ++ [.halt (flatOutReg r C)] from rfl, ← hbl]
    simp [ep, Code.length_assemble]
  have hrun := hp₀.runs.trans <| (ExecBoundedExact.runsBounded (hblk hkh).append_left hex₁).trans <|
    (Relation.RelatesInSteps.single ⟨step_jump hjp, fun _ ho => by cases hjp.symm.trans ho⟩).trans
      (ExecBoundedExact.runsBounded hepi hex₃)
  have hsh : step w₂ cp ⟨haltPc + (flatHaltEpilogue r d).size, yFin⟩ =
      .halt (min (sFin.data.regs out) (2 ^ w₂ - 1)) := by simp only [step, hhg, hpe.out_eq]
  exact ⟨⟨_, yFin⟩, m₀ + (m₁ + (1 + m₃)), by wram_omega [hp₀.le, Nat.mul_add_one K steps],
    hrun, hsh, ⟨_, _, hrun, hsh, rfl⟩,
    hpe.bdd, hpe.val, fun a ha => (congrFun (hpe.mem.trans hm₁m) a).trans (hp₀.mem_below a ha)⟩

/-- Single-word scalar output corollary of `compileProgram_executesBounded`: whenever the source
halting value satisfies `v < 2 ^ w₂`, `compileProgram` halts with `v` verbatim while accessing only
addresses `< base + packedWords S w₁ w₂`. -/
theorem compileProgram_executesBounded_of_lt {isExact : Bool} {C r base S w₁ w₂ v n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hv : v < 2 ^ w₂) {p : Program (wordBasis isExact) r} {s₀ : State r}
    {tgt₀ : Data (multiRegs r (3 * C))} (hrel₀ : MultiRel r (3 * C) base S w₁ w₂ s₀.data tgt₀)
    (h : ExecutesBounded w₁ S p s₀ v n) :
    ∃ m ≤ multiStepFactor C (programMaxConstBits p) * n + 30 * C + 18,
      ExecutesBounded w₂ (base + packedWords S w₁ w₂) (compileProgram isExact C p)
        ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ v m := by
  obtain ⟨_, m, hm, _, hrest⟩ := compileProgram_executesBounded hw₂ hC hfit hrel₀ h
  obtain ⟨_, hex, _⟩ := hrest
  exact ⟨m + 1, by omega, by rwa [Nat.min_eq_left (by omega)] at hex⟩

/-! ## Section 4: Startup wrappers and input/output helpers -/

private theorem packedMem_congr_src {base S w₁ w₂ : ℕ} {src₁ src₂ mem : ℕ → ℕ}
    (h : PackedMem base S w₁ w₂ src₁ mem) (heq : ∀ i < S, src₁ i = src₂ i) :
    PackedMem base S w₁ w₂ src₂ mem :=
  ⟨fun i hi => (h.read_eq i hi).trans (heq i hi), h.mem_lt, h.trailing⟩

private theorem multiRel_of_limbs {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x y : Data (multiRegs r d)}
    (hyb : y.Bounded w₂) (hsrc : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hbase : y.regs (multiBaseReg r d) = base) (hwidth : y.regs (multiWidthReg r d) = w₁)
    (hlo : ∀ k : Fin (multiRegs r d), k.val < r * d → y.regs k = x.regs k)
    (hbd : ∀ i : Fin r, Bounded (radix w₂) x (multiLimbList r d i))
    (hval : ∀ i : Fin r, value (radix w₂) x (multiLimbList r d i) = src.regs i)
    (hpack : PackedMem base S w₁ w₂ src.mem y.mem) :
    MultiRel r d base S w₁ w₂ src y where
  tgt_bounded := hyb
  src_regs_lt := hsrc
  base_eq := hbase
  width_eq := hwidth
  limbs_bounded i a ha := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    rw [hlo _ (multiLimb_lt r d i k)]
    exact hbd i _ ha
  reg_eq i := (value_congr fun a ha => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hlo _ (multiLimb_lt r d i k)).trans (hval i)
  packed := hpack

/-- Compose a 2-register width initializer `initW` (writing `w₁` into register `0` using scratch
register `1`) in front of `compileCode isExact C c`, eliminating the runtime `w₁` startup register
(the caller still supplies `base` in `multiBaseReg`). -/
def compileWithWidthRule (isExact : Bool) (C : ℕ) {r : ℕ} (initW : Code .exact 2)
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  let emb : Fin 2 → Fin (bidirRegs r C)
    | 0 => Fin.castAdd r (multiWidthReg r (3 * C))
    | 1 => Fin.castAdd r (multiScratch r (3 * C) ⟨0, by grind⟩)
  .seq (initW.rename emb) (compileCode isExact C c)

/-- Simulation of `compileWithWidthRule` for any register-only width initializer writing `w₁`. -/
theorem compileWithWidthRule_execBounded {isExact : Bool} {C r base S w₁ w₂ T_init n : ℕ}
    {initW : Code .exact 2} (hreg : IsRegOnlyCode initW) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hinit : ∀ x : Data 2, x.Bounded w₂ →
      ∃ y, ExecWithin w₂ initW x y T_init ∧ y.regs 0 = w₁)
    (hbase : tgt.regs (Fin.castAdd r (multiBaseReg r (3 * C))) = base)
    (hsrc_lt : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hlimb_b : ∀ i : Fin r,
      Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i))
    (hlimb_v : ∀ i : Fin r,
      value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i) =
      src.regs i)
    (hpack : PackedMem base S w₁ w₂ src.mem tgt.mem)
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := T_init + if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileWithWidthRule isExact C initW c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr := by
  have hne : Fin.castAdd r (multiWidthReg r (3 * C)) ≠
      Fin.castAdd r (multiScratch r (3 * C) ⟨0, by grind⟩) := by grind
  obtain ⟨u, h1, hub, hrest⟩ := runWidthRule_execBounded
    (L := base + packedWords S w₁ w₂) hne hreg hinit htb
  obtain ⟨hzm, hu0, hout⟩ := hrest
  have hnot (j : Fin (multiRegs r (3 * C)))
      (hj : j.val ≠ r * (3 * C) + 1 ∧ j.val ≠ r * (3 * C) + 4) :
      u.regs (Fin.castAdd r j) = tgt.regs (Fin.castAdd r j) :=
    hout (Fin.castAdd r j) (by grind) (by grind)
  have hrel := multiRel_of_limbs (x := tgt.comap (Fin.castAdd r)) (hub.comap (Fin.castAdd r))
    hsrc_lt ((hnot _ (by simp)).trans hbase) hu0
    (fun k hk => hnot k (by omega)) hlimb_b hlimb_v (by simpa [hzm] using hpack)
  obtain ⟨y, hy, hyb, hry, hym⟩ := compileCode_execBounded hw₂ hC hfit hub hrel h
  exact ⟨y, h1.seq hy, hyb, hry, fun a ha => (hym a ha).trans (congrFun hzm a)⟩

/-- Width-initializing wrapper baking a fixed logical width `w₁` into target code (the caller still
supplies `base` in `multiBaseReg`). -/
def compileBakeWidthCode (isExact : Bool) (C w₁ : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r C) :=
  compileWithWidthRule isExact C (loadWordConstCode 0 1 w₁) c

/-- Simulation of `compileBakeWidthCode` for any fixed logical width `w₁` fitting in `w₂` bits. -/
theorem compileBakeWidthCode_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hbase : tgt.regs (Fin.castAdd r (multiBaseReg r (3 * C))) = base)
    (hsrc_lt : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hlimb_b : ∀ i : Fin r,
      Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i))
    (hlimb_v : ∀ i : Fin r,
      value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i) =
      src.regs i)
    (hpack : PackedMem base S w₁ w₂ src.mem tgt.mem)
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := 3 * (Nat.log 2 w₁ + 1) +
      if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileBakeWidthCode isExact C w₁ c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileWithWidthRule_execBounded (loadWordConstCode_isRegOnlyCode 0 1 w₁) hw₂ hC hfit htb
    (fun x _ => let ⟨y, hy, hy0, _, _⟩ := loadWordConstCode_exec (by decide) w₁ hw₁_fit x
      ⟨y, hy, hy0⟩) hbase hsrc_lt hlimb_b hlimb_v hpack h

/-- Width-initializing doubling wrapper setting `w₁ = 2 * w₂` on target width `w₂` (`C = 2`,
valid for all `3 ≤ w₂`; the caller still supplies `base` in `multiBaseReg`). -/
def compileDoubleCode (isExact : Bool) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r 2) :=
  compileWithWidthRule isExact 2 doubleWidthInit c

/-- Simulation of `compileDoubleCode` (`w₁ = 2 * w₂`, valid for all `3 ≤ w₂`). -/
theorem compileDoubleCode_execBounded {isExact : Bool} {r base S w₂ n : ℕ}
    (hw₂ : 3 ≤ w₂) (hfit : base + packedWords S (2 * w₂) w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r 2)}
    (htb : tgt.Bounded w₂)
    (hbase : tgt.regs (Fin.castAdd r (multiBaseReg r 6)) = base)
    (hsrc_lt : ∀ i : Fin r, Fits (2 * w₂) (src.regs i))
    (hlimb_b : ∀ i : Fin r, Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r 6 i))
    (hlimb_v : ∀ i : Fin r, value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r 6 i) =
      src.regs i)
    (hpack : PackedMem base S (2 * w₂) w₂ src.mem tgt.mem)
    (h : ExecBoundedExact (2 * w₂) S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S (2 * w₂) w₂) (compileDoubleCode isExact c) tgt y
        (multiStepFactor 2 (maxConstBits c) * n + 4) ∧
      y.Bounded w₂ ∧ MultiRel r 6 base S (2 * w₂) w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr := by
  obtain ⟨y, hy, hyb, hry, hym⟩ := compileWithWidthRule_execBounded (C := 2) (w₁ := 2 * w₂)
    doubleWidthInit_isRegOnlyCode (by omega) le_rfl hfit htb
    (fun x _ => let ⟨y, hy, _, hy0⟩ := doubleWidthInit_exec hw₂ x; ⟨y, hy, hy0⟩)
    hbase hsrc_lt hlimb_b hlimb_v hpack h
  rw [ite_eq_right (show ¬(2 * w₂ ≤ w₂) by omega)] at hy
  exact ⟨y, hy.mono (by omega), hyb, hry, hym⟩

/-- Width-initializing halving wrapper setting `w₁ = w₂ / 2` directly on the single-register layout
(`singleRegs r`, valid for all `2 ≤ w₂`; the caller still supplies `base` in `singleBaseReg`). -/
def compileHalveCode (isExact : Bool) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (singleRegs r) :=
  .seq (.op (.exactWidth (singleWidthReg r))) <|
  .seq (.op (.const (singleScratch r 0) 2)) <|
  .seq (.op (.exactBin .div (singleWidthReg r) (singleWidthReg r) (singleScratch r 0))) <|
  compileCodeSingle isExact c

/-- Simulation of `compileHalveCode` (`w₁ = w₂ / 2`, fast single-register path, `2 ≤ w₂`). -/
theorem compileHalveCode_execBounded {isExact : Bool} {r base S w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hfit : base + packedWords S (w₂ / 2) w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (singleRegs r)}
    (htb : tgt.Bounded w₂) (hbase : tgt.regs (singleBaseReg r) = base)
    (hsrc_lt : ∀ i : Fin r, Fits (w₂ / 2) (src.regs i))
    (hregs : ∀ i : Fin r, tgt.regs (singleReg r i) = src.regs i)
    (hpack : PackedMem base S (w₂ / 2) w₂ src.mem tgt.mem)
    (h : ExecBoundedExact (w₂ / 2) S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S (w₂ / 2) w₂) (compileHalveCode isExact c) tgt y
        (singleStepFactor * n + 3) ∧
      SingleRel r base S (w₂ / 2) w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S (w₂ / 2) w₂
  let t1 := tgt.set (singleWidthReg r) w₂
  let t2 := t1.set (singleScratch r 0) 2
  let t3 := t2.set (singleWidthReg r) (w₂ / 2)
  have h1 : ExecBounded (B := .exact) w₂ L (.op (.exactWidth (singleWidthReg r))) tgt t1 1 :=
    ExecBounded.alu rfl (fits_self w₂)
  have h2 : ExecBounded (B := .exact) w₂ L (.op (.const (singleScratch r 0) 2)) t1 t2 1 :=
    ExecBounded.const (lt_of_lt_of_le (by decide : 2 <
      2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw₂))
  have h3 : ExecBounded (B := .exact) w₂ L
      (.op (.exactBin .div (singleWidthReg r) (singleWidthReg r) (singleScratch r 0))) t2 t3 1 :=
    exactBinBounded (by simp [t2, t1, BinOp.evalExact]) ((fits_self w₂).of_le (Nat.div_le_self _ _))
  have hrel : SingleRel r base S (w₂ / 2) w₂ src t3 :=
    ⟨(h1.seq (h2.seq h3)).bounded htb, hsrc_lt, by grind, by grind,
      fun i => by grind [hregs i], hpack⟩
  obtain ⟨y, hy, hry, hym⟩ :=
    compileCodeSingle_execBounded (by omega) (Nat.div_le_self _ _) hfit hrel h
  exact ⟨y, (h1.seq (h2.seq (h3.seq hy))).mono (by omega), hry, hym⟩

/-- Standalone packed-input wrapper setting `base = 1` with zero input scan (preserving sublinear
time and leaving `mem 0`, typically the input length `n`, untouched; the caller still supplies `w₁`
in `multiWidthReg`). -/
def standalonePackedCode (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r C) :=
  .seq (.op (.const (Fin.castAdd r (multiBaseReg r (3 * C))) 1)) (compileCode isExact C c)

/-- Simulation of `standalonePackedCode` starting at `base = 1` with no startup memory scan,
preserving `mem 0`. -/
theorem standalonePackedCode_execBounded {isExact : Bool} {C r S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : 1 + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hw : tgt.regs (Fin.castAdd r (multiWidthReg r (3 * C))) = w₁)
    (hsrc_lt : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hlimb_b : ∀ i : Fin r,
      Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i))
    (hlimb_v : ∀ i : Fin r,
      value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i) =
      src.regs i)
    (hpack : PackedMem 1 S w₁ w₂ src.mem tgt.mem)
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := 1 + if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (1 + packedWords S w₁ w₂) (standalonePackedCode isExact C c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) 1 S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      y.mem 0 = tgt.mem 0 := by
  let t1 := tgt.set (Fin.castAdd r (multiBaseReg r (3 * C))) 1
  have h1 : ExecBounded (B := .exact) w₂ (1 + packedWords S w₁ w₂)
      (.op (.const (Fin.castAdd r (multiBaseReg r (3 * C))) 1)) tgt t1 1 :=
    ExecBounded.const (fits_one (by omega))
  have ht1b := h1.bounded htb
  have hrel := multiRel_of_limbs (x := tgt.comap (Fin.castAdd r)) (ht1b.comap (Fin.castAdd r))
    hsrc_lt (by grind) (by grind) (fun _ _ => by grind) hlimb_b hlimb_v hpack
  obtain ⟨y, hy, hyb, hry, hym⟩ := compileCode_execBounded hw₂ hC hfit ht1b hrel h
  exact ⟨y, h1.seq hy, hyb, hry, hym 0 Nat.zero_lt_one⟩

/-- Extract logical register `out` from the multi-limb layout into `flatOutReg r C`, yielding
`min (src.regs out) (2 ^ w₂ - 1)` (which equals `src.regs out` whenever `src.regs out < 2 ^ w₂`). -/
def extractOutputCode (r C : ℕ) (out : Fin r) : Code .exact (multiRegs r (3 * C)) :=
  .seq (copyToScratch r (3 * C) out 9 (by omega)) (flatHaltEpilogue r (3 * C))

/-- `extractOutputCode` executes using only register instructions (no memory accesses). -/
theorem extractOutputCode_isRegOnlyCode (r C : ℕ) (out : Fin r) :
    IsRegOnlyCode (extractOutputCode r C out) :=
  ⟨copyToScratch_isRegOnlyCode r (3 * C) out 9 (by omega),
    isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode (3 * C))⟩

/-- `extractOutputCode` executes in `30 * C + 16` instructions, preserves memory verbatim, and
writes `min (src.regs out) (2 ^ w₂ - 1)` into `flatOutReg r C`. -/
theorem extractOutputCode_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (out : Fin r)
    {src : Data r} {x : Data (multiRegs r (3 * C))} (hrel : MultiRel r (3 * C) base S w₁ w₂ src x) :
    ∃ y, ExecWithin w₂ (extractOutputCode r C out) x y (30 * C + 16) ∧
      y.regs (flatOutReg r C) = min (src.regs out) (2 ^ w₂ - 1) ∧ y.mem = x.mem := by
  obtain ⟨u, hu, hum, huout, _⟩ :=
    copyToScratch_exec (w₂ := w₂) (L := 0) (by omega : 9 + 3 * C ≤ _) out x
  obtain ⟨y, hpe⟩ := flatHaltEpilogue_exec hw₂ out hrel huout
  exact ⟨y, (hu.toExecWithin.seq hpe.exec).mono (by omega), hpe.out_eq, hpe.mem.trans hum⟩

/-- Register count of the linear-time input packer `packInputCode C`. -/
abbrev packRegs (C : ℕ) : ℕ := 14 + 3 * C + 5

/-- Source array base register (`srcBase`) for `packInputCode C`. -/
abbrev packSrcBaseReg (C : ℕ) : Fin (packRegs C) := ⟨14 + 3 * C, by grind⟩
/-- Destination packed-region base register (`dstBase`) for `packInputCode C`. -/
abbrev packDstBaseReg (C : ℕ) : Fin (packRegs C) := ⟨15 + 3 * C, by grind⟩
/-- Logical word-width register (`w₁`) for `packInputCode C`. -/
abbrev packWidthReg (C : ℕ) : Fin (packRegs C) := ⟨16 + 3 * C, by grind⟩
/-- Input element-count register (`n`) for `packInputCode C`. -/
abbrev packCountReg (C : ℕ) : Fin (packRegs C) := ⟨17 + 3 * C, by grind⟩

private abbrev packIdxReg (C : ℕ) : Fin (packRegs C) := ⟨18 + 3 * C, by grind⟩

private def packSplitMap (C : ℕ) (k : Fin (3 * C + 5)) : Fin (packRegs C) :=
  if hk : k.val < 5 then ⟨k.val, by grind⟩ else ⟨14 + (k.val - 5), by grind⟩

private theorem packSplitMap_injective (C : ℕ) : Function.Injective (packSplitMap C) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold packSplitMap at hv
  split_ifs at hv <;> exact Fin.ext (by grind)

private def packInputBody (C : ℕ) : Code .exact (packRegs C) :=
  let d := 3 * C
  .seq (.op (.exactBin .add ⟨0, by grind⟩ (packSrcBaseReg C) (packIdxReg C))) <|
  .seq (.op (.load ⟨4, by grind⟩ ⟨0, by grind⟩)) <|
  .seq ((splitWordCode d).rename (packSplitMap C)) <|
  .seq (.op (.copy ⟨0, by grind⟩ (packDstBaseReg C))) <|
  .seq (.op (.copy ⟨1, by grind⟩ (packIdxReg C))) <|
  .seq (.op (.copy ⟨10, by grind⟩ (packWidthReg C))) <|
  .seq ((writeWordLimbsCode d).rename (Fin.castAdd 5)) <|
  .seq (.op (.const ⟨0, by grind⟩ 1)) <|
  .op (.exactBin .add (packIdxReg C) (packIdxReg C) ⟨0, by grind⟩)

/-- Linear-time packer reading `n` ordinary word-by-word entries starting at `packSrcBaseReg C`
(each fitting in `w₁` bits, and in `w₂` bits via state boundedness) and writing them into the
disjoint, zero-initialized packed bit-stream region starting at `packDstBaseReg C`. -/
def packInputCode (C : ℕ) : Code .exact (packRegs C) :=
  .seq (.op (.const (packIdxReg C) 0)) <|
  .loop (.lt (packIdxReg C) (packCountReg C)) (packInputBody C)

private structure PackInputInv (C srcBase dstBase w₁ w₂ n : ℕ) (x : Data (packRegs C)) (i : ℕ)
    (z : Data (packRegs C)) : Prop where
  bdd : z.Bounded w₂
  hi_regs : ∀ j : Fin (packRegs C), 14 + 3 * C ≤ j.val → j ≠ packIdxReg C → z.regs j = x.regs j
  idx_eq : z.regs (packIdxReg C) = i
  packed : PackedMem dstBase n w₁ w₂ (fun j => if j < i then x.mem (srcBase + j) else 0) z.mem
  mem_out : ∀ a, (a < dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ a) → z.mem a = x.mem a

private theorem packInputBody_execBounded {C srcBase dstBase w₁ w₂ n L i : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hL : L ≤ 2 ^ w₂) (hsrcL : srcBase + n ≤ L)
    (hdstL : dstBase + packedWords n w₁ w₂ ≤ L)
    (hdisj : srcBase + n ≤ dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ srcBase) (hi : i < n)
    {x z : Data (packRegs C)} (hxb : x.Bounded w₂) (hsrc : x.regs (packSrcBaseReg C) = srcBase)
    (hdst : x.regs (packDstBaseReg C) = dstBase) (hw₁ : x.regs (packWidthReg C) = w₁)
    (hn : x.regs (packCountReg C) = n) (hv1 : Fits w₁ (x.mem (srcBase + i)))
    (hiz : PackInputInv C srcBase dstBase w₁ w₂ n x i z) :
    ∃ z', ExecBounded w₂ L (packInputBody C) z z' (63 * (3 * C) + 31) ∧
      PackInputInv C srcBase dstBase w₁ w₂ n x (i + 1) z' := by
  let d := 3 * C
  have hcap := width_le_three_mul_half hw₂ hC
  let v := x.mem (srcBase + i)
  let r (k : Fin 14) : Fin (packRegs C) := ⟨k.val, by grind⟩
  let z1 := z.set (r 0) (srcBase + i)
  let z2 := z1.set (r 4) v
  have h1 : ExecBounded (B := .exact) w₂ L
      (.op (.exactBin .add (r 0) (packSrcBaseReg C) (packIdxReg C))) z z1 1 :=
    .alu (by simp [Basis.exact, StandardOp.evalExact, BinOp.evalExact,
      (hiz.hi_regs _ (by simp) (by grind)).trans hsrc, hiz.idx_eq]) (by fits)
  have h2 : ExecBounded (B := .exact) w₂ L (.op (.load (r 4) (r 0))) z1 z2 1 := by
    simpa [z2, z1, hiz.mem_out _ (by omega : srcBase + i < dstBase ∨ _)] using
      ExecBounded.load (B := .exact) (w := w₂) (L := L) (d := r 4) (a := r 0) (x := z1) (by grind)
  obtain ⟨sp, hsp, hspb, hspval, hrestS⟩ := splitWordCode_exec hw₂ d (z2.comap (packSplitMap C))
    (by simpa [packSplitMap, z2, r] using hxb.2 (srcBase + i))
  have h3 := (ExecBounded.of_execWithin_regOnly (L := L)
    (splitWordCode_isRegOnlyCode d) hsp).rename (packSplitMap_injective C)
  let z3 := sp.extend (packSplitMap C) z2
  have hhi (j : Fin (packRegs C)) (hj : 14 + d ≤ j.val) : z3.regs j = z.regs j :=
    (Function.extend_apply' _ _ _ fun ⟨_, hk⟩ => by
      have hv := congrArg Fin.val hk
      unfold packSplitMap at hv
      split_ifs at hv <;> grind).trans (by grind)
  let z6 := ((z3.set (r 0) dstBase).set (r 1) i).set (r 10) w₁
  have h4 := copyEq (w := w₂) (L := L) (d := r 0) (s := packDstBaseReg C) (x := z3) (v := dstBase)
    (by grind [hhi (packDstBaseReg C) (by grind), hiz.hi_regs (packDstBaseReg C)])
  have h5 := copyEq (w := w₂) (L := L) (d := r 1) (s := packIdxReg C) (x := z3.set (r 0) dstBase)
    (v := i) (by grind [hhi (packIdxReg C) (by grind), hiz.idx_eq])
  have h6 := copyEq (w := w₂) (L := L) (d := r 10) (s := packWidthReg C)
    (x := (z3.set (r 0) dstBase).set (r 1) i) (v := w₁)
    (by grind [hhi (packWidthReg C) (by grind), hiz.hi_regs (packWidthReg C)])
  have hz6b := (h1.seq <| h2.seq <| h3.seq <| h4.seq <| h5.seq h6).bounded hiz.bdd
  have hmap : (limbRegs d).map (z6.comap (Fin.castAdd 5)).regs = (splitWordOut d).map sp.regs :=
    List.ext_getElem (by simp [limbRegs, splitWordOut, registers]) fun k hk _ => by
      have hk' : k < d := by simpa [limbRegs] using hk
      have hidx : (Fin.castAdd 5 (Fin.natAdd 14 ⟨k, hk'⟩) : Fin (packRegs C)) =
          packSplitMap C ⟨4 + 1 + k, by omega⟩ := Fin.ext (by simp [packSplitMap])
      simp only [limbRegs, splitWordOut, registers, List.getElem_map, List.getElem_ofFn,
        Data.comap_regs]
      exact (by grind : z6.regs (Fin.castAdd 5 (Fin.natAdd 14 ⟨k, hk'⟩)) =
          z3.regs (packSplitMap C ⟨4 + 1 + k, by omega⟩)).trans
        ((packSplitMap_injective C).extend_apply sp.regs z2.regs ⟨4 + 1 + k, by omega⟩)
  obtain ⟨w, hw, hwm, _⟩ := writeWordLimbsCode_execBounded (d := d)
    (x := z6.comap (Fin.castAdd 5)) hw₂ hcap hi (le_trans hdstL hL) (hz6b.comap _)
    (bounded_of_map_eq hmap hspb) (by grind) (by grind) (by grind)
  have h7 := (hw.rename (Fin.castAdd_injective (14 + d) 5)).mono_bound hdstL
  let z7 := w.extend (Fin.castAdd 5) z6
  have hhi7 (j : Fin (packRegs C)) (hj : 14 + d ≤ j.val) : z7.regs j = z.regs j :=
    (Function.extend_apply' _ _ _ fun ⟨_, hk⟩ => by grind).trans (by grind [hhi j hj])
  let z9 := (z7.set (r 0) 1).set (packIdxReg C) (i + 1)
  have h89 : ExecBounded w₂ L (.seq (.op (.const (r 0) 1))
      (.op (.exactBin .add (packIdxReg C) (packIdxReg C) (r 0)))) z7 z9 2 :=
    (ExecBounded.const (by fits)).seq (.alu (by simp [Basis.exact, StandardOp.evalExact,
      BinOp.evalExact, r, packIdxReg, Fin.ext_iff, hhi7 (packIdxReg C) (by simp [d]), hiz.idx_eq])
      (Fits.of_le (hn ▸ hxb.1 (packCountReg C)) hi))
  have hall : ExecBounded w₂ L (packInputBody C) z z9 (63 * d + 31) :=
    (h1.seq <| h2.seq <| h3.seq <| h4.seq <| h5.seq <| h6.seq <| h7.seq h89).mono (by omega)
  have hwm' : w.mem = writeWord dstBase w₁ w₂ z.mem i v := by
    rw [hwm, Data.comap_mem, value, hmap,
      show Nat.ofDigits (radix w₂) ((splitWordOut d).map sp.regs) = v by
        simpa [value, packSplitMap, z2, r] using hspval.trans
          (Nat.mod_eq_of_lt (lt_of_lt_of_le hv1 (two_pow_le_radix_pow hcap)))]
    exact congrArg (writeWord dstBase w₁ w₂ · i v) hrestS.1
  have hupd : Function.update (fun j => if j < i then x.mem (srcBase + j) else 0) i v =
      fun j => if j < i + 1 then x.mem (srcBase + j) else 0 := funext fun j => by
    by_cases hj : j = i <;> simp [hj, v, show j ≠ i → (j < i + 1 ↔ j < i) by omega]
  exact ⟨z9, hall, ⟨hall.bounded hiz.bdd,
    fun j hj hne => by grind [hhi7 j hj, hiz.hi_regs j hj hne],
    by grind, hupd ▸ hwm' ▸ hiz.packed.write (by omega) hi hv1,
    fun a ha => (hwm' ▸ writeWord_outside (by omega) z.mem hi v ha).trans (hiz.mem_out a ha)⟩⟩

/-- `packInputCode C` packs `n` disjoint word-by-word inputs fitting in `w₁` bits into tight packed
bit-stream layout `[dstBase, dstBase + packedWords n w₁ w₂)` in at most `n * (189 * C + 33) + 3`
instructions while accessing only addresses `< L`. -/
theorem packInputCode_execBounded {C srcBase dstBase w₁ w₂ n L : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hL : L ≤ 2 ^ w₂)
    (hsrcL : srcBase + n ≤ L) (hdstL : dstBase + packedWords n w₁ w₂ ≤ L)
    (hdisj : srcBase + n ≤ dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ srcBase)
    {x : Data (packRegs C)} (hxb : x.Bounded w₂)
    (hsrc : x.regs (packSrcBaseReg C) = srcBase) (hdst : x.regs (packDstBaseReg C) = dstBase)
    (hw₁ : x.regs (packWidthReg C) = w₁) (hn : x.regs (packCountReg C) = n)
    (hin : ∀ i < n, Fits w₁ (x.mem (srcBase + i)))
    (hzero : ∀ k < packedWords n w₁ w₂, x.mem (dstBase + k) = 0) :
    ∃ y, ExecBounded w₂ L (packInputCode C) x y (n * (189 * C + 33) + 3) ∧
      y.Bounded w₂ ∧ PackedMem dstBase n w₁ w₂ (fun i => x.mem (srcBase + i)) y.mem ∧
      ∀ a, (a < dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ a) → y.mem a = x.mem a := by
  have h0 : ExecBounded (B := .exact) w₂ L (.op (.const (packIdxReg C) 0)) x
      (x.set (packIdxReg C) 0) 1 := .const (fits_zero w₂)
  let I rem i z := rem + i = n ∧ PackInputInv C srcBase dstBase w₁ w₂ n x i z
  have hinv0 : I n 0 (x.set (packIdxReg C) 0) := ⟨Nat.add_zero n, ⟨h0.bounded hxb,
    fun _ _ hne => Function.update_of_ne hne _ _, by simp,
    packedMem_congr_src (packedMem_zero (by omega) fun a ha1 ha2 => by
      simpa [Nat.add_sub_cancel' ha1] using hzero (a - dstBase) (by omega)) fun _ _ => rfl,
    fun _ _ => rfl⟩⟩
  obtain ⟨y, hy, _, hiy⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt (packIdxReg C) (packCountReg C)) (C := 0) (D := 63 * (3 * C) + 31)
    I (· + 1) (fun _ => 0)
    (fun s z ⟨hs, h⟩ => by simp [Cond.Holds, (h.hi_regs _ (by simp) (by grind)).trans hn,
      h.idx_eq, show s = n by omega])
    (fun rem i z ⟨hs, h⟩ =>
      let ⟨z', hz', h'⟩ := packInputBody_execBounded hw₂ hC hL hsrcL hdstL hdisj (by omega) hxb
        hsrc hdst hw₁ hn (hin i (by omega)) h
      ⟨by
          simp only [Cond.Holds, (h.hi_regs _ (by simp) (by grind)).trans hn, h.idx_eq]
          omega,
        z', hz'.mono (by omega), by omega, h'⟩) hinv0
  exact ⟨y, (h0.seq hy).mono (by
      ring_nf
      omega),
    hiy.bdd, packedMem_congr_src hiy.packed fun i hi => by simp [hi], hiy.mem_out⟩

end Cslib.WordRAM.WordSize

end
