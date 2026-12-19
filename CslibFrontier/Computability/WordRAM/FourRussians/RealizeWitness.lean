/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.WordSize.Compile
import CslibFrontier.Tactic.FinIndex
import Mathlib.Tactic.FinCases

/-!
# Proving Four-Russians Compatibility and Friendliness from `Memory.Prog`

Original Word-RAM constructors deriving `LookupTableCompatible` and `FriendlyAt` (including
`FullWordFriendly` at `a = 1`, and `LookupTableFriendly` via `⟨a, ha, ·⟩`) directly from
`Realizes .exact` and `RealizesBounded .exact` certificates over `Memory.Prog`, without writing
raw `Code` or `Program` assembly.

* `LookupTableCompatible.of_realizes` installs `[k, x.val]` via
  `Realizes.exists_standard_basis_init_program_state_from_words`, allows arbitrary admissible
  memory operations, and absorbs the realization's constant exchange factor into the compatibility
  exponent.
* `FriendlyAt.of_rounds` compiles an `m`-round adaptive `FriendlyRounds` protocol whose `init`,
  `step j`, and `finish` stages are zero-memory-cost `RealizesBounded .exact` programs. Running
  each stage with frontier `0` yields `ExecBounded w 0`, which cannot execute any `load`, `store`,
  or `rand`; stripping those unreachable instructions produces syntactically register-only,
  width-blind code independent of memory, while the constructor inserts each capped `.alu (.inr _)`
  query between rounds so the emitted code stays independent of `L` and `w`.

## Main definitions

* `Cslib.WordRAM.FourRussians.FriendlyRounds`: `m`-round adaptive zero-memory-cost `Memory.Prog`
  reduction of a `BitOp` at split parameter `r` and width multiplier `a` to a fixed family `ops`.

## Main results

* `Cslib.WordRAM.FourRussians.LookupTableCompatible.of_realizes`: derives `LookupTableCompatible`
  from a `Realizes .exact` certificate running at virtual width `c * (k + 1)` (`2 ≤ c`) with
  `memoryCost + work ≤ 2 ^ (c * (k + 1))`.
* `Cslib.WordRAM.FourRussians.FriendlyAt.of_rounds`: derives `FriendlyAt a g` (preserving `a`, so
  `a = 1` yields `FullWordFriendly g`) from a `FriendlyRounds` witness for every `r ≥ 1`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure

/-! ## `LookupTableCompatible` from `Realizes .exact` -/

/-- Build `LookupTableCompatible f` from a `Realizes .exact` certificate for a `Memory.Prog`
computing `f k x` from `Memory.State.init [k, x.val]` at width `w = c * (k + 1)` (`2 ≤ c`) with
`memoryCost + work ≤ 2 ^ w`. The program may read, write, and allocate memory; the realization's
constant factor and input-installation prefix are absorbed into a larger exponent. The guard
`2 ≤ c` ensures `Fits (c * (k + 1)) 3` (the initial frontier of `[k, x.val]`) and
`InputFits (c * (k + 1)) [k, x.val]` for all `k`, including `k = 0`. -/
theorem LookupTableCompatible.of_realizes {f : BitOp}
    {p : ℕ × ℕ → Memory.Prog ℕ} {safe : ℕ → ℕ × ℕ → Memory.State → Prop}
    {work : ℕ × ℕ → Memory.State → ℕ} (c : ℕ) (hc : 2 ≤ c)
    (h : Realizes .exact p (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ)) safe work)
    (hspec : ∀ k (x : Fin (2 ^ k)),
      let w := c * (k + 1)
      let s := Memory.State.init [k, x.val]
      safe w (k, x.val) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p (k, x.val))) ∧
        (Memory.spec 0).clientResult s (p (k, x.val)) = f k x ∧
        memoryCost (p (k, x.val)) s + work (k, x.val) s ≤ 2 ^ w) :
    LookupTableCompatible f := by
  obtain ⟨r, C, pc, prog, hnw, _, _, he⟩ :=
    h.exists_standard_basis_init_program_state_from_words 0
  let c' := c + (2 * C + 1)
  refine ⟨c', by omega, r, prog, hnw, fun k x => ?_⟩
  let w := c * (k + 1)
  have h2w : 2 ≤ w := hc.trans (Nat.le_mul_of_pos_right c (Nat.succ_pos k))
  have h4 : 4 ≤ 2 ^ w := by
    simpa only [show (2 : ℕ) ^ 2 = 4 from rfl] using Nat.pow_le_pow_right two_pos h2w
  have hfit3 : Fits w ([k, x.val].length + 1) := by
    change 3 < 2 ^ w
    omega
  have hin : InputFits w [k, x.val] := inputFits_pair_of_le hc x
  have hlayout : ∀ j : Fin 2, [k, x.val].getD j.val 0 = WordEncoding.encode (k, x.val) j := by
    intro j
    fin_cases j <;> rfl
  obtain ⟨hsafe, hv, hres, hcost⟩ := hspec k x
  obtain ⟨y, n, hr, hhalt, _, _, htime⟩ :=
    he w (k, x.val) [k, x.val] hlayout le_rfl hfit3 hin hsafe hv
  have hhalt' : step w prog ⟨pc, y⟩ = .halt (f k x) := by
    rw [clientResult_width w] at hhalt
    change step w prog ⟨pc, y⟩ =
      .halt ((Memory.spec 0).clientResult (Memory.State.init [k, x.val]) (p (k, x.val))) at hhalt
    exact hres ▸ hhalt
  have hex : Executes w prog (State.init [k, x.val]) (f k x) (n + 1) :=
    ⟨⟨pc, y⟩, n, hr, hhalt', rfl⟩
  have hww' : w ≤ c' * (k + 1) := Nat.mul_le_mul_right (k + 1) (Nat.le_add_right c _)
  refine ⟨n + 1, ?_, hex.mono_width hnw hww'⟩
  have hC_le : 2 * C + 1 ≤ 2 ^ ((2 * C + 1) * (k + 1)) :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  calc n + 1
      ≤ C * (2 ^ w + 1) + 1 :=
        htime.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left C (Nat.add_le_add_right hcost 1)) 1)
    _ ≤ C * (2 * 2 ^ w) + 2 ^ w :=
        Nat.add_le_add (Nat.mul_le_mul_left C (by omega)) h1
    _ = 2 ^ w * (2 * C + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc C 2 (2 ^ w), Nat.mul_comm C 2,
          Nat.mul_comm (2 * C) (2 ^ w)]
    _ ≤ 2 ^ w * 2 ^ ((2 * C + 1) * (k + 1)) := Nat.mul_le_mul_left _ hC_le
    _ = 2 ^ (c' * (k + 1)) := by
        dsimp only [c', w]
        rw [← Nat.pow_add, ← Nat.add_mul]

/-! ## Stripping unreachable memory and randomness operations at frontier `0` -/

private def stripMemCode {B : Basis} {r : ℕ} : Code B r → Code B r
  | .skip => .skip
  | .op (.const d v) => .op (.const d v)
  | .op (.copy d s) => .op (.copy d s)
  | .op (.alu f d args) => .op (.alu f d args)
  | .op (.load _ _) | .op (.store _ _) | .rand _ _ => .skip
  | .seq c₁ c₂ => .seq (stripMemCode c₁) (stripMemCode c₂)
  | .branch cond c₁ c₂ => .branch cond (stripMemCode c₁) (stripMemCode c₂)
  | .loop cond body => .loop cond (stripMemCode body)
  | .loopUntil cond body => .loopUntil cond (stripMemCode body)

private theorem isRegOnly_stripMemCode {B : Basis} {r : ℕ} (c : Code B r) :
    IsRegOnlyCode (stripMemCode c) := by
  induction c using Code.induct with
  | skip | rand => trivial
  | op o => cases o <;> trivial
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih

private theorem not_readsWidth_stripMemCode {B : Basis} {r : ℕ} {c : Code B r}
    (h : ¬c.ReadsWidth) : ¬(stripMemCode c).ReadsWidth := by
  induction c using Code.induct with
  | skip | rand => exact id
  | op o =>
    cases o with
    | const _ _ | copy _ _ | alu _ _ _ => exact h
    | load _ _ | store _ _ => exact id
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ =>
    exact fun hr => hr.elim (ih₁ (h ∘ .inl)) (ih₂ (h ∘ .inr))
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

private theorem cond_holds_withMem {r : ℕ} (cond : Cond r) (x : Data r) (m : ℕ → ℕ) :
    cond.Holds ⟨x.regs, m⟩ ↔ cond.Holds x := by
  cases cond <;> rfl

private theorem exec_stripMemCode {B : Basis} {r w n : ℕ} {c : Code B r} {x y : Data r}
    (m : ℕ → ℕ) (h : ExecBoundedExact w 0 c x y n) :
    Exec w (stripMemCode c) ⟨x.regs, m⟩ ⟨y.regs, m⟩ n := by
  induction h with
  | skip => exact .skip
  | @op o a b hb ho =>
    cases o with
    | const d v =>
      obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp ho
      exact Exec.op (Data.put_of_fits hf)
    | copy d s =>
      cases ho
      exact Exec.op rfl
    | alu f d args =>
      obtain ⟨v, hv, hf, rfl⟩ := Op.eval_alu_eq_some.mp ho
      exact Exec.op (Op.eval_alu_eq_some.mpr ⟨v, hv, hf, rfl⟩)
    | load _ _ | store _ _ => exact absurd hb (Nat.not_lt_zero _)
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact .branch_pos ((cond_holds_withMem _ _ m).mpr hc) ih
  | branch_neg hc _ ih => exact .branch_neg (mt (cond_holds_withMem _ _ m).mp hc) ih
  | loop_exit hc => exact .loop_exit (mt (cond_holds_withMem _ _ m).mp hc)
  | loop_iter hc _ _ ihb ihl => exact .loop_iter ((cond_holds_withMem _ _ m).mpr hc) ihb ihl
  | loopUntil_exit hc => exact .loopUntil_exit ((cond_holds_withMem _ _ m).mpr hc)
  | loopUntil_iter hc _ _ ihb ihl =>
    exact .loopUntil_iter (mt (cond_holds_withMem _ _ m).mp hc) ihb ihl

private theorem capBitOps_mapSimulates_exact {q r : ℕ} (ops : Fin q → BitOp) (kMax : ℕ)
    (c : Code .exact r) :
    capBitOps kMax (c.mapSimulates (exactSimulatesExtendBitOps ops (fun _ => none))) =
      c.mapSimulates (exactSimulatesExtendBitOps ops (fun _ => some kMax)) := by
  induction c using Code.induct with
  | skip | rand => rfl
  | op o => cases o <;> rfl
  | seq _ _ ih₁ ih₂ => exact congrArg₂ Code.seq ih₁ ih₂
  | branch cond _ _ ih₁ ih₂ => exact congrArg₂ (Code.branch cond) ih₁ ih₂
  | loop cond _ ih => exact congrArg (Code.loop cond) ih
  | loopUntil cond _ ih => exact congrArg (Code.loopUntil cond) ih

private theorem capBitOps_copyBank {q r k : ℕ} (ops : Fin q → BitOp) (kMax : ℕ)
    (src dst : Fin k → Fin r) (idle : Fin r) :
    capBitOps (B := .standard) (ops := ops) kMax (copyBank src dst idle) =
      copyBank src dst idle := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (Code.seq _) (ih _ _)

private theorem pure_of_memoryCost_eq_zero {α : Type} {p : Memory.Prog α} {s : Memory.State}
    (hc : memoryCost p s = 0) (w : ℕ) :
    (Memory.spec w).clientState s p = s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) := by
  cases p with
  | pure _ => exact ⟨rfl, trivial⟩
  | liftBind o k => exact absurd hc (Nat.ne_of_gt (one_le_memoryCost_liftBind o k s))

private def liftExactReg {q r : ℕ} (ops : Fin q → BitOp) (c : Code .exact r) :
    Code (extendBitOps .standard ops (fun _ => none)) r :=
  (stripMemCode c).mapSimulates (exactSimulatesExtendBitOps ops (fun _ => none))

private theorem liftExactReg_reg_nw {q r : ℕ} (ops : Fin q → BitOp) {c : Code .exact r}
    (hnw : ¬c.ReadsWidth) :
    IsRegOnlyCode (liftExactReg ops c) ∧ ¬(liftExactReg ops c).ReadsWidth :=
  ⟨WordSize.isRegOnlyCode_mapSimulates _ (isRegOnly_stripMemCode c),
    fun h => not_readsWidth_stripMemCode hnw (Code.readsWidth_of_mapSimulates _ h)⟩

private theorem liftExactReg_exec {q r k l n C w kMax : ℕ} {δ α : Type}
    (ops : Fin q → BitOp) {p : δ → Memory.Prog α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop}
    {emit : ∀ {r' : ℕ}, Fin r' → (Fin k → Fin r') → (Fin (l + n + 1) → Fin r') → Code .exact r'}
    (he : Realizes.SpecBounded .exact p input output safe (fun _ _ => 0) n C emit)
    {fr : Fin r} {src : Fin k → Fin r} {tmp : Fin (l + n + 1) → Fin r}
    (hi : Function.Injective tmp) (hd : ∀ i j, src i ≠ tmp j)
    (hf : ∀ j, tmp j ≠ fr) (hs : ∀ i, src i ≠ fr)
    {arg : δ} {x : Data r} (hxb : x.Bounded w) (hxfr : x.regs fr = 0)
    (hin : x.regs ∘ src = input arg)
    (hsafe : safe w arg ⟨fun _ => 0, 0⟩)
    (hcost : memoryCost (p arg) ⟨fun _ => 0, 0⟩ = 0) :
    ∃ y : Data r,
      ExecWithin w (capBitOps kMax (liftExactReg ops (emit fr src tmp))) x y C ∧
      y.Bounded w ∧ y.regs fr = 0 ∧
      ∀ i : Fin l, y.regs (tmp (Fin.castAdd (n + 1) i)) =
        output ((Memory.spec 0).clientResult ⟨fun _ => 0, 0⟩ (p arg)) i := by
  let x₀ : Data r := ⟨x.regs, fun _ => 0⟩
  have hms₀ : memoryState fr x₀ = ⟨fun _ => 0, 0⟩ := Memory.State.ext rfl hxfr
  obtain ⟨hst, hv⟩ := pure_of_memoryCost_eq_zero hcost w
  obtain ⟨y₀, hy₀, hms, hout, _⟩ := (he fr src tmp hi hd hf hs).2 w arg x₀
    ⟨hxb.1, fun _ => fits_zero w⟩ hin (hms₀.symm ▸ hsafe) (hms₀.symm ▸ hv)
  rw [hms₀] at hy₀ hms hout
  have hyfr : y₀.regs fr = 0 := congrArg Memory.State.frontier (hms.trans hst)
  dsimp only [Realizes.execBounded] at hy₀
  rw [hyfr, hcost, Nat.zero_add, Nat.mul_one] at hy₀
  obtain ⟨steps, hsteps, hex₀⟩ := hy₀
  have hex₀' := exec_stripMemCode x.mem hex₀
  have hex : ExecWithin w (stripMemCode (emit fr src tmp)) x ⟨y₀.regs, x.mem⟩ C :=
    ⟨steps, hsteps, hex₀'⟩
  have hex' := hex.mapSimulates (exactSimulatesExtendBitOps ops (fun _ => some kMax))
  rw [← capBitOps_mapSimulates_exact] at hex'
  refine ⟨⟨y₀.regs, x.mem⟩, hex', hex'.bounded hxb, hyfr, fun i => ?_⟩
  rw [← clientResult_width w]
  exact hout i

/-! ## Adaptive multi-round `FriendlyAt` constructor -/

/-- An `m`-round adaptive zero-memory-cost `Memory.Prog` reduction of `g` at split parameter `r`
and width multiplier `a` to a fixed family `ops : Fin q → BitOp`, keeping every sub-query width at
most `L / r + s`.

Starting from `(L, x)`, `init` computes an initial state `st : State` paired with dummy answer `0`.
Each round `j : Fin m` runs `step j (st, ans)` to produce `(st', k, qx)` and invokes
`ops (which j) k ⟨qx, _⟩` as the next answer. After `m` rounds, `finish (st, ans)` returns `g L x`.
Stages carry local-work grade `0`; any `r`-dependent constant local-work bound can be absorbed first
with `RealizesBounded.consequence_work` and `RealizesBounded.mono_mul`. -/
structure FriendlyRounds {q : ℕ} (ops : Fin q → BitOp) (a r : ℕ) (g : BitOp) where
  /-- Number of sequential oracle queries (`0` is allowed for query-free reductions). -/
  m : ℕ
  /-- Additive slack in the per-query width cap `L / r + s`. -/
  s : ℕ
  /-- Minimum machine word width (paired with `a * L ≤ w`). -/
  w₀ : ℕ
  /-- Type of the state carried between rounds. -/
  State : Type
  /-- Number of machine words encoding `State`. -/
  stateWidth : ℕ
  /-- Faithful finite-register encoding of `State`. -/
  stateEnc : State ↪ (Fin stateWidth → ℕ)
  /-- Sub-operation in `ops` queried in round `j`. -/
  which : Fin m → Fin q
  /-- Initializer mapping `(L, x)` to the starting state. -/
  init : ℕ × ℕ → Memory.Prog State
  /-- Round-`j` transition mapping `(st, prevAns)` to `(st', k, qx)`. -/
  step : Fin m → State × ℕ → Memory.Prog (State × ℕ × ℕ)
  /-- Finalizer mapping `(st, lastAns)` to the output word. -/
  finish : State × ℕ → Memory.Prog ℕ
  /-- Entry domain of `init`. -/
  initSafe : ℕ → ℕ × ℕ → Memory.State → Prop
  /-- Entry domain of `step j`. -/
  stepSafe : Fin m → ℕ → State × ℕ → Memory.State → Prop
  /-- Entry domain of `finish`. -/
  finishSafe : ℕ → State × ℕ → Memory.State → Prop
  /-- Frontier-bounded exact-basis realization of `init` with zero local-work grade. -/
  realizes_init : RealizesBounded .exact init
    (WordEncoding.encode (α := ℕ × ℕ)) stateEnc initSafe (fun _ _ => 0)
  /-- Frontier-bounded exact-basis realization of each `step j` with zero local-work grade. -/
  realizes_step : ∀ j, RealizesBounded .exact (step j)
    (appendWords stateEnc (WordEncoding.encode (α := ℕ)))
    (appendWords stateEnc (WordEncoding.encode (α := ℕ × ℕ)))
    (stepSafe j) (fun _ _ => 0)
  /-- Frontier-bounded exact-basis realization of `finish` with zero local-work grade. -/
  realizes_finish : RealizesBounded .exact finish
    (appendWords stateEnc (WordEncoding.encode (α := ℕ)))
    (WordEncoding.encode (α := ℕ)) finishSafe (fun _ _ => 0)
  /-- Inductive correctness, zero-memory-cost, and query-cap specification at the empty memory
  state `⟨fun _ => 0, 0⟩`. -/
  spec : ∀ L w (x : Fin (2 ^ L)), max (a * L) w₀ ≤ w →
    let s₀ : Memory.State := ⟨fun _ => 0, 0⟩
    ∃ inv : ℕ → State → ℕ → Prop,
      (initSafe w (L, x.val) s₀ ∧ memoryCost (init (L, x.val)) s₀ = 0 ∧
        inv 0 ((Memory.spec 0).clientResult s₀ (init (L, x.val))) 0) ∧
      (∀ (j : Fin m) (st : State) (ans : ℕ), inv j.val st ans →
        stepSafe j w (st, ans) s₀ ∧ memoryCost (step j (st, ans)) s₀ = 0 ∧
        ∃ st' k qx,
          (Memory.spec 0).clientResult s₀ (step j (st, ans)) = (st', k, qx) ∧
          k ≤ L / r + s ∧
          ∃ hqx : qx < 2 ^ k,
            Fits w (ops (which j) k ⟨qx, hqx⟩) ∧
            inv (j.val + 1) st' (ops (which j) k ⟨qx, hqx⟩)) ∧
      (∀ (st : State) (ans : ℕ), inv m st ans →
        finishSafe w (st, ans) s₀ ∧ memoryCost (finish (st, ans)) s₀ = 0 ∧
        (Memory.spec 0).clientResult s₀ (finish (st, ans)) = g L x)

private structure RoundLayout (t nScr : ℕ) where
  nReg : ℕ
  fr : Fin nReg
  inReg : Fin 2 → Fin nReg
  stAnsReg : Fin (t + 1) → Fin nReg
  scrReg : Fin nScr → Fin nReg
  in_ne : inReg 0 ≠ inReg 1
  stAns_inj : Function.Injective stAnsReg
  scr_inj : Function.Injective scrReg
  in_ne_fr : ∀ i, inReg i ≠ fr
  stAns_ne_fr : ∀ i, stAnsReg i ≠ fr
  scr_ne_fr : ∀ j, scrReg j ≠ fr
  in_ne_scr : ∀ i j, inReg i ≠ scrReg j
  stAns_ne_scr : ∀ i j, stAnsReg i ≠ scrReg j

private def mkRoundLayout (t nScr : ℕ) : RoundLayout t nScr where
  nReg := 1 + 2 + (t + 1) + nScr
  fr := ⟨0, by omega⟩
  inReg i := ⟨1 + i.val, by omega⟩
  stAnsReg i := ⟨3 + i.val, by omega⟩
  scrReg j := ⟨4 + t + j.val, by omega⟩
  in_ne := Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)
  stAns_inj := by fin_index
  scr_inj := by fin_index
  in_ne_fr := by fin_index
  stAns_ne_fr := by fin_index
  scr_ne_fr := by fin_index
  in_ne_scr := by fin_index
  stAns_ne_scr := by fin_index

private abbrev RoundLayout.stReg {t nScr : ℕ} (L : RoundLayout t nScr) (i : Fin t) : Fin L.nReg :=
  L.stAnsReg (Fin.castAdd 1 i)

private abbrev RoundLayout.ansReg {t nScr : ℕ} (L : RoundLayout t nScr) : Fin L.nReg :=
  L.stAnsReg (Fin.natAdd t 0)

private abbrev RoundLayout.subScr {t nScr k : ℕ} (L : RoundLayout t nScr) (hk : k ≤ nScr) :
    Fin k → Fin L.nReg :=
  L.scrReg ∘ Fin.castLE hk

private theorem RoundLayout.regs_stAns {t nScr : ℕ} {σ : Type} (L : RoundLayout t nScr)
    (enc : σ ↪ (Fin t → ℕ)) {x : Data L.nReg} {st : σ} {ans : ℕ}
    (hst : ∀ i, x.regs (L.stReg i) = enc st i) (hans : x.regs L.ansReg = ans) :
    x.regs ∘ L.stAnsReg = appendWords enc (WordEncoding.encode (α := ℕ)) (st, ans) := by
  funext u
  refine Fin.addCases (fun i => ?_) (fun j => ?_) u
  · change x.regs (L.stReg i) = Fin.append (enc st) _ (Fin.castAdd 1 i)
    rw [Fin.append_left]
    exact hst i
  · rw [Fin.eq_zero j]
    change x.regs L.ansReg = Fin.append (enc st) _ (Fin.natAdd t 0)
    rw [Fin.append_right]
    exact hans

private theorem RoundLayout.stReg_ne_ansReg {t nScr : ℕ} (L : RoundLayout t nScr) (i : Fin t) :
    L.stReg i ≠ L.ansReg :=
  fun h => absurd (L.stAns_inj h) (by fin_index)

private def oneRoundCode {q t nScr nS : ℕ} (ops : Fin q → BitOp) (lay : RoundLayout t nScr)
    (opIdx : Fin q) (hle : (t + 2) + nS + 1 ≤ nScr)
    (emitS : ∀ {r' : ℕ}, Fin r' → (Fin (t + 1) → Fin r') →
      (Fin ((t + 2) + nS + 1) → Fin r') → Code .exact r') :
    Code (extendBitOps .standard ops (fun _ => none)) lay.nReg :=
  let tmp := lay.subScr hle
  .seq (liftExactReg ops (emitS lay.fr lay.stAnsReg tmp))
    (.seq (copyBank (fun i : Fin t => tmp (Fin.castAdd (nS + 1) (Fin.castAdd 2 i)))
        lay.stReg lay.fr)
      (.op (.alu (.inr opIdx) lay.ansReg
        ![tmp (Fin.castAdd (nS + 1) (Fin.natAdd t 0)),
          tmp (Fin.castAdd (nS + 1) (Fin.natAdd t 1))])))

private theorem oneRoundCode_exec {q t nScr nS CS w kMax : ℕ} {σ : Type}
    (ops : Fin q → BitOp) (lay : RoundLayout t nScr) (enc : σ ↪ (Fin t → ℕ))
    (opIdx : Fin q) (hle : (t + 2) + nS + 1 ≤ nScr)
    {step : σ × ℕ → Memory.Prog (σ × ℕ × ℕ)} {safe : ℕ → σ × ℕ → Memory.State → Prop}
    {emitS : ∀ {r' : ℕ}, Fin r' → (Fin (t + 1) → Fin r') →
      (Fin ((t + 2) + nS + 1) → Fin r') → Code .exact r'}
    (hS : Realizes.SpecBounded .exact step
      (appendWords enc (WordEncoding.encode (α := ℕ)))
      (appendWords enc (WordEncoding.encode (α := ℕ × ℕ))) safe (fun _ _ => 0) nS CS emitS)
    {x : Data lay.nReg} {st st' : σ} {ans k qx : ℕ}
    (hxb : x.Bounded w) (hxfr : x.regs lay.fr = 0)
    (hst : ∀ i, x.regs (lay.stReg i) = enc st i) (hans : x.regs lay.ansReg = ans)
    (hsafe : safe w (st, ans) ⟨fun _ => 0, 0⟩)
    (hcost : memoryCost (step (st, ans)) ⟨fun _ => 0, 0⟩ = 0)
    (hres : (Memory.spec 0).clientResult ⟨fun _ => 0, 0⟩ (step (st, ans)) = (st', k, qx))
    (hcap : k ≤ kMax) (hqx : qx < 2 ^ k) (hfit : Fits w (ops opIdx k ⟨qx, hqx⟩)) :
    ∃ y : Data lay.nReg,
      ExecWithin w (capBitOps kMax (oneRoundCode ops lay opIdx hle emitS)) x y (CS + t + 2) ∧
      y.Bounded w ∧ y.regs lay.fr = 0 ∧
      (∀ i, y.regs (lay.stReg i) = enc st' i) ∧
      y.regs lay.ansReg = ops opIdx k ⟨qx, hqx⟩ := by
  let tmp := lay.subScr hle
  obtain ⟨y₁, hy₁, hy₁b, hy₁fr, hout⟩ := liftExactReg_exec ops hS
    (lay.scr_inj.comp (Fin.castLE_injective hle)) (fun i j => lay.stAns_ne_scr i _)
    (fun j => lay.scr_ne_fr _) lay.stAns_ne_fr hxb hxfr
    (lay.regs_stAns enc hst hans) hsafe hcost (kMax := kMax)
  rw [hres] at hout
  obtain ⟨y₂, hy₂, _, hy₂st, hy₂f⟩ := copyBank_exec
    (B := extendBitOps .standard ops (fun _ => some kMax))
    (fun i : Fin t => tmp (Fin.castAdd (nS + 1) (Fin.castAdd 2 i))) lay.stReg lay.fr
    (lay.stAns_inj.comp (Fin.castAdd_injective t 1))
    (fun _ j => (lay.stAns_ne_scr _ _).symm) w y₁
  rw [← capBitOps_copyBank ops kMax] at hy₂
  have hkeep_tmp (u : Fin ((t + 2) + nS + 1)) : y₂.regs (tmp u) = y₁.regs (tmp u) :=
    hy₂f (tmp u) fun i => lay.stAns_ne_scr _ _
  have hargs : y₂.regs ∘ ![tmp (Fin.castAdd (nS + 1) (Fin.natAdd t 0)),
      tmp (Fin.castAdd (nS + 1) (Fin.natAdd t 1))] = ![k, qx] := by
    funext u
    fin_cases u
    · change y₂.regs (tmp _) = k
      rw [hkeep_tmp, hout (Fin.natAdd t 0)]
      exact Fin.append_right (enc st') (WordEncoding.encode (k, qx)) 0
    · change y₂.regs (tmp _) = qx
      rw [hkeep_tmp, hout (Fin.natAdd t 1)]
      exact Fin.append_right (enc st') (WordEncoding.encode (k, qx)) 1
  have hinterp : (extendBitOps .standard ops (fun _ => some kMax)).interp w (.inr opIdx)
      (y₂.regs ∘ ![tmp (Fin.castAdd (nS + 1) (Fin.natAdd t 0)),
        tmp (Fin.castAdd (nS + 1) (Fin.natAdd t 1))]) = some (ops opIdx k ⟨qx, hqx⟩) :=
    (congrArg ((extendBitOps .standard ops (fun _ => some kMax)).interp w (.inr opIdx))
      hargs).trans (extendBitOps_interp_inr_eq (fun _ hm => Option.some.inj hm ▸ hcap) hqx)
  have hy₃ : ExecWithin w
      (capBitOps kMax (.op (.alu (.inr opIdx) lay.ansReg
        ![tmp (Fin.castAdd (nS + 1) (Fin.natAdd t 0)),
          tmp (Fin.castAdd (nS + 1) (Fin.natAdd t 1))])))
      y₂ (y₂.set lay.ansReg (ops opIdx k ⟨qx, hqx⟩)) 1 :=
    ExecWithin.alu hinterp hfit
  have hwhole : ExecWithin w (capBitOps kMax (oneRoundCode ops lay opIdx hle emitS))
      x (y₂.set lay.ansReg (ops opIdx k ⟨qx, hqx⟩)) (CS + t + 2) :=
    (hy₁.seq (hy₂.seq hy₃)).mono (by omega)
  refine ⟨_, hwhole, hwhole.bounded hxb, ?_, fun i => ?_, Function.update_self _ _ _⟩
  · exact (Function.update_of_ne (lay.stAns_ne_fr _).symm _ _).trans
      ((hy₂f lay.fr fun _ => lay.stAns_ne_fr _).trans hy₁fr)
  · refine (Function.update_of_ne (lay.stReg_ne_ansReg i) _ _).trans ((hy₂st i).trans ?_)
    exact (hout (Fin.castAdd 2 i)).trans
      (Fin.append_left (enc st') (WordEncoding.encode (k, qx)) i)

private def roundsSeq {B : Basis} {m nReg : ℕ} (body : Fin m → Code B nReg) :
    (u : ℕ) → u ≤ m → Code B nReg
  | 0, _ => .skip
  | u + 1, hu => .seq (roundsSeq body u (Nat.le_of_lt hu)) (body ⟨u, hu⟩)

private theorem roundsSeq_reg_nw {B : Basis} {m nReg : ℕ} (body : Fin m → Code B nReg)
    (h : ∀ j, IsRegOnlyCode (body j) ∧ ¬(body j).ReadsWidth) :
    ∀ u (hu : u ≤ m), IsRegOnlyCode (roundsSeq body u hu) ∧ ¬(roundsSeq body u hu).ReadsWidth
  | 0, _ => ⟨trivial, id⟩
  | u + 1, hu =>
    let ⟨hr, hn⟩ := roundsSeq_reg_nw body h u (Nat.le_of_lt hu)
    ⟨⟨hr, (h ⟨u, hu⟩).1⟩, fun hx => hx.elim hn (h ⟨u, hu⟩).2⟩

private theorem roundsSeq_exec {q m nReg w kMax stepT : ℕ} (ops : Fin q → BitOp)
    (body : Fin m → Code (extendBitOps .standard ops (fun _ => none)) nReg)
    (P : ℕ → Data nReg → Prop)
    (hstep : ∀ (j : Fin m) x, P j.val x →
      ∃ y, ExecWithin w (capBitOps kMax (body j)) x y stepT ∧ P (j.val + 1) y)
    {x₀ : Data nReg} (h₀ : P 0 x₀) :
    ∀ u (hu : u ≤ m), ∃ y, ExecWithin w (capBitOps kMax (roundsSeq body u hu)) x₀ y (u * stepT) ∧
      P u y
  | 0, _ => ⟨x₀, ⟨0, Nat.zero_le _, .skip⟩, h₀⟩
  | u + 1, hu => by
    obtain ⟨y₁, hy₁, hP₁⟩ := roundsSeq_exec ops body P hstep h₀ u (Nat.le_of_lt hu)
    obtain ⟨y₂, hy₂, hP₂⟩ := hstep ⟨u, hu⟩ y₁ hP₁
    exact ⟨y₂, (hy₁.seq hy₂).mono (by rw [Nat.succ_mul]), hP₂⟩

private def prologueCode {q t nScr nI : ℕ} (ops : Fin q → BitOp) (lay : RoundLayout t nScr)
    (hleI : t + nI + 1 ≤ nScr)
    (emitI : ∀ {r' : ℕ}, Fin r' → (Fin 2 → Fin r') → (Fin (t + nI + 1) → Fin r') →
      Code .exact r') :
    Code (extendBitOps .standard ops (fun _ => none)) lay.nReg :=
  .seq (.op (.const lay.fr 0))
    (.seq (liftExactReg ops (emitI lay.fr lay.inReg (lay.subScr hleI)))
      (.seq (copyBank (fun i : Fin t => lay.subScr hleI (Fin.castAdd (nI + 1) i))
          lay.stReg lay.fr)
        (.op (.const lay.ansReg 0))))

private theorem prologueCode_exec {q t nScr nI CI w kMax L xv : ℕ} {σ : Type}
    (ops : Fin q → BitOp) (lay : RoundLayout t nScr) (enc : σ ↪ (Fin t → ℕ))
    (hleI : t + nI + 1 ≤ nScr) {init : ℕ × ℕ → Memory.Prog σ}
    {safe : ℕ → ℕ × ℕ → Memory.State → Prop}
    {emitI : ∀ {r' : ℕ}, Fin r' → (Fin 2 → Fin r') → (Fin (t + nI + 1) → Fin r') →
      Code .exact r'}
    (hI : Realizes.SpecBounded .exact init (WordEncoding.encode (α := ℕ × ℕ)) enc
      safe (fun _ _ => 0) nI CI emitI)
    {d : Data lay.nReg} (hdb : d.Bounded w)
    (hL : d.regs (lay.inReg 0) = L) (hX : d.regs (lay.inReg 1) = xv)
    (hsafe : safe w (L, xv) ⟨fun _ => 0, 0⟩)
    (hcost : memoryCost (init (L, xv)) ⟨fun _ => 0, 0⟩ = 0) :
    ∃ y : Data lay.nReg,
      ExecWithin w (capBitOps kMax (prologueCode ops lay hleI emitI)) d y (CI + t + 3) ∧
      y.Bounded w ∧ y.regs lay.fr = 0 ∧
      (∀ i, y.regs (lay.stReg i) =
        enc ((Memory.spec 0).clientResult ⟨fun _ => 0, 0⟩ (init (L, xv))) i) ∧
      y.regs lay.ansReg = 0 := by
  have e0 : ExecWithin w (capBitOps (B := .standard) (ops := ops) kMax
      (.op (.const lay.fr 0))) d (d.set lay.fr 0) 1 := ExecWithin.const (fits_zero w)
  have hin0 : (d.set lay.fr 0).regs ∘ lay.inReg = WordEncoding.encode (L, xv) := by
    funext i
    fin_cases i
    · exact (Function.update_of_ne (lay.in_ne_fr 0) _ _).trans hL
    · exact (Function.update_of_ne (lay.in_ne_fr 1) _ _).trans hX
  obtain ⟨y₁, e1, hy₁b, hy₁fr, hy₁o⟩ := liftExactReg_exec ops hI
    (lay.scr_inj.comp (Fin.castLE_injective hleI)) (fun i _ => lay.in_ne_scr i _)
    (fun _ => lay.scr_ne_fr _) lay.in_ne_fr (e0.bounded hdb) (Function.update_self _ _ _)
    hin0 hsafe hcost (kMax := kMax)
  obtain ⟨y₂, e2, _, hy₂st, hy₂f⟩ := copyBank_exec
    (B := extendBitOps .standard ops (fun _ => some kMax))
    (fun i : Fin t => lay.subScr hleI (Fin.castAdd (nI + 1) i)) lay.stReg lay.fr
    (lay.stAns_inj.comp (Fin.castAdd_injective t 1))
    (fun _ _ => (lay.stAns_ne_scr _ _).symm) w y₁
  rw [← capBitOps_copyBank ops kMax] at e2
  have e3 : ExecWithin w (capBitOps (B := .standard) (ops := ops) kMax
      (.op (.const lay.ansReg 0))) y₂ (y₂.set lay.ansReg 0) 1 := ExecWithin.const (fits_zero w)
  refine ⟨y₂.set lay.ansReg 0, (e0.seq (e1.seq (e2.seq e3))).mono (by omega),
    e3.bounded (e2.bounded hy₁b),
    (Function.update_of_ne (lay.stAns_ne_fr _).symm _ _).trans
      ((hy₂f lay.fr fun _ => lay.stAns_ne_fr _).trans hy₁fr),
    fun i => (Function.update_of_ne (lay.stReg_ne_ansReg i) _ _).trans ((hy₂st i).trans (hy₁o i)),
    Function.update_self _ _ _⟩

/-- Derive `FriendlyAt a g` (preserving the width multiplier `a`, so `a = 1` gives
`FullWordFriendly g` and `1 ≤ a` gives `LookupTableFriendly g` via `⟨a, ha, ·⟩`) from a fixed
compatible family `ops` and a `FriendlyRounds` witness for each split parameter `r ≥ 1`. -/
theorem FriendlyAt.of_rounds {a q : ℕ} {g : BitOp} (ops : Fin q → BitOp)
    (hops : ∀ i, LookupTableCompatible (ops i))
    (hrounds : ∀ r, 1 ≤ r → Nonempty (FriendlyRounds ops a r g)) :
    FriendlyAt a g := by
  refine ⟨q, ops, hops, fun r hr => ?_⟩
  obtain ⟨R⟩ := hrounds r hr
  let t := R.stateWidth
  obtain ⟨nI, CI, emitI, hI⟩ := R.realizes_init
  obtain ⟨nF, CF, emitF, hF⟩ := R.realizes_finish
  let wS : ∀ j : Fin R.m, RealizesBounded.Witness .exact (R.step j) _ _ (R.stepSafe j) _ :=
    fun j => .ofRealizesBounded (R.realizes_step j)
  let nScr := max (t + nI + 1)
    (max (1 + nF + 1) (Finset.univ.sup fun j : Fin R.m => (t + 2) + (wS j).scratchSize + 1))
  have hleI : t + nI + 1 ≤ nScr := le_max_left _ _
  have hleF : 1 + nF + 1 ≤ nScr := (le_max_left _ _).trans (le_max_right _ _)
  have hleS (j : Fin R.m) : (t + 2) + (wS j).scratchSize + 1 ≤ nScr :=
    (Finset.le_sup (f := fun i : Fin R.m => (t + 2) + (wS i).scratchSize + 1)
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans (le_max_right _ _))
  let CSmax := Finset.univ.sup fun j : Fin R.m => (wS j).factor
  let lay := mkRoundLayout t nScr
  let cRound (j : Fin R.m) := oneRoundCode ops lay (R.which j) (hleS j) (wS j).code
  let cFin := liftExactReg ops (emitF lay.fr lay.stAnsReg (lay.subScr hleF))
  let code := Code.seq (prologueCode ops lay hleI emitI) (.seq (roundsSeq cRound R.m le_rfl) cFin)
  have hIr := liftExactReg_reg_nw ops (hI lay.fr lay.inReg (lay.subScr hleI)
    (lay.scr_inj.comp (Fin.castLE_injective hleI)) (fun i _ => lay.in_ne_scr i _)
    (fun _ => lay.scr_ne_fr _) lay.in_ne_fr).1
  have hFr := liftExactReg_reg_nw ops (hF lay.fr lay.stAnsReg (lay.subScr hleF)
    (lay.scr_inj.comp (Fin.castLE_injective hleF)) (fun i _ => lay.stAns_ne_scr i _)
    (fun _ => lay.scr_ne_fr _) lay.stAns_ne_fr).1
  have hRr := roundsSeq_reg_nw cRound (fun j => by
    have hs := liftExactReg_reg_nw ops ((wS j).code_spec lay.fr lay.stAnsReg (lay.subScr (hleS j))
      (lay.scr_inj.comp (Fin.castLE_injective (hleS j))) (fun i _ => lay.stAns_ne_scr i _)
      (fun _ => lay.scr_ne_fr _) lay.stAns_ne_fr).1
    exact ⟨⟨hs.1, copyBank_isRegOnlyCode _ _ _, trivial⟩,
      not_or.mpr ⟨hs.2, not_or.mpr ⟨copyBank_not_readsWidth _ _ _, id⟩⟩⟩) R.m le_rfl
  refine ⟨R.s, CI + t + 3 + R.m * (CSmax + t + 2) + CF, R.w₀, lay.nReg, lay.inReg 0, lay.inReg 1,
    lay.subScr hleF (Fin.castAdd (nF + 1) 0), code, lay.in_ne,
    ⟨⟨trivial, hIr.1, copyBank_isRegOnlyCode _ _ _, trivial⟩, hRr.1, hFr.1⟩,
    not_or.mpr ⟨not_or.mpr ⟨id, not_or.mpr ⟨hIr.2, not_or.mpr ⟨copyBank_not_readsWidth _ _ _, id⟩⟩⟩,
      not_or.mpr ⟨hRr.2, hFr.2⟩⟩, fun L w x d hw hdb hL hX => ?_⟩
  obtain ⟨inv, ⟨hIsafe, hIcost, hinv0⟩, hSspec, hFspec⟩ := R.spec L w x hw
  obtain ⟨y₀, ePre, hy₀b, hy₀fr, hst0, hans0⟩ :=
    prologueCode_exec ops lay R.stateEnc hleI hI hdb hL hX hIsafe hIcost (kMax := L / r + R.s)
  let P (u : ℕ) (z : Data lay.nReg) : Prop :=
    z.Bounded w ∧ z.regs lay.fr = 0 ∧ ∃ st ans, inv u st ans ∧
      (∀ i, z.regs (lay.stReg i) = R.stateEnc st i) ∧ z.regs lay.ansReg = ans
  obtain ⟨y₄, e4, hy₄b, hy₄fr, stM, ansM, hinvM, hstM, hansM⟩ :=
    roundsSeq_exec (stepT := CSmax + t + 2) ops cRound P
      (fun j z ⟨hzb, hzfr, st, ans, hinv, hst, hans⟩ => by
      obtain ⟨hsf, hsc, st', k, qx, hres, hcap, hqx, hfit, hinv'⟩ := hSspec j st ans hinv
      obtain ⟨z', ez, hz'b, hz'fr, hst', hans'⟩ := oneRoundCode_exec ops lay R.stateEnc (R.which j)
        (hleS j) (wS j).code_spec hzb hzfr hst hans hsf hsc hres hcap hqx hfit
      have hCS : (wS j).factor ≤ CSmax :=
        Finset.le_sup (f := fun i : Fin R.m => (wS i).factor) (Finset.mem_univ j)
      exact ⟨z', ez.mono (by omega), hz'b, hz'fr, st', _, hinv', hst', hans'⟩)
      ⟨hy₀b, hy₀fr, _, 0, hinv0, hst0, hans0⟩ R.m le_rfl
  obtain ⟨hFsafe, hFcost, hFres⟩ := hFspec stM ansM hinvM
  obtain ⟨y₅, e5, _, _, hy₅o⟩ := liftExactReg_exec ops hF
    (lay.scr_inj.comp (Fin.castLE_injective hleF)) (fun i _ => lay.stAns_ne_scr i _)
    (fun _ => lay.scr_ne_fr _) lay.stAns_ne_fr hy₄b hy₄fr
    (lay.regs_stAns R.stateEnc hstM hansM) hFsafe hFcost (kMax := L / r + R.s)
  exact ⟨y₅, (ePre.seq (e4.seq e5)).mono (by omega), (hy₅o 0).trans hFres⟩

end Cslib.WordRAM.FourRussians

end
