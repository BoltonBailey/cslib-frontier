/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.Instance
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Reusable catalytic matrix-arithmetic counter-program blocks and combinators

`CatalyticCounterProgram`-polymorphic blocks (`matAddrExpr`, `matLeafBlock`, `matAddMulBlock`),
bundled invariants (`RegOk`, `MatTapeSpec`, `InstanceRegs`, `MatPowBounds`), control-flow
combinators (`reaches_lt`, `reaches_assign`), and `P.CodeAt`-parameterized specifications
(`reaches_matLeafBlock`, `reaches_matAddMulBlock`) for bit-level `ZMod (2 ^ m)` matrix arithmetic.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity.MatrixPowering

open _root_.Turing _root_.Turing.CounterProgram.Expr
open _root_.Turing.CounterProgram (Expr)
open Cslib.Catalytic
open CatalyticCounterProgram (Reaches)

/-! ### Flat bit-addressing, register/tape contracts, and shared invariants -/

/-- Flat bit-address expression `((r * reg 0 + u) * reg 0 + v) * reg 8 + b` indexing bit `b` of
entry `(u, v)` in matrix register `r` (`reg 0 = n`, `reg 8 = m`). -/
@[expose] def matAddrExpr (r u v b : Expr) : Expr :=
  add (mul (add (mul (add (mul r (reg 0)) u) (reg 0)) v) (reg 8)) b

/-- Evaluation normal form for `matAddrExpr` in terms of `flatMatAddr 0`. -/
@[simp] theorem eval_matAddrExpr (r u v b : Expr) (rg : List ℕ) :
    (matAddrExpr r u v b).eval rg =
      flatMatAddr 0 (rg.getD 0 0) (rg.getD 8 0) (r.eval rg) (u.eval rg) (v.eval rg) (b.eval rg) :=
  by simp [matAddrExpr, flatMatAddr]

/-- Bundled register-file validity for a `CatalyticCounterProgram`: all entries are `≤ B` and
length equals `P.registers`. -/
structure RegOk (P : CatalyticCounterProgram) (B : ℕ) (rg : List ℕ) : Prop where
  /-- Every register entry is bounded by `B`. -/
  le : ∀ x ∈ rg, x ≤ B
  /-- Register-file length matches `P.registers`. -/
  len : rg.length = P.registers

/-- Updating a register with a value `≤ B` preserves `RegOk`. -/
theorem RegOk.set {P : CatalyticCounterProgram} {B i v : ℕ} {rg : List ℕ}
    (h : RegOk P B rg) (hv : v ≤ B) : RegOk P B (rg.set i v) :=
  ⟨List.forall_mem_set_of_forall_mem h.le hv, by simp [h.len]⟩

/-- Any defaulted read of a `RegOk` register file is bounded by `B`. -/
theorem RegOk.getD_le {P : CatalyticCounterProgram} {B : ℕ} {rg : List ℕ}
    (h : RegOk P B rg) (i : ℕ) : rg.getD i 0 ≤ B :=
  List.getD_le_of_forall_le h.le i

/-- Reading back a freshly updated in-range register of a `RegOk` register file. -/
theorem RegOk.getD_set_self {P : CatalyticCounterProgram} {B v : ℕ} {rg : List ℕ}
    (h : RegOk P B rg) {i : ℕ} (hi : i < P.registers) : (rg.set i v).getD i 0 = v :=
  Cslib.ForMathlib.List.getD_set_self (h.len.symm ▸ hi)

/-- Bundled catalytic-tape update postcondition: equal length, exact updated decoded matrix
register file `S'`, and bit-for-bit preservation beyond `(2 * d + 1) * n * n * m`. -/
structure MatTapeSpec (n d m : ℕ) (cat cat' : List Bool)
    (S' : Fin (2 * d + 1) → Matrix (Fin n) (Fin n) (ZMod (2 ^ m))) : Prop where
  /-- Tape length is preserved. -/
  len : cat'.length = cat.length
  /-- Decoded matrix register file equals `S'`. -/
  mats : decodeMatRegFile 0 n d m cat' = S'
  /-- All catalytic bits at or past `(2 * d + 1) * n * n * m` are untouched. -/
  tail : ∀ idx, (2 * d + 1) * n * n * m ≤ idx → cat'.getD idx false = cat.getD idx false

/-- Reflexivity of `MatTapeSpec`. -/
theorem MatTapeSpec.refl (n d m : ℕ) (cat : List Bool) :
    MatTapeSpec n d m cat cat (decodeMatRegFile 0 n d m cat) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Transitivity of `MatTapeSpec` across two consecutive matrix-register operations. -/
theorem MatTapeSpec.trans {n d m : ℕ} {cat cat₁ cat₂ : List Bool} {S₁ S₂}
    (h₁ : MatTapeSpec n d m cat cat₁ S₁) (h₂ : MatTapeSpec n d m cat₁ cat₂ S₂) :
    MatTapeSpec n d m cat cat₂ S₂ :=
  ⟨h₂.len.trans h₁.len, h₂.mats, fun idx hi => (h₂.tail idx hi).trans (h₁.tail idx hi)⟩

/-- Bit-for-bit catalytic tape equality when `MatTapeSpec` restores the decoded matrices. -/
theorem MatTapeSpec.cat_eq {n d m : ℕ} {cat cat' : List Bool}
    (h : MatTapeSpec n d m cat cat' (decodeMatRegFile 0 n d m cat)) : cat' = cat :=
  cat_eq_of_decodeMatRegFile_eq (base := 0) (n := n) (d := d) (m := m) h.len h.mats
    fun idx _ hidx => h.tail idx (by omega)

/-- Immutable instance and setup registers `0, 1, 2, 4, 5, 6, 8` fixed after setup (`0 → 20`). -/
structure InstanceRegs (I : MatPowThresholdInstance) (rg : List ℕ) : Prop where
  /-- Matrix dimension `I.n` in register `0`. -/
  r0 : rg.getD 0 0 = I.n
  /-- Source row `I.s` in register `1`. -/
  r1 : rg.getD 1 0 = I.s
  /-- Target column `I.t` in register `2`. -/
  r2 : rg.getD 2 0 = I.t
  /-- Threshold exponent `I.thr` in register `4`. -/
  r4 : rg.getD 4 0 = I.thr
  /-- Unary header length `I.headerLen` in register `5`. -/
  r5 : rg.getD 5 0 = I.headerLen
  /-- Squaring depth `Nat.clog 2 I.steps` in register `6`. -/
  r6 : rg.getD 6 0 = Nat.clog 2 I.steps
  /-- Bit width `I.bitWidth` in register `8`. -/
  r8 : rg.getD 8 0 = I.bitWidth

/-- `InstanceRegs` is preserved whenever registers below `k` (with `9 ≤ k`) agree. -/
theorem InstanceRegs.of_eq {I : MatPowThresholdInstance} (k : ℕ) {rg rg' : List ℕ}
    (hk : 9 ≤ k) (heq : ∀ i < k, rg'.getD i 0 = rg.getD i 0) (h : InstanceRegs I rg) :
    InstanceRegs I rg' :=
  ⟨(heq 0 (by omega)).trans h.r0, (heq 1 (by omega)).trans h.r1, (heq 2 (by omega)).trans h.r2,
   (heq 4 (by omega)).trans h.r4, (heq 5 (by omega)).trans h.r5, (heq 6 (by omega)).trans h.r6,
   (heq 8 (by omega)).trans h.r8⟩

/-- Shared register-value upper bounds sufficient for the `matPow` dispatcher and outer loop. -/
structure MatPowBounds (I : MatPowThresholdInstance) (B : ℕ) : Prop where
  /-- Double bit width fits below `B`. -/
  two_bitWidth_le : 2 * I.bitWidth ≤ B
  /-- Base-37 stack ceiling fits below `B`. -/
  pow37_le : 37 ^ (Nat.clog 2 I.steps + 1) ≤ B

/-- `1 ≤ B` from `MatPowBounds I B`. -/
theorem MatPowBounds.one_le {I : MatPowThresholdInstance} {B : ℕ}
    (h : MatPowBounds I B) : 1 ≤ B :=
  (Nat.one_le_pow _ 37 (by decide)).trans h.pow37_le

/-- `2 * Nat.clog 2 I.steps + 2 ≤ B` from `MatPowBounds I B`. -/
theorem MatPowBounds.two_clog_add_le {I : MatPowThresholdInstance} {B : ℕ}
    (h : MatPowBounds I B) : 2 * Nat.clog 2 I.steps + 2 ≤ B := by
  have hpow : Nat.clog 2 I.steps < 37 ^ Nat.clog 2 I.steps :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have h1 : 1 ≤ 37 ^ Nat.clog 2 I.steps := Nat.one_le_pow _ 37 (by decide)
  have h37 := h.pow37_le
  rw [pow_succ] at h37
  omega

/-! ### Reusable `CatalyticCounterProgram` instruction blocks -/

private def matRippleBlock (base ret : ℕ) : List CatInstr :=
  let a := matAddrExpr (reg 18) (reg 22) (reg 23) (reg 27)
  [ .lt (reg 27) (reg 8) (base + 1) ret,
    .catRead a (base + 2) (base + 4) ret,
    .catFlip a (base + 3),
    .lt (const 0) (reg 21) (base + 6) ret,
    .catFlip a (base + 5),
    .lt (const 0) (reg 21) ret (base + 6),
    .assign 27 (add (reg 27) (const 1)) base ]

@[local simp] private theorem length_matRippleBlock (base ret : ℕ) :
    (matRippleBlock base ret).length = 7 := rfl

/-- 18-instruction leaf matrix-addition block starting at `base` and returning to `ret`, adding
`signedOne (reg 21 ≠ 0) * I.toMatrix (ZMod (2 ^ m))` into matrix register `reg 18`. -/
def matLeafBlock (base ret : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 0) (base + 2) ret,
    .assign 23 (const 0) (base + 3),
    .lt (reg 23) (reg 0) (base + 4) (base + 10),
    .assign 24 (const 0) (base + 5),
    .inRead (add (reg 5) (add (mul (const 2) (add (mul (reg 22) (reg 0)) (reg 23))) (reg 24)))
      (base + 6) (base + 7) (base + 7),
    .assign 27 (const 0) (base + 11),
    .lt (reg 24) (const 1) (base + 8) (base + 9),
    .assign 24 (const 1) (base + 5),
    .assign 23 (add (reg 23) (const 1)) (base + 3),
    .assign 22 (add (reg 22) (const 1)) (base + 1) ] ++
  matRippleBlock (base + 11) (base + 7)

/-- Length of `matLeafBlock`. -/
@[simp] theorem length_matLeafBlock (base ret : ℕ) :
    (matLeafBlock base ret).length = 18 := by rfl

/-- 25-instruction matrix multiply-accumulate block starting at `base` and returning to `ret`,
adding `signedOne (reg 21 ≠ 0) * (S reg 19 * S reg 20)` into matrix register `reg 18`. -/
def matAddMulBlock (base ret : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 0) (base + 2) ret,
    .assign 23 (const 0) (base + 3),
    .lt (reg 23) (reg 0) (base + 4) (base + 14),
    .assign 24 (const 0) (base + 5),
    .lt (reg 24) (reg 0) (base + 6) (base + 13),
    .assign 25 (const 0) (base + 7),
    .lt (reg 25) (reg 8) (base + 8) (base + 12),
    .catRead (matAddrExpr (reg 19) (reg 22) (reg 24) (reg 25)) (base + 9) (base + 11) (base + 11),
    .assign 26 (const 0) (base + 10),
    .lt (reg 26) (reg 8) (base + 15) (base + 11),
    .assign 25 (add (reg 25) (const 1)) (base + 7),
    .assign 24 (add (reg 24) (const 1)) (base + 5),
    .assign 23 (add (reg 23) (const 1)) (base + 3),
    .assign 22 (add (reg 22) (const 1)) (base + 1),
    .catRead (matAddrExpr (reg 20) (reg 24) (reg 23) (reg 26)) (base + 16) (base + 17) (base + 17),
    .assign 27 (add (reg 25) (reg 26)) (base + 18),
    .assign 26 (add (reg 26) (const 1)) (base + 10) ] ++
  matRippleBlock (base + 18) (base + 17)

/-- Length of `matAddMulBlock`. -/
@[simp] theorem length_matAddMulBlock (base ret : ℕ) :
    (matAddMulBlock base ret).length = 25 := by rfl

/-! ### Generic `CatalyticCounterProgram` control-flow combinators -/

section ControlFlow

variable {P : CatalyticCounterProgram} {w : List Bool} {B : ℕ}

/-- Conditional branch step resolving the target label directly to `dst`. -/
theorem reaches_lt {lbl onT onF dst : ℕ} {a b : Expr} {regs : List ℕ} {cat : List Bool}
    (hOk : RegOk P B regs) (hi : P.instr lbl = .lt a b onT onF)
    (hdst : (if a.eval regs < b.eval regs then onT else onF) = dst) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩ ⟨dst, regs, cat⟩ :=
  hdst ▸ Reaches.lt hOk.le hOk.len hi

/-- Single register assignment step resolving the assigned value to `v` and preserving `RegOk`. -/
theorem reaches_assign {lbl dst next : ℕ} {e : Expr} {regs : List ℕ} {cat : List Bool}
    (hOk : RegOk P B regs) (hi : P.instr lbl = .assign dst e next) (v : ℕ)
    (hv : e.eval regs = v) (hvB : v ≤ B) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩ ⟨next, regs.set dst v, cat⟩ ∧
      RegOk P B (regs.set dst v) :=
  ⟨hv ▸ Reaches.assign hOk.le hOk.len hi, hOk.set hvB⟩

end ControlFlow

/-! ### Private bitwise matrix-register invariants and loop combinators -/

private abbrev flatAddr : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := flatMatAddr 0
private abbrev entryBits (n m : ℕ) (cat : List Bool) (r u v : ℕ) : Fin m → Bool :=
  flatMatEntryBits 0 n m cat r u v
private abbrev decodeMats (n d m : ℕ) (cat : List Bool) :
    Fin (2 * d + 1) → Matrix (Fin n) (Fin n) (ZMod (2 ^ m)) :=
  decodeMatRegFile 0 n d m cat

private abbrev OnlyDstEntry (n m dst u v : ℕ) (ct ct' : List Bool) : Prop :=
  ∀ idx, (∀ b < m, idx ≠ flatAddr n m dst u v b) → ct'.getD idx false = ct.getD idx false

private structure EntryDelta (n m dst u v : ℕ) (ct ct' : List Bool) (δ : ZMod (2 ^ m)) : Prop where
  len : ct'.length = ct.length
  oth : OnlyDstEntry n m dst u v ct ct'
  val : ofBits (entryBits n m ct' dst u v) = ofBits (entryBits n m ct dst u v) + δ

private theorem EntryDelta.zero {n m dst u v : ℕ} {ct : List Bool} :
    EntryDelta n m dst u v ct ct 0 :=
  ⟨rfl, fun _ _ => rfl, by simp⟩

private theorem EntryDelta.trans {n m dst u v : ℕ} {ct ct₁ ct₂ : List Bool} {δ₁ δ₂ : ZMod (2 ^ m)}
    (h₁ : EntryDelta n m dst u v ct ct₁ δ₁) (h₂ : EntryDelta n m dst u v ct₁ ct₂ δ₂) :
    EntryDelta n m dst u v ct ct₂ (δ₁ + δ₂) :=
  ⟨h₂.len.trans h₁.len, fun idx hi => (h₂.oth idx hi).trans (h₁.oth idx hi),
   by rw [h₂.val, h₁.val, add_assoc]⟩

private structure ArithRegs (n m dst : ℕ) (sgn : Bool) (rg : List ℕ) : Prop where
  r0 : rg.getD 0 0 = n
  r8 : rg.getD 8 0 = m
  r18 : rg.getD 18 0 = dst
  r21 : rg.getD 21 0 = if sgn then 1 else 0

private theorem ArithRegs.of_eq {n m dst : ℕ} (k : ℕ) {sgn : Bool} {rg rg' : List ℕ}
    (hk : 22 ≤ k) (heq : ∀ i < k, rg'.getD i 0 = rg.getD i 0) (h : ArithRegs n m dst sgn rg) :
    ArithRegs n m dst sgn rg' :=
  ⟨(heq 0 (by omega)).trans h.r0, (heq 8 (by omega)).trans h.r8,
   (heq 18 (by omega)).trans h.r18, (heq 21 (by omega)).trans h.r21⟩

private theorem ArithRegs.of_set {n m dst r v : ℕ} {sgn : Bool} {rg : List ℕ}
    (hr : 22 ≤ r) (h : ArithRegs n m dst sgn rg) : ArithRegs n m dst sgn (rg.set r v) :=
  h.of_eq 22 le_rfl fun _ hi => getD_set_ne (by omega)

private structure MulRegs (n m dst regA regB : ℕ) (sgn : Bool) (rg : List ℕ) : Prop extends
    ArithRegs n m dst sgn rg where
  r19 : rg.getD 19 0 = regA
  r20 : rg.getD 20 0 = regB

private theorem MulRegs.of_eq {n m dst regA regB : ℕ} (k : ℕ) {sgn : Bool} {rg rg' : List ℕ}
    (hk : 22 ≤ k) (heq : ∀ i < k, rg'.getD i 0 = rg.getD i 0)
    (h : MulRegs n m dst regA regB sgn rg) : MulRegs n m dst regA regB sgn rg' :=
  ⟨h.toArithRegs.of_eq k hk heq, (heq 19 (by omega)).trans h.r19, (heq 20 (by omega)).trans h.r20⟩

private theorem entryBits_flip_self {n m : ℕ} {cat : List Bool} {r u v p : ℕ}
    (hp : p < m) (hidx : flatAddr n m r u v p < cat.length) :
    entryBits n m (flipBitList cat (flatAddr n m r u v p)) r u v =
      Function.update (entryBits n m cat r u v) ⟨p, hp⟩
        (!(entryBits n m cat r u v ⟨p, hp⟩)) := by
  funext b
  simp only [entryBits, flatMatEntryBits, getD_flipBitList hidx]
  by_cases hb : b.val = p
  · obtain rfl : b = ⟨p, hp⟩ := Fin.ext hb
    simp only [↓reduceIte, Function.update_self]
  · simp only [show flatAddr n m r u v b.val ≠ flatAddr n m r u v p from
      fun h => hb (Nat.add_left_cancel h), ↓reduceIte,
      Function.update_of_ne (show b ≠ ⟨p, hp⟩ from fun h => hb (congrArg Fin.val h)),
      flatMatEntryBits]

private theorem EntryDelta.flipBit {n m dst u v p : ℕ} {cat : List Bool}
    (hp : p < m) (hidx : flatAddr n m dst u v p < cat.length) :
    EntryDelta n m dst u v cat (flipBitList cat (flatAddr n m dst u v p))
      (signedOne (!(entryBits n m cat dst u v ⟨p, hp⟩)) * (2 ^ p : ZMod (2 ^ m))) := by
  refine ⟨length_flipBitList _ _, fun idx hi => by
    simp [-List.getD_eq_getElem?_getD, getD_flipBitList hidx, hi p hp], ?_⟩
  have hr := ofBits_rippleBit m (!(entryBits n m cat dst u v ⟨p, hp⟩)) p (entryBits n m cat dst u v)
  rw [rippleBit, dite_eq_left hp] at hr
  have hne : (entryBits n m cat dst u v ⟨p, hp⟩ == !(entryBits n m cat dst u v ⟨p, hp⟩)) = false :=
    by cases entryBits n m cat dst u v ⟨p, hp⟩ <;> rfl
  simpa only [hne, Bool.false_eq_true, ↓reduceIte, ← entryBits_flip_self hp hidx] using hr

private theorem entryBits_pres_of_onlyDst {n m dst u v r' u' v' : ℕ} {ct ct' : List Bool}
    (hu : u < n) (hv : v < n) (hu' : u' < n) (hv' : v' < n) (hne : r' ≠ dst)
    (hoth : OnlyDstEntry n m dst u v ct ct') :
    entryBits n m ct' r' u' v' = entryBits n m ct r' u' v' :=
  funext fun b => hoth _ fun _ hb' heq => hne (flatMatAddr_inj hu' hv' b.isLt hu hv hb' heq).1

private theorem MatTapeSpec.addEntry {n d m dst u v : ℕ} {hdst : dst < 2 * d + 1}
    {hu : u < n} {hv : v < n} {cat ct ct' : List Bool} {S} {δ : ZMod (2 ^ m)}
    (hS : MatTapeSpec n d m cat ct S) (hd : EntryDelta n m dst u v ct ct' δ) :
    MatTapeSpec n d m cat ct' (Function.update S ⟨dst, hdst⟩
      (S ⟨dst, hdst⟩ + Matrix.of fun a b => if a.val = u ∧ b.val = v then δ else 0)) := by
  refine ⟨hd.len.trans hS.len, ?_, fun idx hidx =>
    (hd.oth idx fun b hb => ne_of_gt ((flatMatAddr_lt hdst hu hv hb).trans_le hidx)).trans
      (hS.tail idx hidx)⟩
  funext r'
  ext a b
  change ofBits (entryBits n m ct' r'.val a.val b.val) = _
  by_cases h : r'.val = dst ∧ a.val = u ∧ b.val = v
  · rcases h with ⟨hr, ha, hb⟩
    have hr' : r' = ⟨dst, hdst⟩ := Fin.ext hr
    subst hr'
    simp [← hS.mats, decodeMatRegFile, hd.val, ha, hb]
  · have heq : entryBits n m ct' r'.val a.val b.val = entryBits n m ct r'.val a.val b.val :=
      funext fun bit => hd.oth _ fun b' hb' heq =>
        let ⟨h1, h2, h3, _⟩ := flatMatAddr_inj a.isLt b.isLt bit.isLt hu hv hb' heq
        h ⟨h1, h2, h3⟩
    have hcur : ofBits (entryBits n m ct r'.val a.val b.val) = S r' a b :=
      congrFun (congrFun (congrFun hS.mats r') a) b
    rw [heq, hcur]
    by_cases hr : r' = ⟨dst, hdst⟩ <;> simp_all

section MatrixBlocks

variable {P : CatalyticCounterProgram} {w : List Bool} {B : ℕ}

private theorem mp_forLoop {lInit lHead lBody lInc lExit idxReg boundReg bound : ℕ}
    (hInit : P.instr lInit = .assign idxReg (const 0) lHead)
    (hHead : P.instr lHead = .lt (reg idxReg) (reg boundReg) lBody lExit)
    (hInc : P.instr lInc = .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hidx : idxReg < P.registers) (hbLt : boundReg < idxReg)
    (CatInv : ℕ → List Bool → Prop) (regs : List ℕ) (cat : List Bool)
    (hOk : RegOk P B regs) (hbd : regs.getD boundReg 0 = bound) (hC0 : CatInv 0 cat)
    (hbody : ∀ k < bound, ∀ rg ct, RegOk P B rg →
      (∀ i < idxReg, rg.getD i 0 = regs.getD i 0) → rg.getD idxReg 0 = k → CatInv k ct →
      ∃ rg1 ct1,
        P.Reaches w (P.Running B) ⟨lBody, rg, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        RegOk P B rg1 ∧ (∀ i ≤ idxReg, rg1.getD i 0 = rg.getD i 0) ∧ CatInv (k + 1) ct1) :
    ∃ rg' ct',
      P.Reaches w (P.Running B) ⟨lInit, regs, cat⟩ ⟨lExit, rg', ct'⟩ ∧
      RegOk P B rg' ∧ (∀ i < idxReg, rg'.getD i 0 = regs.getD i 0) ∧ CatInv bound ct' := by
  obtain ⟨rg', ct', hrun, hB', hlen', hreg', hC'⟩ :=
    Reaches.forLoop_init (P := P) (w := w) (B := B) hInit hHead hInc hidx (hbd ▸ hOk.getD_le _)
      (fun k rg ct => (∀ i < idxReg, rg.getD i 0 = regs.getD i 0) ∧ CatInv k ct)
      (fun _ _ _ _ ⟨hr, hc⟩ => ⟨fun i hi => (getD_set_ne (by omega)).trans (hr i hi), hc⟩)
      (fun _ _ _ _ ⟨hr, _⟩ => by simp only [eval_reg, hr boundReg hbLt, hbd])
      (fun k hk rg ct hBg hlg hix ⟨hr, hc⟩ => by
        obtain ⟨rg1, ct1, hb, hOk1, hreg1, hc1⟩ := hbody k hk rg ct ⟨hBg, hlg⟩ hr hix hc
        exact ⟨rg1, ct1, hb, hOk1.le, hOk1.len, (hreg1 idxReg le_rfl).trans hix,
          fun i hi => (hreg1 i (by omega)).trans (hr i hi), hc1⟩)
      regs cat hOk.le hOk.len ⟨fun _ _ => rfl, hC0⟩
  exact ⟨rg', ct', hrun, ⟨hB', hlen'⟩, hreg', hC'⟩

private theorem mp_forLoop_dstSum
    {n m dst u v lInit lHead lBody lInc lExit idxReg boundReg bound : ℕ}
    (hInit : P.instr lInit = .assign idxReg (const 0) lHead)
    (hHead : P.instr lHead = .lt (reg idxReg) (reg boundReg) lBody lExit)
    (hInc : P.instr lInc = .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hidx : idxReg < P.registers) (hbLt : boundReg < idxReg)
    (term : Fin bound → ZMod (2 ^ m)) (rg : List ℕ) (ct : List Bool)
    (hOk : RegOk P B rg) (hbd : rg.getD boundReg 0 = bound)
    (hbody : ∀ (k : ℕ) (hk : k < bound) (rg0 : List ℕ) (ct0 : List Bool), RegOk P B rg0 →
      (∀ i < idxReg, rg0.getD i 0 = rg.getD i 0) → rg0.getD idxReg 0 = k →
      ct0.length = ct.length → OnlyDstEntry n m dst u v ct ct0 →
      ∃ rg1 ct1,
        P.Reaches w (P.Running B) ⟨lBody, rg0, ct0⟩ ⟨lInc, rg1, ct1⟩ ∧
        RegOk P B rg1 ∧ (∀ i ≤ idxReg, rg1.getD i 0 = rg0.getD i 0) ∧
        EntryDelta n m dst u v ct0 ct1 (term ⟨k, hk⟩)) :
    ∃ rg' ct',
      P.Reaches w (P.Running B) ⟨lInit, rg, ct⟩ ⟨lExit, rg', ct'⟩ ∧
      RegOk P B rg' ∧ (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) ∧
      EntryDelta n m dst u v ct ct' (∑ k : Fin bound, term k) := by
  let tNat (k : ℕ) : ZMod (2 ^ m) := if h : k < bound then term ⟨k, h⟩ else 0
  obtain ⟨rg', ct', hrun, hOk', hreg', hd'⟩ :=
    mp_forLoop (P := P) (w := w) (B := B) hInit hHead hInc hidx hbLt
      (fun k ct' => EntryDelta n m dst u v ct ct' (∑ j ∈ Finset.range k, tNat j))
      rg ct hOk hbd (by simpa using EntryDelta.zero)
      (fun k hk rg0 ct0 hOk0 hlt hidx0 hd0 => by
        obtain ⟨rg1, ct1, hb, hOk1, hreg1, hd1⟩ := hbody k hk rg0 ct0 hOk0 hlt hidx0 hd0.len hd0.oth
        refine ⟨rg1, ct1, hb, hOk1, hreg1, ?_⟩
        simpa [Finset.sum_range_succ, tNat, hk] using hd0.trans hd1)
  refine ⟨rg', ct', hrun, hOk', hreg', hd'.len, hd'.oth, ?_⟩
  rw [hd'.val, ← Fin.sum_univ_eq_sum_range]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => dite_eq_left j.isLt)

private theorem mp_catRead_entryBit {n d m dst regX u v r c b l lT lF lO : ℕ} {e : Expr}
    (hregX : regX < 2 * d + 1) (hr : r < n) (hc : c < n) (hb : b < m)
    (hu : u < n) (hv : v < n) (hne : regX ≠ dst) {rg : List ℕ} {ct ct0 : List Bool}
    (hOk : RegOk P B rg) (hi : P.instr l = .catRead e lT lF lO)
    (he : e.eval rg = flatAddr n m regX r c b)
    (hclen : (2 * d + 1) * n * n * m ≤ ct0.length) (hoth : OnlyDstEntry n m dst u v ct ct0) :
    P.Reaches w (P.Running B) ⟨l, rg, ct0⟩
      ⟨if entryBits n m ct regX r c ⟨b, hb⟩ then lT else lF, rg, ct0⟩ := by
  have hlt : flatAddr n m regX r c b < ct0.length := (flatMatAddr_lt hregX hr hc hb).trans_le hclen
  have hbitEq := congrFun (entryBits_pres_of_onlyDst hu hv hr hc hne hoth) ⟨b, hb⟩
  have hs := Reaches.catRead (P := P) (w := w) (cat := ct0) hOk.le hOk.len hi
  have hget : ct0[flatAddr n m regX r c b]? = some (entryBits n m ct regX r c ⟨b, hb⟩) := by
    rw [← hbitEq]
    simp [entryBits, flatMatEntryBits, List.getD_eq_getElem?_getD, hlt]
  rw [he, hget] at hs
  cases h : entryBits n m ct regX r c ⟨b, hb⟩ <;>
    simpa only [h, Bool.false_eq_true, ↓reduceIte] using hs

/-! ### Correctness of `matRippleBlock`, `matLeafBlock`, and `matAddMulBlock` -/

private theorem reaches_matRippleBlock {base ret n d m dst u v : ℕ} (hregP : 28 ≤ P.registers)
    (hcode : P.CodeAt base (matRippleBlock base ret)) (hdst : dst < 2 * d + 1) (hu : u < n)
    (hv : v < n) (sgn : Bool) (p : ℕ) (regs : List ℕ) (cat : List Bool) (hOk : RegOk P B regs)
    (hA : ArithRegs n m dst sgn regs) (h22 : regs.getD 22 0 = u) (h23 : regs.getD 23 0 = v)
    (h27 : regs.getD 27 0 = p) (hclen : (2 * d + 1) * n * n * m ≤ cat.length) :
    ∃ regs' cat',
      P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
      RegOk P B regs' ∧ (∀ i ≠ 27, regs'.getD i 0 = regs.getD i 0) ∧
      EntryDelta n m dst u v cat cat' (signedOne sgn * (2 ^ p : ZMod (2 ^ m))) := by
  let a := matAddrExpr (reg 18) (reg 22) (reg 23) (reg 27)
  induction hrem : m - p generalizing p regs cat with
  | zero =>
    have hge : ¬ p < m := by omega
    refine ⟨regs, cat, reaches_lt hOk (hcode 0 (by simp))
      (by simp only [eval_reg, h27, hA.r8, hge, ↓reduceIte]), hOk, fun _ _ => rfl, rfl,
      fun _ _ => rfl, ?_⟩
    simpa [rippleBit, hge] using (ofBits_rippleBit m sgn p (entryBits n m cat dst u v)).symm
  | succ rem ih =>
    have hpm : p < m := by omega
    have haddr_lt : flatAddr n m dst u v p < cat.length :=
      (flatMatAddr_lt hdst hu hv hpm).trans_le hclen
    let oldBit := entryBits n m cat dst u v ⟨p, hpm⟩
    let cat1 := flipBitList cat (flatAddr n m dst u v p)
    have hflip := EntryDelta.flipBit hpm haddr_lt
    have ha : a.eval regs = flatAddr n m dst u v p := by
      simp only [a, eval_matAddrExpr, eval_reg, flatAddr, hA.r0, hA.r8, hA.r18, h22, h23, h27]
    have hs0 := reaches_lt (w := w) (cat := cat) hOk (hcode 0 (by simp)) (dst := base + 1)
      (by simp only [eval_reg, h27, hA.r8, hpm, ↓reduceIte])
    have hs1 := Reaches.catRead (P := P) (w := w) (cat := cat) hOk.le hOk.len (hcode 1 (by simp))
    rw [ha, show cat[flatAddr n m dst u v p]? = some oldBit by
      simp [oldBit, flatMatEntryBits, List.getD_eq_getElem?_getD, haddr_lt]] at hs1
    have hfl {k lT lF : ℕ} (hf : P.instr (base + k) = .catFlip a (base + k + 1))
        (hl : P.instr (base + k + 1) = .lt (const 0) (reg 21) lT lF) :=
      (ha ▸ Reaches.catFlip (P := P) (w := w) (cat := cat) hOk.le hOk.len hf).trans
        (Reaches.lt (P := P) (w := w) (cat := cat1) hOk.le hOk.len hl)
    have hstep : P.Reaches w (P.Running B) ⟨base, regs, cat⟩
        ⟨if oldBit = sgn then base + 6 else ret, regs, cat1⟩ := by
      cases hold : oldBit <;> simp only [hold] at hs1
      · cases sgn <;> simpa only [eval_const, eval_reg, hA.r21, Bool.false_eq_true, ↓reduceIte,
          Nat.lt_irrefl, Nat.zero_lt_one, Nat.add_zero] using
          (hs0.trans hs1).trans (hfl (hcode 4 (by simp)) (hcode 5 (by simp)))
      · cases sgn <;> simpa only [eval_const, eval_reg, hA.r21, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte, Nat.lt_irrefl, Nat.zero_lt_one, Nat.add_zero] using
          (hs0.trans hs1).trans (hfl (hcode 2 (by simp)) (hcode 3 (by simp)))
    by_cases hcont : oldBit = sgn
    · simp only [hcont, ↓reduceIte] at hstep
      have hmB : m ≤ B := hA.r8 ▸ hOk.getD_le 8
      obtain ⟨hs6, hOk1⟩ := reaches_assign (w := w) (cat := cat1) hOk (hcode 6 (by simp)) (p + 1)
        (by simp only [eval_add, eval_reg, eval_const, h27]) (by omega)
      obtain ⟨regs', cat', hrest, hOk', hreg', hd'⟩ :=
        ih (p + 1) _ cat1 hOk1 (hA.of_set (by decide)) ((getD_set_ne (by decide)).trans h22)
          ((getD_set_ne (by decide)).trans h23) (hOk.getD_set_self (by omega))
          ((length_flipBitList _ _).symm ▸ hclen) (by omega)
      exact ⟨regs', cat', (hstep.trans hs6).trans hrest, hOk',
        fun i hi => (hreg' i hi).trans (getD_set_ne hi.symm),
        (by cases sgn <;> simp only [hcont, Bool.not_false, Bool.not_true, signedOne_false,
          signedOne_true, pow_succ] <;> ring :
          signedOne (!oldBit) * (2 ^ p : ZMod (2 ^ m)) + signedOne sgn * 2 ^ (p + 1) =
            signedOne sgn * 2 ^ p) ▸ hflip.trans hd'⟩
    · simp only [hcont, ↓reduceIte] at hstep
      exact ⟨regs, cat1, hstep, hOk, fun _ _ => rfl,
        (by cases hold : oldBit <;> cases sgn <;> simp_all :
          signedOne (!oldBit) * (2 ^ p : ZMod (2 ^ m)) = signedOne sgn * 2 ^ p) ▸ hflip⟩

/-- Shared 2D `(u, v)` matrix-entry accumulation loop (`idxReg = 22, 23`, bound `reg 0 = n`). -/
private theorem reaches_matrixAddLoop
    {n d m dst lUInit lUHead lUBody lUInc lUExit lVHead lVBody lVInc : ℕ}
    (hregP : 28 ≤ P.registers)
    (hUInit : P.instr lUInit = .assign 22 (const 0) lUHead)
    (hUHead : P.instr lUHead = .lt (reg 22) (reg 0) lUBody lUExit)
    (hUInc : P.instr lUInc = .assign 22 (add (reg 22) (const 1)) lUHead)
    (hVInit : P.instr lUBody = .assign 23 (const 0) lVHead)
    (hVHead : P.instr lVHead = .lt (reg 23) (reg 0) lVBody lUInc)
    (hVInc : P.instr lVInc = .assign 23 (add (reg 23) (const 1)) lVHead)
    (hdst : dst < 2 * d + 1) (M : Matrix (Fin n) (Fin n) (ZMod (2 ^ m)))
    (regs : List ℕ) (cat : List Bool) (hOk : RegOk P B regs) (h0 : regs.getD 0 0 = n)
    (hEntry : ∀ (u v : ℕ) (hu : u < n) (hv : v < n) (rg : List ℕ) (ct : List Bool),
      RegOk P B rg → (∀ i < 22, rg.getD i 0 = regs.getD i 0) →
      rg.getD 22 0 = u → rg.getD 23 0 = v → ct.length = cat.length →
      (∀ r' : Fin (2 * d + 1), r'.val ≠ dst → decodeMats n d m ct r' = decodeMats n d m cat r') →
      ∃ rg1 ct1,
        P.Reaches w (P.Running B) ⟨lVBody, rg, ct⟩ ⟨lVInc, rg1, ct1⟩ ∧
        RegOk P B rg1 ∧ (∀ i < 24, rg1.getD i 0 = rg.getD i 0) ∧
        EntryDelta n m dst u v ct ct1 (M ⟨u, hu⟩ ⟨v, hv⟩)) :
    ∃ regs' cat',
      P.Reaches w (P.Running B) ⟨lUInit, regs, cat⟩ ⟨lUExit, regs', cat'⟩ ∧
      RegOk P B regs' ∧ (∀ i < 22, regs'.getD i 0 = regs.getD i 0) ∧
      MatTapeSpec n d m cat cat'
        (Function.update (decodeMats n d m cat) ⟨dst, hdst⟩
          (decodeMats n d m cat ⟨dst, hdst⟩ + M)) := by
  let S0 := decodeMats n d m cat
  let part (u v : ℕ) : Matrix (Fin n) (Fin n) (ZMod (2 ^ m)) :=
    Matrix.of fun a b => if a.val < u ∨ a.val = u ∧ b.val < v then M a b else 0
  let inv (u v : ℕ) (ct : List Bool) :=
    MatTapeSpec n d m cat ct (Function.update S0 ⟨dst, hdst⟩ (S0 ⟨dst, hdst⟩ + part u v))
  have hpart0 : part 0 0 = 0 := Matrix.ext fun _ _ => by simp [part]
  have hpartN : part n 0 = M := Matrix.ext fun a _ => by simp [part, a.isLt]
  have hpartRow (u : ℕ) : part u n = part (u + 1) 0 := Matrix.ext fun a b => by
    simp only [part, Matrix.of_apply, Nat.not_lt_zero, and_false, or_false]
    exact if_congr (by omega) rfl rfl
  obtain ⟨regs', cat', hout, hOk', hreg', htape'⟩ :=
    mp_forLoop hUInit hUHead hUInc (by omega) (by decide) (fun u => inv u 0) regs cat hOk h0
      (by simpa only [inv, hpart0, add_zero, Function.update_eq_self] using MatTapeSpec.refl ..)
      (fun u hu rg ct hOku hlt22 h22 hCu => by
        obtain ⟨rg1, ct1, hvRun, hOk1, hlt23, hCv⟩ :=
          mp_forLoop hVInit hVHead hVInc (by omega) (by decide) (inv u) rg ct hOku
            ((hlt22 0 (by decide)).trans h0) hCu
            (fun v hv rgV ctV hOkv hlt23V h23 hSv => by
              have hpres (r' : Fin (2 * d + 1)) (hne : r'.val ≠ dst) :
                  decodeMats n d m ctV r' = S0 r' := by
                rw [show decodeMats n d m ctV = _ from hSv.mats,
                  Function.update_of_ne (fun h => hne (congrArg Fin.val h))]
              obtain ⟨rg2, ct2, hent, hOk2, hlt24, hd2⟩ :=
                hEntry u v hu hv rgV ctV hOkv
                  (fun i hi => (hlt23V i (by omega)).trans (hlt22 i hi))
                  ((hlt23V 22 (by decide)).trans h22) h23 hSv.len hpres
              refine ⟨rg2, ct2, hent, hOk2, fun i hi => hlt24 i (by omega), ?_⟩
              have hstepM : part u v + (Matrix.of fun a b =>
                  if a.val = u ∧ b.val = v then M ⟨u, hu⟩ ⟨v, hv⟩ else 0) = part u (v + 1) :=
                Matrix.ext fun a b => by
                  by_cases hab : a.val = u ∧ b.val = v
                  · obtain rfl : a = ⟨u, hu⟩ := Fin.ext hab.1
                    obtain rfl : b = ⟨v, hv⟩ := Fin.ext hab.2
                    simp [part]
                  · simp only [part, Matrix.add_apply, Matrix.of_apply, hab, ↓reduceIte, add_zero]
                    exact if_congr (by omega) rfl rfl
              simpa only [inv, Function.update_idem, Function.update_self, add_assoc, hstepM]
                using hSv.addEntry (hdst := hdst) (hu := hu) (hv := hv) hd2)
        exact ⟨rg1, ct1, hvRun, hOk1, fun i hi => hlt23 i (by omega),
          by simpa only [inv, hpartRow u] using hCv⟩)
  exact ⟨regs', cat', hout, hOk', hreg', by simpa only [inv, hpartN] using htape'⟩

section LeafHelpers

variable (I : MatPowThresholdInstance) {base ret d m dst u v : ℕ}
  (hregP : 28 ≤ P.registers) (hcode : P.CodeAt base (matLeafBlock base ret))
  (hdst : dst < 2 * d + 1) (hu : u < I.n) (hv : v < I.n)

include hregP hcode hdst in
private theorem reaches_leafBitStep {lA lN : ℕ} (sgn : Bool) (c : Fin 2)
    (hiA : P.instr lA = .assign 24 (const c.val) (base + 5)) (hcB : c.val ≤ B)
    (hlN : (if c.val < 1 then base + 8 else base + 9) = lN)
    (rg : List ℕ) (ct : List Bool) (hOk : RegOk P B rg) (hA : ArithRegs I.n m dst sgn rg)
    (h5 : rg.getD 5 0 = I.headerLen) (h22 : rg.getD 22 0 = u) (h23 : rg.getD 23 0 = v)
    (hCI : (2 * d + 1) * I.n * I.n * m ≤ ct.length) :
    ∃ rg1 ct1,
      P.Reaches I.encode (P.Running B) ⟨lA, rg, ct⟩ ⟨lN, rg1, ct1⟩ ∧
      RegOk P B rg1 ∧ (∀ i < 24, rg1.getD i 0 = rg.getD i 0) ∧
      EntryDelta I.n m dst u v ct ct1
        (if decide (c.val < (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val) then signedOne sgn else 0) := by
  obtain ⟨hsA, hOk0⟩ := reaches_assign (w := I.encode) (cat := ct) hOk hiA c.val rfl hcB
  have h5' : (rg.set 24 c.val).getD 5 0 = I.headerLen := (getD_set_ne (by decide)).trans h5
  have h22' : (rg.set 24 c.val).getD 22 0 = u := (getD_set_ne (by decide)).trans h22
  have h23' : (rg.set 24 c.val).getD 23 0 = v := (getD_set_ne (by decide)).trans h23
  have h24' : (rg.set 24 c.val).getD 24 0 = c.val := hOk.getD_set_self (by omega)
  have hA0 := hA.of_set (r := 24) (v := c.val) (by decide)
  have hs5 := Reaches.inRead (P := P) (w := I.encode) (cat := ct) hOk0.le hOk0.len
    (hcode 5 (by simp))
  have haddr : (add (reg 5) (add (mul (const 2) (add (mul (reg 22) (reg 0)) (reg 23)))
      (reg 24))).eval (rg.set 24 c.val) = I.headerLen + (2 * (u * I.n + v) + c.val) := by
    simp only [eval_add, eval_mul, eval_reg, eval_const, h5', h22', hA0.r0, h23', h24']
  rw [haddr, I.getElem?_encode_entry ⟨u, hu⟩ ⟨v, hv⟩ c] at hs5
  cases hbit : decide (c.val < (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val)
  · simp only [hbit] at hs5
    have hs7 := reaches_lt (w := I.encode) (cat := ct) hOk0 (hcode 7 (by simp)) (dst := lN)
      (by simp only [eval_reg, eval_const, h24', hlN])
    exact ⟨_, ct, (hsA.trans hs5).trans hs7, hOk0, fun _ hi => getD_set_ne (by omega),
      by simpa using EntryDelta.zero⟩
  · simp only [hbit] at hs5
    obtain ⟨hs6, hOk6⟩ := reaches_assign (w := I.encode) (cat := ct) hOk0 (hcode 6 (by simp)) 0
      rfl (Nat.zero_le _)
    have hripCode := (CatalyticCounterProgram.codeAt_append.mp hcode).2
    obtain ⟨rgB, ctB, hrip, hOkB, hregB, hdB⟩ :=
      reaches_matRippleBlock (w := I.encode) hregP hripCode hdst hu hv sgn 0 _ ct hOk6
        (hA0.of_set (by decide)) ((getD_set_ne (by decide)).trans h22')
        ((getD_set_ne (by decide)).trans h23') (hOk0.getD_set_self (by omega)) hCI
    have hs7 := reaches_lt (w := I.encode) (cat := ctB) hOkB (hcode 7 (by simp)) (dst := lN)
      (by simp only [eval_reg, eval_const, hregB 24 (by decide),
        getD_set_ne (show 27 ≠ 24 by decide), h24', hlN])
    exact ⟨rgB, ctB, (((hsA.trans hs5).trans hs6).trans hrip).trans hs7, hOkB,
      fun i hi => (hregB i (by omega)).trans ((getD_set_ne (by omega)).trans
        (getD_set_ne (by omega))), by simpa using hdB⟩

include hregP hcode hdst in
private theorem reaches_leafEntry (h1B : 1 ≤ B) (sgn : Bool) (rg : List ℕ) (ct : List Bool)
    (hOk : RegOk P B rg) (hA : ArithRegs I.n m dst sgn rg)
    (h5 : rg.getD 5 0 = I.headerLen) (h22 : rg.getD 22 0 = u) (h23 : rg.getD 23 0 = v)
    (hCI : (2 * d + 1) * I.n * I.n * m ≤ ct.length) :
    ∃ rgB ctB,
      P.Reaches I.encode (P.Running B) ⟨base + 4, rg, ct⟩ ⟨base + 9, rgB, ctB⟩ ∧
      RegOk P B rgB ∧ (∀ i < 24, rgB.getD i 0 = rg.getD i 0) ∧
      EntryDelta I.n m dst u v ct ctB
        (signedOne sgn * I.toMatrix (ZMod (2 ^ m)) ⟨u, hu⟩ ⟨v, hv⟩) := by
  obtain ⟨rgA, ctA, hb0, hOkA, hregA, hdA⟩ :=
    reaches_leafBitStep I hregP hcode hdst hu hv sgn 0 (hcode 4 (by simp)) (Nat.zero_le _) rfl
      rg ct hOk hA h5 h22 h23 hCI
  obtain ⟨rgB, ctB, hb1, hOkB, hregB, hdB⟩ :=
    reaches_leafBitStep I hregP hcode hdst hu hv sgn 1 (hcode 8 (by simp)) h1B rfl
      rgA ctA hOkA (hA.of_eq 24 (by decide) hregA) ((hregA 5 (by decide)).trans h5)
      ((hregA 22 (by decide)).trans h22) ((hregA 23 (by decide)).trans h23) (hdA.len.symm ▸ hCI)
  have hsum : (if decide (0 < (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val) then signedOne sgn else 0) +
      (if decide (1 < (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val) then signedOne sgn else 0) =
      signedOne sgn * I.toMatrix (ZMod (2 ^ m)) ⟨u, hu⟩ ⟨v, hv⟩ := by
    simp only [MatPowThresholdInstance.toMatrix, Matrix.of_apply]
    have he := (I.entry ⟨u, hu⟩ ⟨v, hv⟩).isLt
    rcases hval : (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val with _ | _ | _ | k <;> simp [mul_two]
    omega
  exact ⟨rgB, ctB, hb0.trans hb1, hOkB, fun i hi => (hregB i hi).trans (hregA i hi),
    hsum ▸ hdA.trans hdB⟩

end LeafHelpers

/-- Leaf matrix-addition block specification (`base → ret`): adds
`signedOne sgn * I.toMatrix (ZMod (2 ^ I.bitWidth))` into matrix register `dst`, preserving
registers `< 22` and satisfying `MatTapeSpec`. -/
theorem reaches_matLeafBlock (I : MatPowThresholdInstance) {base ret d dst : ℕ}
    (hregP : 28 ≤ P.registers) (hcode : P.CodeAt base (matLeafBlock base ret))
    (hdst : dst < 2 * d + 1) (sgn : Bool) (regs : List ℕ) (cat : List Bool)
    (hOk : RegOk P B regs) (hI : InstanceRegs I regs) (h18 : regs.getD 18 0 = dst)
    (h21 : regs.getD 21 0 = if sgn then 1 else 0)
    (hclen : (2 * d + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    ∃ regs' cat',
      P.Reaches I.encode (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
      RegOk P B regs' ∧ (∀ i < 22, regs'.getD i 0 = regs.getD i 0) ∧
      MatTapeSpec I.n d I.bitWidth cat cat'
        (Function.update (decodeMatRegFile 0 I.n d I.bitWidth cat) ⟨dst, hdst⟩
          (decodeMatRegFile 0 I.n d I.bitWidth cat ⟨dst, hdst⟩ +
            signedOne sgn * I.toMatrix (ZMod (2 ^ I.bitWidth)))) := by
  have h1B : 1 ≤ B := I.n_pos.trans_le (hI.r0 ▸ hOk.getD_le 0)
  have hA : ArithRegs I.n I.bitWidth dst sgn regs := ⟨hI.r0, hI.r8, h18, h21⟩
  exact reaches_matrixAddLoop (w := I.encode) (B := B) hregP
    (hcode 0 (by simp)) (hcode 1 (by simp)) (hcode 10 (by simp))
    (hcode 2 (by simp)) (hcode 3 (by simp)) (hcode 9 (by simp))
    hdst (signedOne sgn * I.toMatrix (ZMod (2 ^ I.bitWidth))) regs cat hOk hI.r0
    fun u v hu hv rg ct hOkg hlt h22 h23 hcl _ => by
      obtain ⟨rgB, ctB, hent, hOkB, hregB, hdB⟩ :=
        reaches_leafEntry I hregP hcode hdst hu hv h1B sgn rg ct hOkg
          (hA.of_eq 22 le_rfl hlt) ((hlt 5 (by decide)).trans hI.r5) h22 h23 (hcl.symm ▸ hclen)
      refine ⟨rgB, ctB, hent, hOkB, hregB, ?_⟩
      cases sgn <;> simpa [signedOne] using hdB

section AddMulHelpers

variable {base ret n d m dst regA regB u v : ℕ}
  (hregP : 28 ≤ P.registers) (hcode : P.CodeAt base (matAddMulBlock base ret))
  (hdst : dst < 2 * d + 1) (ha : regA < 2 * d + 1) (hb : regB < 2 * d + 1)
  (hda : dst ≠ regA) (hdb : dst ≠ regB) (hm2B : 2 * m ≤ B) (sgn : Bool) (hu : u < n) (hv : v < n)

include hregP hcode hdst hb hdb hm2B hu hv in
private theorem reaches_addMul_loopBJ {wk bi : ℕ} (hwk : wk < n) (hbi : bi < m)
    (rg : List ℕ) (ct : List Bool) (hOk : RegOk P B rg) (hM : MulRegs n m dst regA regB sgn rg)
    (h22 : rg.getD 22 0 = u) (h23 : rg.getD 23 0 = v) (h24 : rg.getD 24 0 = wk)
    (h25 : rg.getD 25 0 = bi) (hclen : (2 * d + 1) * n * n * m ≤ ct.length) :
    ∃ rg' ct',
      P.Reaches w (P.Running B) ⟨base + 9, rg, ct⟩ ⟨base + 11, rg', ct'⟩ ∧
      RegOk P B rg' ∧ (∀ i < 26, rg'.getD i 0 = rg.getD i 0) ∧
      EntryDelta n m dst u v ct ct'
        (∑ j : Fin m, if entryBits n m ct regB wk v j = true then
          signedOne sgn * (2 ^ (bi + j.val) : ZMod (2 ^ m)) else 0) :=
  mp_forLoop_dstSum (P := P) (w := w) (B := B)
    (hcode 9 (by simp)) (hcode 10 (by simp)) (hcode 17 (by simp)) (by omega) (by decide)
    (fun j => if entryBits n m ct regB wk v j = true then
      signedOne sgn * (2 ^ (bi + j.val) : ZMod (2 ^ m)) else 0)
    rg ct hOk hM.r8 fun bj hbjm rg0 ct0 hOk0 hlt26 h26 hcl0 hoth0 => by
      have hM0 := hM.of_eq 26 (by decide) hlt26
      have hs15 := mp_catRead_entryBit (w := w) hb hwk hv hbjm hu hv hdb.symm hOk0
        (hcode 15 (by simp)) (by simp only [eval_matAddrExpr, eval_reg, flatAddr,
          hM0.r0, hM0.r8, hM0.r20, (hlt26 23 (by decide)).trans h23,
          (hlt26 24 (by decide)).trans h24, h26]) (hcl0.symm ▸ hclen) hoth0
      cases hbb : entryBits n m ct regB wk v ⟨bj, hbjm⟩
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hs15 ⊢
        exact ⟨rg0, ct0, hs15, hOk0, fun _ _ => rfl, EntryDelta.zero⟩
      · simp only [hbb, ↓reduceIte] at hs15 ⊢
        obtain ⟨hs16, hOk1⟩ := reaches_assign (w := w) (cat := ct0) hOk0 (hcode 16 (by simp))
          (bi + bj) (by simp only [eval_add, eval_reg, (hlt26 25 (by decide)).trans h25, h26])
          (by omega)
        have hripCode := (CatalyticCounterProgram.codeAt_append.mp hcode).2
        obtain ⟨rg1, ct1, hrip, hOk2, hreg2, hd2⟩ :=
          reaches_matRippleBlock (w := w) hregP hripCode hdst hu hv sgn (bi + bj) _ ct0
            hOk1 (hM0.toArithRegs.of_set (by decide))
            ((getD_set_ne (by decide)).trans ((hlt26 22 (by decide)).trans h22))
            ((getD_set_ne (by decide)).trans ((hlt26 23 (by decide)).trans h23))
            (hOk0.getD_set_self (by omega)) (hcl0.symm ▸ hclen)
        exact ⟨rg1, ct1, (hs15.trans hs16).trans hrip, hOk2,
          fun i hi => (hreg2 i (by omega)).trans (getD_set_ne (by omega)), hd2⟩

include hregP hcode hdst ha hb hda hdb hm2B hu hv in
private theorem reaches_addMul_loopBI {wk : ℕ} (hwk : wk < n)
    (rg : List ℕ) (ct : List Bool) (hOk : RegOk P B rg) (hM : MulRegs n m dst regA regB sgn rg)
    (h22 : rg.getD 22 0 = u) (h23 : rg.getD 23 0 = v) (h24 : rg.getD 24 0 = wk)
    (hclen : (2 * d + 1) * n * n * m ≤ ct.length) :
    ∃ rg' ct',
      P.Reaches w (P.Running B) ⟨base + 6, rg, ct⟩ ⟨base + 12, rg', ct'⟩ ∧
      RegOk P B rg' ∧ (∀ i < 25, rg'.getD i 0 = rg.getD i 0) ∧
      EntryDelta n m dst u v ct ct'
        (signedOne sgn *
          (ofBits (entryBits n m ct regA u wk) * ofBits (entryBits n m ct regB wk v))) := by
  obtain ⟨rg', ct', hrun, hOk', hreg', hd'⟩ :=
    mp_forLoop_dstSum (P := P) (w := w) (B := B)
      (hcode 6 (by simp)) (hcode 7 (by simp)) (hcode 11 (by simp)) (by omega) (by decide)
      (fun bi => if entryBits n m ct regA u wk bi then
        signedOne sgn * ((2 ^ bi.val : ZMod (2 ^ m)) * ofBits (entryBits n m ct regB wk v)) else 0)
      rg ct hOk hM.r8 fun bi hbim rg0 ct0 hOk0 hlt25 h25 hcl0 hoth0 => by
        have hM0 := hM.of_eq 25 (by decide) hlt25
        have hs8 := mp_catRead_entryBit (w := w) ha hu hwk hbim hu hv hda.symm hOk0
          (hcode 8 (by simp)) (by simp only [eval_matAddrExpr, eval_reg, flatAddr,
            hM0.r0, hM0.r8, hM0.r19, (hlt25 22 (by decide)).trans h22,
            (hlt25 24 (by decide)).trans h24, h25]) (hcl0.symm ▸ hclen) hoth0
        cases hab : entryBits n m ct regA u wk ⟨bi, hbim⟩
        · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hs8 ⊢
          exact ⟨rg0, ct0, hs8, hOk0, fun _ _ => rfl, EntryDelta.zero⟩
        · simp only [hab, ↓reduceIte] at hs8 ⊢
          obtain ⟨rg1, ct1, hbj, hOk1, hreg1, hd1⟩ :=
            reaches_addMul_loopBJ hregP hcode hdst hb hdb hm2B sgn hu hv hwk hbim rg0 ct0 hOk0 hM0
              ((hlt25 22 (by decide)).trans h22) ((hlt25 23 (by decide)).trans h23)
              ((hlt25 24 (by decide)).trans h24) h25 (hcl0.symm ▸ hclen)
          refine ⟨rg1, ct1, hs8.trans hbj, hOk1, fun i hi => hreg1 i (by omega),
            hd1.len, hd1.oth, ?_⟩
          rw [hd1.val, entryBits_pres_of_onlyDst hu hv hwk hv hdb.symm hoth0]
          congr 1
          simp only [ofBits, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            cases entryBits n m ct regB wk v j <;> simp [pow_add]
  refine ⟨rg', ct', hrun, hOk', hreg', hd'.len, hd'.oth, ?_⟩
  rw [hd'.val]
  congr 1
  conv_rhs => rw [ofBits, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by cases entryBits n m ct regA u wk i <;> simp

end AddMulHelpers

/-- Matrix multiply-accumulate block specification (`base → ret`): adds
`signedOne sgn * (S regA * S regB)` into matrix register `dst` (for `dst ≠ regA`, `dst ≠ regB`),
preserving registers `< 22` and satisfying `MatTapeSpec`. -/
theorem reaches_matAddMulBlock {base ret n d m dst regA regB : ℕ} (hregP : 28 ≤ P.registers)
    (hcode : P.CodeAt base (matAddMulBlock base ret))
    (hdst : dst < 2 * d + 1) (ha : regA < 2 * d + 1) (hb : regB < 2 * d + 1)
    (hda : dst ≠ regA) (hdb : dst ≠ regB) (hm2B : 2 * m ≤ B) (sgn : Bool)
    (regs : List ℕ) (cat : List Bool) (hOk : RegOk P B regs)
    (h0 : regs.getD 0 0 = n) (h8 : regs.getD 8 0 = m) (h18 : regs.getD 18 0 = dst)
    (h19 : regs.getD 19 0 = regA) (h20 : regs.getD 20 0 = regB)
    (h21 : regs.getD 21 0 = if sgn then 1 else 0)
    (hclen : (2 * d + 1) * n * n * m ≤ cat.length) :
    ∃ regs' cat',
      P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
      RegOk P B regs' ∧ (∀ i < 22, regs'.getD i 0 = regs.getD i 0) ∧
      MatTapeSpec n d m cat cat'
        (Function.update (decodeMatRegFile 0 n d m cat) ⟨dst, hdst⟩
          (decodeMatRegFile 0 n d m cat ⟨dst, hdst⟩ +
            signedOne sgn * (decodeMatRegFile 0 n d m cat ⟨regA, ha⟩ *
              decodeMatRegFile 0 n d m cat ⟨regB, hb⟩))) := by
  have hM : MulRegs n m dst regA regB sgn regs := ⟨⟨h0, h8, h18, h21⟩, h19, h20⟩
  exact reaches_matrixAddLoop (w := w) (B := B) hregP
    (hcode 0 (by simp)) (hcode 1 (by simp)) (hcode 14 (by simp))
    (hcode 2 (by simp)) (hcode 3 (by simp)) (hcode 13 (by simp))
    hdst (signedOne sgn * (decodeMats n d m cat ⟨regA, ha⟩ * decodeMats n d m cat ⟨regB, hb⟩))
    regs cat hOk h0 fun u v hu hv rg ct hOkg hlt h22 h23 hcl hpres => by
      have hM0 := hM.of_eq 22 le_rfl hlt
      obtain ⟨rg1, ct1, hwRun, hOk1, hreg1, hd1⟩ :=
        mp_forLoop_dstSum (P := P) (w := w) (B := B)
          (hcode 4 (by simp)) (hcode 5 (by simp)) (hcode 12 (by simp)) (by omega) (by decide)
          (fun k => signedOne sgn *
            (ofBits (entryBits n m ct regA u k.val) * ofBits (entryBits n m ct regB k.val v)))
          rg ct hOkg hM0.r0 fun wk hwkn rg0 ct0 hOk0 hlt24 h24 hcl0 hoth0 => by
            obtain ⟨rg2, ct2, hbi, hOk2, hreg2, hd2⟩ :=
              reaches_addMul_loopBI hregP hcode hdst ha hb hda hdb hm2B sgn hu hv hwkn rg0 ct0 hOk0
                (hM0.of_eq 24 (by decide) hlt24) ((hlt24 22 (by decide)).trans h22)
                ((hlt24 23 (by decide)).trans h23) h24 (hcl0.symm ▸ (hcl.symm ▸ hclen))
            exact ⟨rg2, ct2, hbi, hOk2, fun i hi => hreg2 i (by omega), hd2.len, hd2.oth, by
              rw [hd2.val, entryBits_pres_of_onlyDst hu hv hu hwkn hda.symm hoth0,
                entryBits_pres_of_onlyDst hu hv hwkn hv hdb.symm hoth0]⟩
      refine ⟨rg1, ct1, hwRun, hOk1, hreg1, hd1.len, hd1.oth, ?_⟩
      rw [hd1.val, ← hpres ⟨regA, ha⟩ hda.symm, ← hpres ⟨regB, hb⟩ hdb.symm]
      cases sgn
      · simp only [signedOne, Bool.false_eq_true, ↓reduceIte, neg_one_mul, Matrix.neg_apply,
          Finset.sum_neg_distrib]
        rfl
      · simp only [signedOne, ↓reduceIte, one_mul]
        rfl

end MatrixBlocks

end Cslib.Complexity.MatrixPowering
