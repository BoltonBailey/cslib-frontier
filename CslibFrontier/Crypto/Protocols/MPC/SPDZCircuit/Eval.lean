/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ

/-!
# Multi-Party SPDZ Online Arithmetic Circuit Evaluation

This module defines the online-phase data structures and gate-by-gate evaluator for $m$-party
SPDZ evaluation of arbitrary arithmetic circuits over `ZMod q`
([DamgardPastroSmartZakarias2012], §2 and online phase Fig. 1): authenticated constants,
authenticated Beaver triples (`AuthTriple`, `AuthTriple.Valid`), multiplication-gate indices
(`ProgramMulGate`), the tampered/honest evaluators (`evalAuthProgramWith`, `evalAuthCircuitWith`,
`evalAuthCircuit`), MAC-invariant preservation (`evalAuthCircuitWith_valid`,
`evalAuthCircuit_valid`), and exact plaintext correctness (`evalAuthCircuit_secret`).

## Implementation notes

* `ProgramMulGate p` indexes multiplication gates of `p : Program (arithSignature (ZMod q))
  inCount size` directly as `{k : Fin size // (p.lines k).op = .mul}`, matching
  `VOLE.CircuitMulGate` on `p + k` inputs while supporting arbitrary input arities.
  `ProgramMulGate.castSucc` and `ProgramMulGate.last` provide the canonical embeddings into
  `p.gate line`.
* `AuthTriple.Valid`, `AuthCircuitResult.Valid`, and `AuthCircuitResult.Correct` are modeled as
  `Prop`-valued structures with named fields so downstream `MACCheck` and privacy proofs project
  semantic fields directly instead of chaining positional conjunction projections.
* `evalAuthProgramWith` and `evalAuthCircuitWith` thread explicit additive opening shifts
  `(mulShifts, outShifts)`; `evalAuthCircuit` specializes both shifts to zero. Compiled execution
  replaces `evalAuthProgramWith` and `evalAuthCircuitWith` via `@[csimp]` with single-pass
  `Vector`-backed implementations (`evalAuthProgramWithImpl`, `evalAuthCircuitWithImpl`) so
  gate evaluation and wire/mask lookups scale linearly in `C.size * m`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.constShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple.Valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple.toTripleShares`: authenticated constant shares and
  Beaver triples over `ZMod q`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.ProgramMulGate`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.ProgramMulGate.castSucc`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.ProgramMulGate.last`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.mulLeftWire`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.mulRightWire`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthGate`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthProgramWith`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitResult`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitResult.Valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitResult.Correct`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuitWith`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuit`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthProgramGates`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthProgramWithImpl`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuitWithImpl`: multi-gate online SPDZ circuit
  evaluator with optional additive opening shifts and materialized `Vector`-backed compiler
  implementations.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.secret_constShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.valid_constShare`: secret and MAC-validity of authenticated
  constants.
* `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthProgramWith_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuitWith_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuit_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthProgramWith_zero_secret`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuit_secret`: preservation of `AuthShare.Valid`
  across every wire (even under tampered openings) and exact reconstruction of `C.eval`.

## References

* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open Cslib.Circuits Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver

/-! ### Authenticated constants and Beaver triples -/

section ConstantsAndTriples

variable {q m : ℕ}

/-- Public constant `c : ZMod q` lifted to an `m`-party authenticated share via
`AuthShare.addConst c default`. -/
@[expose] def constShare (q m : ℕ) (c : ZMod q) : AuthShare q m :=
  AuthShare.addConst c default

@[simp] theorem secret_constShare [NeZero m] (c : ZMod q) :
    (constShare q m c).secret = c := by
  have hz : (default : AuthShare q m).secret = 0 := by
    change (∑ _ : Fin m, (0 : ZMod q)) = 0
    simp
  simp [constShare, hz]

theorem valid_constShare [NeZero m] (alpha c : ZMod q) :
    (constShare q m c).Valid alpha := by
  have hz : (default : AuthShare q m).Valid alpha := by
    change (∑ _ : Fin m, (0 : ZMod q)) = alpha * ((∑ _ : Fin m, (0 : ZMod q)) + 0)
    simp
  exact AuthShare.Valid.addConst c hz

noncomputable instance instFiniteAuthShare [NeZero q] : Finite (AuthShare q m) :=
  Finite.of_equiv (ZMod q × (Fin m → ZMod q) × (Fin m → ZMod q))
    { toFun := fun (d, v, g) => ⟨d, v, g⟩
      invFun := fun s => (s.delta, s.valShares, s.macShares)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun _ => rfl }

/-- Authenticated Beaver multiplication triple `⟨a⟩, ⟨b⟩, ⟨c⟩` over `ZMod q` among `m` parties. -/
@[ext] structure AuthTriple (q m : ℕ) where
  /-- Authenticated share `⟨a⟩`. -/
  a : AuthShare q m
  /-- Authenticated share `⟨b⟩`. -/
  b : AuthShare q m
  /-- Authenticated share `⟨c⟩` with `c = a * b`. -/
  c : AuthShare q m
  deriving DecidableEq, Inhabited

noncomputable instance instFiniteAuthTriple [NeZero q] : Finite (AuthTriple q m) :=
  Finite.of_equiv (AuthShare q m × AuthShare q m × AuthShare q m)
    { toFun := fun (a, b, c) => ⟨a, b, c⟩
      invFun := fun tr => (tr.a, tr.b, tr.c)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun _ => rfl }

namespace AuthTriple

/-- Validity of an authenticated Beaver triple under global MAC key `alpha`: all three shares
satisfy `AuthShare.Valid alpha` and their secrets satisfy `c = a * b`. -/
structure Valid (alpha : ZMod q) (tr : AuthTriple q m) : Prop where
  /-- Share `⟨a⟩` is MAC-valid under `alpha`. -/
  aValid : tr.a.Valid alpha
  /-- Share `⟨b⟩` is MAC-valid under `alpha`. -/
  bValid : tr.b.Valid alpha
  /-- Share `⟨c⟩` is MAC-valid under `alpha`. -/
  cValid : tr.c.Valid alpha
  /-- Reconstructed secrets satisfy the multiplication relation `c = a * b`. -/
  secret_mul : tr.c.secret = tr.a.secret * tr.b.secret

instance (alpha : ZMod q) (tr : AuthTriple q m) : Decidable (tr.Valid alpha) :=
  decidable_of_iff
    (tr.a.Valid alpha ∧ tr.b.Valid alpha ∧ tr.c.Valid alpha ∧
      tr.c.secret = tr.a.secret * tr.b.secret)
    ⟨fun ⟨ha, hb, hc, hmul⟩ => ⟨ha, hb, hc, hmul⟩,
     fun ⟨ha, hb, hc, hmul⟩ => ⟨ha, hb, hc, hmul⟩⟩

/-- Underlying `Beaver.TripleShare` vector of an `AuthTriple`. -/
@[expose] def toTripleShares (tr : AuthTriple q m) :
    Fin m → Beaver.TripleShare (ZMod q) :=
  fun i => ⟨tr.a.valShares i, tr.b.valShares i, tr.c.valShares i⟩

end AuthTriple

end ConstantsAndTriples

/-! ### Multiplication-gate indexing and wire accessors -/

section MulGates

variable {q inCount size : ℕ}

/-- Multiplication-gate indices of a straight-line arithmetic program, generalizing
`VOLE.CircuitMulGate C` to arbitrary `Program` input counts (and agreeing definitionally with
`VOLE.CircuitMulGate C` when `C` has `p + k` inputs). -/
abbrev ProgramMulGate (p : Program (arithSignature (ZMod q)) inCount size) :=
  {k : Fin size // (p.lines k).op = .mul}

noncomputable instance instFintypeProgramMulGate
    (p : Program (arithSignature (ZMod q)) inCount size) : Fintype (ProgramMulGate p) :=
  Fintype.ofFinite _

/-- Embed a multiplication gate of `p` into the extended program `p.gate line`. -/
@[expose] def ProgramMulGate.castSucc
    {p : Program (arithSignature (ZMod q)) inCount size}
    (line : Line (arithSignature (ZMod q)) inCount size) (g : ProgramMulGate p) :
    ProgramMulGate (p.gate line) :=
  ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩

/-- The newly appended multiplication gate at the final index of `p.gate line`. -/
@[expose] def ProgramMulGate.last
    (p : Program (arithSignature (ZMod q)) inCount size)
    {line : Line (arithSignature (ZMod q)) inCount size} (hmul : line.op = .mul) :
    ProgramMulGate (p.gate line) :=
  ⟨Fin.last size, by simpa [Program.lines_gate_last] using hmul⟩

/-- Left input wire of a multiplication gate in `p`. -/
@[expose] def mulLeftWire
    {p : Program (arithSignature (ZMod q)) inCount size} (g : ProgramMulGate p) :
    Wire inCount size :=
  (p.lines g.val).wires (Fin.cast (by rw [g.property]) (0 : Fin 2))

/-- Right input wire of a multiplication gate in `p`. -/
@[expose] def mulRightWire
    {p : Program (arithSignature (ZMod q)) inCount size} (g : ProgramMulGate p) :
    Wire inCount size :=
  (p.lines g.val).wires (Fin.cast (by rw [g.property]) (1 : Fin 2))

end MulGates

/-! ### Multi-gate online SPDZ circuit evaluator -/

section Evaluation

variable {q m inCount outCount : ℕ}

/-- Evaluate a single arithmetic gate on `AuthShare` inputs, consuming `triple` and additive
opening shift `shift` when `op = .mul`. -/
@[expose] def evalAuthGate
    (op : ArithOp (ZMod q))
    (args : Fin op.arity → AuthShare q m)
    (triple : op = .mul → AuthTriple q m)
    (shift : op = .mul → ZMod q × ZMod q) : AuthShare q m :=
  match op with
  | .const c => constShare q m c
  | .add => args 0 + args 1
  | .mul =>
    let tr := triple rfl
    let sh := shift rfl
    let d := (args 0 - tr.a).secret + sh.fst
    let e := (args 1 - tr.b).secret + sh.snd
    AuthShare.mulOnline tr.a tr.b tr.c d e

/-- Gate-by-gate online SPDZ evaluation of a straight-line arithmetic `Program`, allowing
per-multiplication additive opening shifts `shifts`. -/
@[expose] def evalAuthProgramWith :
    {size : ℕ} → (p : Program (arithSignature (ZMod q)) inCount size) →
    (Fin inCount → AuthShare q m) →
    (ProgramMulGate p → AuthTriple q m) →
    (ProgramMulGate p → ZMod q × ZMod q) →
    Fin size → AuthShare q m
  | 0, .empty, _, _, _ => Fin.elim0
  | _ + 1, .gate p line, inputs, triples, shifts =>
    let prior := evalAuthProgramWith p inputs
      (triples ∘ ProgramMulGate.castSucc line)
      (shifts ∘ ProgramMulGate.castSucc line)
    let argShares : Fin line.op.arity → AuthShare q m :=
      fun s => Wire.elim inputs prior (line.wires s)
    let lastVal := evalAuthGate line.op argShares
      (fun hk => triples (ProgramMulGate.last p hk))
      (fun hk => shifts (ProgramMulGate.last p hk))
    Fin.lastCases lastVal prior

/-- Cached multiplication-gate outputs materialized during a single topological pass of
`evalAuthProgramVec`. -/
private structure MulGateRecord (q m : ℕ) where
  dShare : AuthShare q m
  eShare : AuthShare q m
  openedMask : ZMod q × ZMod q

/-- Single-pass topological evaluator producing materialized gate shares and cached
multiplication-gate `(dShare, eShare, openedMask)` records in `O(size * m)` time. -/
private def evalAuthProgramVec {origSize : ℕ}
    (pOrig : Program (arithSignature (ZMod q)) inCount origSize)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate pOrig → AuthTriple q m)
    (shifts : ProgramMulGate pOrig → ZMod q × ZMod q) :
    {s : ℕ} → (p : Program (arithSignature (ZMod q)) inCount s) →
    (hs : s ≤ origSize) →
    (∀ j : Fin s, (p.lines j).op = (pOrig.lines ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩).op) →
    Vector (AuthShare q m) s × Vector (Option (MulGateRecord q m)) s
  | 0, .empty, _, _ => (#v[], #v[])
  | k + 1, .gate p line, hs, hinv =>
    let (gates, muls) := evalAuthProgramVec pOrig inputs triples shifts p
      (Nat.le_of_succ_le hs) fun j => by
        have h := hinv j.castSucc
        simpa only [Program.lines_gate_castSucc, Line.mapWires_op, Fin.val_castSucc] using h
    let readWire (w : Wire inCount k) : AuthShare q m := Wire.elim inputs gates.get w
    match line with
    | ⟨.const c, _⟩ =>
      (gates.push (constShare q m c), muls.push none)
    | ⟨.add, wires⟩ =>
      let a := readWire (wires 0)
      let b := readWire (wires 1)
      (gates.push (a + b), muls.push none)
    | ⟨.mul, wires⟩ =>
      have hg : (pOrig.lines ⟨k, hs⟩).op = .mul := by
        have h := hinv (Fin.last k)
        simp only [Program.lines_gate_last, Line.mapWires_op, Fin.val_last] at h
        exact h.symm
      let g : ProgramMulGate pOrig := ⟨⟨k, hs⟩, hg⟩
      let tr := triples g
      let sh := shifts g
      let dShare := readWire (wires 0) - tr.a
      let eShare := readWire (wires 1) - tr.b
      let d := dShare.secret + sh.fst
      let e := eShare.secret + sh.snd
      (gates.push (AuthShare.mulOnline tr.a tr.b tr.c d e),
       muls.push (some ⟨dShare, eShare, (d, e)⟩))

private theorem evalAuthProgramVec_fst {origSize : ℕ}
    (pOrig : Program (arithSignature (ZMod q)) inCount origSize)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate pOrig → AuthTriple q m)
    (shifts : ProgramMulGate pOrig → ZMod q × ZMod q) :
    ∀ {s : ℕ} (p : Program (arithSignature (ZMod q)) inCount s)
      (hs : s ≤ origSize)
      (hinv : ∀ j : Fin s,
        (p.lines j).op = (pOrig.lines ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩).op)
      (j : Fin s),
      (evalAuthProgramVec pOrig inputs triples shifts p hs hinv).fst[j.val] =
        evalAuthProgramWith p inputs
          (fun g => triples ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩,
            (hinv g.val).symm.trans g.property⟩)
          (fun g => shifts ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩,
            (hinv g.val).symm.trans g.property⟩) j
  | 0, .empty, _, _, j => j.elim0
  | k + 1, .gate p line, hs, hinv, j => by
    have hinv' : ∀ i : Fin k,
        (p.lines i).op =
          (pOrig.lines ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hs)⟩).op :=
      fun i => by
        have h := hinv i.castSucc
        simpa only [Program.lines_gate_castSucc, Line.mapWires_op, Fin.val_castSucc] using h
    have ih : (evalAuthProgramVec pOrig inputs triples shifts p (Nat.le_of_succ_le hs)
          hinv').fst.get =
        evalAuthProgramWith p inputs
          ((fun g => triples ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩,
            (hinv g.val).symm.trans g.property⟩) ∘ ProgramMulGate.castSucc line)
          ((fun g => shifts ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩,
            (hinv g.val).symm.trans g.property⟩) ∘ ProgramMulGate.castSucc line) :=
      funext fun j' => evalAuthProgramVec_fst pOrig inputs triples shifts p _ hinv' j'
    rcases line with ⟨op, wires⟩
    cases j using Fin.lastCases with
    | cast j' =>
      cases op <;> simpa [evalAuthProgramVec, evalAuthProgramWith, Function.comp_def,
        ProgramMulGate.castSucc, Vector.getElem_push_lt j'.isLt] using
          evalAuthProgramVec_fst pOrig inputs triples shifts p (Nat.le_of_succ_le hs) hinv' j'
    | last =>
      cases op <;>
        simp [evalAuthProgramVec, evalAuthProgramWith, evalAuthGate, ih,
          Vector.getElem_push_eq, ProgramMulGate.last]

private theorem mulWire_castSucc_eq {s : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount s)
    (line : Line (arithSignature (ZMod q)) inCount s)
    {j : Fin s} (hj : ((p.gate line).lines j.castSucc).op = .mul)
    (hpj : (p.lines j).op = .mul) (idx : Fin 2) :
    ((p.gate line).lines j.castSucc).wires (Fin.cast (by rw [hj]) idx) =
      ((p.lines j).wires (Fin.cast (by rw [hpj]) idx)).castSucc := by
  have hl := Program.lines_gate_castSucc p line j
  generalize h1 : (p.gate line).lines j.castSucc = l1 at hj hl ⊢
  subst hl
  rfl

private theorem mulWire_last_eq {s : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount s)
    (wires : Fin 2 → Wire inCount s)
    (hj : ((p.gate ⟨.mul, wires⟩).lines (Fin.last s)).op = .mul) (idx : Fin 2) :
    ((p.gate ⟨.mul, wires⟩).lines (Fin.last s)).wires (Fin.cast (by rw [hj]) idx) =
      (wires idx).castSucc := by
  have hl := Program.lines_gate_last p ⟨.mul, wires⟩
  generalize h1 : (p.gate ⟨.mul, wires⟩).lines (Fin.last s) = l1 at hj hl ⊢
  subst hl
  rfl

private theorem evalAuthProgramVec_snd {origSize : ℕ}
    (pOrig : Program (arithSignature (ZMod q)) inCount origSize)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate pOrig → AuthTriple q m)
    (shifts : ProgramMulGate pOrig → ZMod q × ZMod q) :
    ∀ {s : ℕ} (p : Program (arithSignature (ZMod q)) inCount s)
      (hs : s ≤ origSize)
      (hinv : ∀ j : Fin s,
        (p.lines j).op = (pOrig.lines ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩).op)
      (g : ProgramMulGate p),
      let wires := Wire.elim inputs (evalAuthProgramWith p inputs
        (fun g' => triples ⟨⟨g'.val.val, Nat.lt_of_lt_of_le g'.val.isLt hs⟩,
          (hinv g'.val).symm.trans g'.property⟩)
        (fun g' => shifts ⟨⟨g'.val.val, Nat.lt_of_lt_of_le g'.val.isLt hs⟩,
          (hinv g'.val).symm.trans g'.property⟩))
      let gOrig : ProgramMulGate pOrig :=
        ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩, (hinv g.val).symm.trans g.property⟩
      let dS := wires (mulLeftWire g) - (triples gOrig).a
      let eS := wires (mulRightWire g) - (triples gOrig).b
      (evalAuthProgramVec pOrig inputs triples shifts p hs hinv).snd[g.val.val] =
        some ⟨dS, eS, (dS.secret + (shifts gOrig).fst, eS.secret + (shifts gOrig).snd)⟩
  | 0, .empty, _, _, g => g.val.elim0
  | k + 1, .gate p line, hs, hinv, ⟨j, hj⟩ => by
    have hinv' : ∀ i : Fin k,
        (p.lines i).op =
          (pOrig.lines ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hs)⟩).op :=
      fun i => by
        have h := hinv i.castSucc
        simpa only [Program.lines_gate_castSucc, Line.mapWires_op, Fin.val_castSucc] using h
    have hfst : (evalAuthProgramVec pOrig inputs triples shifts p (Nat.le_of_succ_le hs)
          hinv').fst.get =
        evalAuthProgramWith p inputs
          (fun g => triples ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt (Nat.le_of_succ_le hs)⟩,
            (hinv' g.val).symm.trans g.property⟩)
          (fun g => shifts ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt (Nat.le_of_succ_le hs)⟩,
            (hinv' g.val).symm.trans g.property⟩) :=
      funext fun j' => evalAuthProgramVec_fst pOrig inputs triples shifts p _ hinv' j'
    have hwire (w : Wire inCount k) :
        Wire.elim inputs (evalAuthProgramWith (p.gate line) inputs
          (fun g => triples ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩,
            (hinv g.val).symm.trans g.property⟩)
          (fun g => shifts ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩,
            (hinv g.val).symm.trans g.property⟩)) w.castSucc =
          Wire.elim inputs (evalAuthProgramVec pOrig inputs triples shifts p
            (Nat.le_of_succ_le hs) hinv').fst.get w := by
      rw [hfst]; cases w <;> simp [evalAuthProgramWith, Function.comp_def, ProgramMulGate.castSucc]
    rcases line with ⟨op, wires⟩
    cases j using Fin.lastCases with
    | cast j' =>
      have hpj : (p.lines j').op = .mul := by simpa [Program.lines_gate_castSucc] using hj
      have ih := evalAuthProgramVec_snd pOrig inputs triples shifts p (Nat.le_of_succ_le hs)
        hinv' ⟨j', hpj⟩
      have hml := mulWire_castSucc_eq p ⟨op, wires⟩ hj hpj 0
      have hmr := mulWire_castSucc_eq p ⟨op, wires⟩ hj hpj 1
      cases op <;>
        simpa [evalAuthProgramVec, Vector.getElem_push_lt j'.isLt,
          mulLeftWire, mulRightWire, hml, hmr, hwire, hfst] using ih
    | last =>
      cases op with
      | const _ => simp [Program.lines_gate_last] at hj
      | add => simp [Program.lines_gate_last] at hj
      | mul =>
        have hml := mulWire_last_eq p wires hj 0
        have hmr := mulWire_last_eq p wires hj 1
        simp [evalAuthProgramVec, Vector.getElem_push_eq,
          mulLeftWire, mulRightWire, hml, hmr, hwire]

/-- Materialized gate-share vector computed in a single `O(size * m)` pass over `p`. -/
def evalAuthProgramGates
    {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate p → AuthTriple q m)
    (shifts : ProgramMulGate p → ZMod q × ZMod q) :
    Vector (AuthShare q m) size :=
  (evalAuthProgramVec p inputs triples shifts p le_rfl fun _ => rfl).fst

/-- Materialized `Vector`-backed compiler implementation of `evalAuthProgramWith`, evaluating every
gate once in `O(size * m)` time via a shared `Thunk` so repeated lookups on a bound valuation
reuse the table in `O(1)` time. -/
@[expose, macro_inline] def evalAuthProgramWithImpl
    {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate p → AuthTriple q m)
    (shifts : ProgramMulGate p → ZMod q × ZMod q) :
    Fin size → AuthShare q m :=
  let vec := Thunk.mk fun _ => evalAuthProgramGates p inputs triples shifts
  fun k => vec.get[k.val]

/-- Compiled code replaces `evalAuthProgramWith` with `evalAuthProgramWithImpl`, avoiding nested
`Fin.lastCases` and unmemoized share-addition closure trees. -/
@[csimp] theorem evalAuthProgramWith_eq_evalAuthProgramWithImpl :
    @evalAuthProgramWith = @evalAuthProgramWithImpl := by
  funext q m inCount size p inputs triples shifts k
  exact (evalAuthProgramVec_fst p inputs triples shifts p le_rfl (fun _ => rfl) k).symm

/-- Result of online SPDZ evaluation of an arithmetic circuit `C`, recording all wire shares,
all masked Beaver opening shares and public openings `(ε_g, ρ_g)`, and the final output shares
and openings. -/
@[ext] structure AuthCircuitResult
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (m : ℕ) where
  /-- Authenticated share carried by each circuit wire. -/
  wireShares : Wire inCount C.size → AuthShare q m
  /-- Masked difference share `d_g = x_g - a_g` at each multiplication gate. -/
  dShares : ProgramMulGate C.program → AuthShare q m
  /-- Masked difference share `e_g = y_g - b_g` at each multiplication gate. -/
  eShares : ProgramMulGate C.program → AuthShare q m
  /-- Publicly opened masked pair `(ε_g, ρ_g)` at each multiplication gate. -/
  openedMasks : ProgramMulGate C.program → ZMod q × ZMod q
  /-- Authenticated share of each designated circuit output wire. -/
  outputShares : Fin outCount → AuthShare q m
  /-- Claimed publicly opened scalar value for each designated output. -/
  openedOutputs : Fin outCount → ZMod q

namespace AuthCircuitResult

/-- All wire shares, masked Beaver difference shares, and output shares of an `AuthCircuitResult`
satisfy `AuthShare.Valid alpha`. -/
structure Valid {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (alpha : ZMod q) (res : AuthCircuitResult C m) : Prop where
  /-- Every circuit wire share is MAC-valid under `alpha`. -/
  wireShares : ∀ w, (res.wireShares w).Valid alpha
  /-- Every left masked-difference share `d_g` is MAC-valid under `alpha`. -/
  dShares : ∀ g, (res.dShares g).Valid alpha
  /-- Every right masked-difference share `e_g` is MAC-valid under `alpha`. -/
  eShares : ∀ g, (res.eShares g).Valid alpha
  /-- Every output wire share is MAC-valid under `alpha`. -/
  outputShares : ∀ j, (res.outputShares j).Valid alpha

/-- Exact plaintext reconstruction of an honest circuit evaluation result against the plaintext
trace of `C` on input secrets `trueInputs` and Beaver triples `triples`. -/
structure Correct {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (trueInputs : Fin inCount → ZMod q)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (res : AuthCircuitResult C m) : Prop where
  /-- Every wire share reconstructs the plaintext wire value in `C.program.trace`. -/
  wireShares_secret : ∀ w, (res.wireShares w).secret =
    C.program.trace (arithInterpretation (ZMod q)) trueInputs w
  /-- Every output share reconstructs `C.eval`. -/
  outputShares_secret : ∀ j, (res.outputShares j).secret =
    C.eval (arithInterpretation (ZMod q)) trueInputs j
  /-- Every opened output equals `C.eval`. -/
  openedOutputs_eq : ∀ j, res.openedOutputs j =
    C.eval (arithInterpretation (ZMod q)) trueInputs j
  /-- Every opened mask pair equals `(x_g - a_g, y_g - b_g)` on the plaintext trace. -/
  openedMasks_eq : ∀ g, res.openedMasks g =
    (C.program.trace (arithInterpretation (ZMod q)) trueInputs (mulLeftWire g) -
      (triples g).a.secret,
     C.program.trace (arithInterpretation (ZMod q)) trueInputs (mulRightWire g) -
      (triples g).b.secret)

end AuthCircuitResult

/-- Evaluate `C` in the SPDZ online phase with optional additive tampering `mulShifts` on the
opened multiplication masks and `outShifts` on the final output openings. -/
@[expose] def evalAuthCircuitWith
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) : AuthCircuitResult C m :=
  let gates := evalAuthProgramWith C.program inputs triples mulShifts
  let wires : Wire inCount C.size → AuthShare q m := Wire.elim inputs gates
  let dShares : ProgramMulGate C.program → AuthShare q m :=
    fun g => wires (mulLeftWire g) - (triples g).a
  let eShares : ProgramMulGate C.program → AuthShare q m :=
    fun g => wires (mulRightWire g) - (triples g).b
  { wireShares := wires
    dShares := dShares
    eShares := eShares
    openedMasks := fun g => ((dShares g).secret + (mulShifts g).fst,
      (eShares g).secret + (mulShifts g).snd)
    outputShares := fun j => wires (C.outputs j)
    openedOutputs := fun j => (wires (C.outputs j)).secret + outShifts j }

/-- Materialized single-pass compiler implementation of `evalAuthCircuitWith`, hoisting the gate
share and multiplication-record vectors so every `AuthCircuitResult` field reads in `O(1)`
(`O(m)` for `openedOutputs`) without traversing `Program.lines` or nested `Fin.lastCases`. -/
def evalAuthCircuitWithImpl
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) : AuthCircuitResult C m :=
  let res := evalAuthProgramVec C.program inputs triples mulShifts C.program le_rfl fun _ => rfl
  let wires : Wire inCount C.size → AuthShare q m := Wire.elim inputs res.fst.get
  { wireShares := wires
    dShares := fun g => match res.snd[g.val.val] with | some r => r.dShare | none => default
    eShares := fun g => match res.snd[g.val.val] with | some r => r.eShare | none => default
    openedMasks := fun g =>
      match res.snd[g.val.val] with | some r => r.openedMask | none => (0, 0)
    outputShares := fun j => wires (C.outputs j)
    openedOutputs := fun j => (wires (C.outputs j)).secret + outShifts j }

/-- Compiled code replaces `evalAuthCircuitWith` with `evalAuthCircuitWithImpl`. -/
@[csimp] theorem evalAuthCircuitWith_eq_evalAuthCircuitWithImpl :
    @evalAuthCircuitWith = @evalAuthCircuitWithImpl := by
  funext q m inCount outCount C inputs triples mulShifts outShifts
  have hfst :
      (evalAuthProgramVec C.program inputs triples mulShifts C.program le_rfl
        fun _ => rfl).fst.get =
        evalAuthProgramWith C.program inputs triples mulShifts :=
    funext fun k => evalAuthProgramVec_fst C.program inputs triples mulShifts C.program le_rfl
      (fun _ => rfl) k
  have hsnd (g : ProgramMulGate C.program) :=
    evalAuthProgramVec_snd C.program inputs triples mulShifts C.program le_rfl (fun _ => rfl) g
  refine AuthCircuitResult.ext ?_ (funext fun g => ?_) (funext fun g => ?_)
    (funext fun g => ?_) (funext fun j => ?_) (funext fun j => ?_)
  · simp only [evalAuthCircuitWith, evalAuthCircuitWithImpl, hfst]
  · simp only [evalAuthCircuitWith, evalAuthCircuitWithImpl, hsnd g]
  · simp only [evalAuthCircuitWith, evalAuthCircuitWithImpl, hsnd g]
  · simp only [evalAuthCircuitWith, evalAuthCircuitWithImpl, hsnd g]
  · simp only [evalAuthCircuitWith, evalAuthCircuitWithImpl, hfst]
  · simp only [evalAuthCircuitWith, evalAuthCircuitWithImpl, hfst]

/-- Honest online SPDZ evaluation of an arithmetic circuit `C` (zero opening shifts). -/
@[expose] def evalAuthCircuit
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m) : AuthCircuitResult C m :=
  evalAuthCircuitWith C inputs triples (fun _ => (0, 0)) (fun _ => 0)

end Evaluation

/-! ### Invariant preservation (`AuthShare.Valid`) and exact secret correctness -/

section Correctness

variable {q m inCount outCount : ℕ} [NeZero m]

private theorem evalAuthGate_valid {alpha : ZMod q}
    {op : ArithOp (ZMod q)} {args : Fin op.arity → AuthShare q m}
    {triple : op = .mul → AuthTriple q m} (shift : op = .mul → ZMod q × ZMod q)
    (hargs : ∀ s, (args s).Valid alpha)
    (ha : ∀ h : op = .mul, (triple h).a.Valid alpha)
    (hb : ∀ h : op = .mul, (triple h).b.Valid alpha)
    (hc : ∀ h : op = .mul, (triple h).c.Valid alpha) :
    (evalAuthGate op args triple shift).Valid alpha := by
  cases op with
  | const c => exact valid_constShare alpha c
  | add => exact (hargs 0).add (hargs 1)
  | mul => exact AuthShare.Valid.mulOnline _ _ (ha rfl) (hb rfl) (hc rfl)

theorem evalAuthProgramWith_valid {alpha : ZMod q} :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (inputs : Fin inCount → AuthShare q m)
      (triples : ProgramMulGate p → AuthTriple q m)
      (shifts : ProgramMulGate p → ZMod q × ZMod q),
      (∀ i, (inputs i).Valid alpha) →
      (∀ g, (triples g).a.Valid alpha) →
      (∀ g, (triples g).b.Valid alpha) →
      (∀ g, (triples g).c.Valid alpha) →
      ∀ k : Fin size, (evalAuthProgramWith p inputs triples shifts k).Valid alpha
  | 0, .empty, _, _, _, _, _, _, _, k => k.elim0
  | _ + 1, .gate p line, inputs, triples, shifts, hinputs, ha, hb, hc, k => by
    have hprior := evalAuthProgramWith_valid p inputs
      (triples ∘ ProgramMulGate.castSucc line) (shifts ∘ ProgramMulGate.castSucc line)
      hinputs (fun g => ha _) (fun g => hb _) (fun g => hc _)
    cases k using Fin.lastCases with
    | last =>
      simp only [evalAuthProgramWith, Fin.lastCases_last]
      refine evalAuthGate_valid _ ?_ (fun hk => ha _) (fun hk => hb _) (fun hk => hc _)
      intro s
      cases line.wires s with
      | input i => exact hinputs i
      | gate j => exact hprior j
    | cast j =>
      simp only [evalAuthProgramWith, Fin.lastCases_castSucc]
      exact hprior j

/-- Even with arbitrary tampered openings `(mulShifts, outShifts)`, every wire share, masked
difference share, and output share produced by `evalAuthCircuitWith` satisfies `AuthShare.Valid
alpha` whenever the input shares and Beaver triples do. -/
theorem evalAuthCircuitWith_valid
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (ha : ∀ g, (triples g).a.Valid alpha)
    (hb : ∀ g, (triples g).b.Valid alpha)
    (hc : ∀ g, (triples g).c.Valid alpha) :
    (evalAuthCircuitWith C inputs triples mulShifts outShifts).Valid alpha := by
  have hwires : ∀ w : Wire inCount C.size,
      (Wire.elim inputs
        (evalAuthProgramWith C.program inputs triples mulShifts) w).Valid alpha := by
    intro w
    cases w with
    | input i => exact hinputs i
    | gate k =>
      exact evalAuthProgramWith_valid C.program inputs triples mulShifts hinputs ha hb hc k
  exact
    { wireShares := hwires
      dShares := fun g => (hwires _).sub (ha g)
      eShares := fun g => (hwires _).sub (hb g)
      outputShares := fun j => hwires (C.outputs j) }

/-- Honest `evalAuthCircuit` preserves `AuthShare.Valid alpha` across every wire, masked difference,
and output share. -/
theorem evalAuthCircuit_valid
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).Valid alpha) :
    (evalAuthCircuit C inputs triples).Valid alpha :=
  evalAuthCircuitWith_valid C inputs triples (fun _ => (0, 0)) (fun _ => 0) hinputs
    (fun g => (htriples g).aValid) (fun g => (htriples g).bValid) (fun g => (htriples g).cValid)

private theorem evalAuthGate_secret
    {op : ArithOp (ZMod q)} {args : Fin op.arity → AuthShare q m}
    {triple : op = .mul → AuthTriple q m}
    (htriple : ∀ h : op = .mul, (triple h).c.secret = (triple h).a.secret * (triple h).b.secret) :
    (evalAuthGate op args triple (fun _ => (0, 0))).secret =
      arithInterpretation (ZMod q) op (fun s => (args s).secret) := by
  cases op with
  | const c => simp [evalAuthGate, arithInterpretation, arithInterpretationWith]
  | add => simp [evalAuthGate, arithInterpretation, arithInterpretationWith]
  | mul =>
    simp only [evalAuthGate, add_zero, arithInterpretation, arithInterpretationWith]
    exact AuthShare.secret_mulOnline_eq_mul (args 0) (args 1) (triple rfl).a (triple rfl).b
      (triple rfl).c _ _ (AuthShare.secret_sub (args 0) (triple rfl).a)
      (AuthShare.secret_sub (args 1) (triple rfl).b) (htriple rfl)

theorem evalAuthProgramWith_zero_secret :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (inputs : Fin inCount → AuthShare q m)
      (triples : ProgramMulGate p → AuthTriple q m),
      (∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret) →
      ∀ k : Fin size,
        (evalAuthProgramWith p inputs triples (fun _ => (0, 0)) k).secret =
          p.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) k
  | 0, .empty, _, _, _, k => k.elim0
  | _ + 1, .gate p line, inputs, triples, htriples, k => by
    have hprior := evalAuthProgramWith_zero_secret p inputs
      (triples ∘ ProgramMulGate.castSucc line) (fun g => htriples _)
    cases k using Fin.lastCases with
    | last =>
      simp only [evalAuthProgramWith, Program.eval_gate_last, Line.eval, Fin.lastCases_last]
      rw [evalAuthGate_secret (fun hk => htriples _)]
      congr 1
      funext s
      dsimp only [Function.comp_apply]
      cases line.wires s with
      | input i => rfl
      | gate j => exact hprior j
    | cast j =>
      simp only [evalAuthProgramWith, Program.eval_gate_castSucc, Fin.lastCases_castSucc]
      exact hprior j

/-- Exact correctness of honest `evalAuthCircuit`: every wire share reconstructs the exact
plaintext wire value in `C.program.trace`, every output share reconstructs `C.eval`, and every
opened mask pair equals `(x_g - a_g, y_g - b_g)` on the true trace. -/
theorem evalAuthCircuit_secret
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret) :
    (evalAuthCircuit C inputs triples).Correct (fun i => (inputs i).secret) triples := by
  have hwires : ∀ w : Wire inCount C.size,
      ((evalAuthCircuit C inputs triples).wireShares w).secret =
        C.program.trace (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) w := by
    intro w
    cases w with
    | input i => rfl
    | gate k => exact evalAuthProgramWith_zero_secret C.program inputs triples htriples k
  refine
    { wireShares_secret := hwires
      outputShares_secret := fun j => hwires (C.outputs j)
      openedOutputs_eq := fun j => ?_
      openedMasks_eq := fun g => ?_ }
  · simpa [evalAuthCircuit, evalAuthCircuitWith, Circuit.eval] using hwires (C.outputs j)
  · simp only [evalAuthCircuit, evalAuthCircuitWith, add_zero, AuthShare.secret_sub]
    exact Prod.ext (congrArg (· - (triples g).a.secret) (hwires (mulLeftWire g)))
      (congrArg (· - (triples g).b.secret) (hwires (mulRightWire g)))

end Correctness

end Cslib.Crypto.Protocols.MPC.SPDZ
