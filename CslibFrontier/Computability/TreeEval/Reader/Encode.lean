/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Reader.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Encodings of the states of the Tree Evaluation read machine

The states of `Cslib.TreeEval.Reader.machine` are encoded as records preserving their grouped tuple
wire layout: the value length, the height and the prime in binary, the registers as lists of binary
naturals, the stack as a list of frames, each a binary round with finitely many other fields, the
mode as a finite tag, and the control state as `CtlTuple` (a tag with two binary naturals and a list
of them).

## Main definitions

* `Cslib.TreeEval.Reader.CtlTuple`, `Cslib.TreeEval.Reader.encCtlTuple`: unpacked control states
  and their encoding.
* `Cslib.TreeEval.Reader.Tuple`, `Cslib.TreeEval.Reader.State.toTuple`: unpacked machine states.
* `Cslib.TreeEval.Reader.encTuple`, `Cslib.TreeEval.Reader.encState`: encodings of unpacked and
  machine states.
-/

@[expose] public section

namespace Cslib.TreeEval

namespace Reader

open Turing MultiTapeTM Iter

/-- A frame as a tuple. -/
def Frame.equiv : Frame ≃ ℕ × Fin 4 × Bool × Fin 3 where
  toFun fr := (fr.round, fr.phase, fr.neg, fr.target)
  invFun := fun (round, phase, neg, target) => ⟨round, phase, neg, target⟩
  left_inv _ := rfl
  right_inv := fun (_, _, _, _) => rfl

/-- The encoding of frames. -/
def encFrame : Frame ↪ List Bool :=
  encOfEquiv Frame.equiv (encPair encNat (encFinEnum (Fin 4 × Bool × Fin 3)))

/-- A mode as an option. -/
def Mode.equiv : Mode ≃ Option (Bool × Fin 3) where
  toFun
    | .call neg t => some (neg, t)
    | .ret => none
  invFun
    | some (neg, t) => .call neg t
    | none => .ret
  left_inv m := by cases m <;> rfl
  right_inv o := by rcases o with _ | ⟨_, _⟩ <;> rfl

instance : FinEnum Mode := FinEnum.ofEquiv _ Mode.equiv

/-- The encoding of modes. -/
def encMode : Mode ↪ List Bool := encFinEnum Mode

/-- Unpacked control state of `Cslib.TreeEval.Reader.machine`: a constructor tag, two natural
counters, and a residue accumulator list. -/
@[ext]
structure CtlTuple where
  /-- Constructor tag (`0`..`6` for `hdrLength`, `hdrHeight`, `prime`, `run`, `leaf`, `scan`,
  `done`). -/
  tag : Fin 7
  /-- First counter (`n`, `q`, `i`, or `k`; `0` in other phases). -/
  n₁ : ℕ
  /-- Second counter (`d` in `prime`; `0` in other phases). -/
  n₂ : ℕ
  /-- Sum accumulator (`acc` in `scan`; `[]` in other phases). -/
  acc : List ℕ
  deriving DecidableEq

/-- The control state unpacked into a `CtlTuple`. -/
def Ctl.toTuple : Ctl → CtlTuple
  | .hdrLength n => ⟨0, n, 0, []⟩
  | .hdrHeight n => ⟨1, n, 0, []⟩
  | .prime q d => ⟨2, q, d, []⟩
  | .run => ⟨3, 0, 0, []⟩
  | .leaf i => ⟨4, i, 0, []⟩
  | .scan k acc => ⟨5, k, 0, acc⟩
  | .done => ⟨6, 0, 0, []⟩

theorem Ctl.toTuple_injective : Function.Injective Ctl.toTuple := by
  intro c c' h
  cases c <;> cases c' <;> simp_all [Ctl.toTuple]

/-- The encoding of unpacked control states as `(tag, n₁, n₂, acc)`, framing every field before
`acc`. -/
enc_structure encCtlTuple : CtlTuple where
  tag : (encFinEnum (Fin 7)),
  n₁ : encNat,
  n₂ : encNat,
  acc : (encList encNat)

/-- The encoding of control states. -/
def encCtl : Ctl ↪ List Bool :=
  ⟨fun c => encCtlTuple c.toTuple, encCtlTuple.injective.comp Ctl.toTuple_injective⟩

/-- The encoding of registers. -/
abbrev encRegs : Regs ↪ List Bool :=
  encPair (encList encNat) (encPair (encList encNat) (encList encNat))

/-- Flat record representation of a `State`, with `ctl` unpacked as a `CtlTuple`. -/
@[ext]
structure Tuple where
  /-- The value length `ℓ`. -/
  ell : ℕ
  /-- The height. -/
  height : ℕ
  /-- The prime. -/
  p : ℕ
  /-- The registers. -/
  regs : Regs
  /-- The stack of frames, innermost first. -/
  stack : List Frame
  /-- The mode of the iterative procedure. -/
  mode : Mode
  /-- The unpacked control state. -/
  ctl : CtlTuple
  deriving DecidableEq

/-- Unpack the control state of `s` to obtain its `Tuple` representation. -/
def State.toTuple (s : State) : Tuple :=
  ⟨s.ell, s.height, s.p, s.regs, s.stack, s.mode, s.ctl.toTuple⟩

theorem State.toTuple_injective : Function.Injective State.toTuple := by
  rintro ⟨e, h, p, R, st, m, c⟩ ⟨e', h', p', R', st', m', c'⟩ hs
  simp only [State.toTuple, Tuple.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := hs
  rw [Ctl.toTuple_injective hc]

/-- Equivalence between `Tuple` and its grouped product wire layout
`(((ell, height, p), regs), (stack, mode), ctl)`. -/
def Tuple.equiv : Tuple ≃ ((ℕ × ℕ × ℕ) × Regs) × (List Frame × Mode) × CtlTuple where
  toFun x := (((x.ell, x.height, x.p), x.regs), (x.stack, x.mode), x.ctl)
  invFun := fun (((ell, height, p), regs), (stack, mode), ctl) =>
    ⟨ell, height, p, regs, stack, mode, ctl⟩
  left_inv _ := rfl
  right_inv := fun (((_, _, _), _), (_, _), _) => rfl

/-- The grouped product encoding underlying `encTuple`:
`(((ell, height, p), regs), (stack, mode), ctl)` with each pair's first component framed. -/
abbrev encTupleFields : (((ℕ × ℕ × ℕ) × Regs) × (List Frame × Mode) × CtlTuple) ↪ List Bool :=
  encPair (encPair (encPair encNat (encPair encNat encNat)) encRegs)
    (encPair (encPair (encList encFrame) encMode) encCtlTuple)

/-- The encoding of unpacked states, preserving the grouped product layout `encTupleFields`. -/
def encTuple : Tuple ↪ List Bool :=
  encOfEquiv Tuple.equiv encTupleFields

@[simp] theorem encTuple_apply (x : Tuple) : encTuple x = encTupleFields (Tuple.equiv x) := rfl

section TupleFunProp

open ComputableInSpace

private theorem encTuple_fields_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ}
    {g : γ → Tuple} (h : ComputableInSpace g encIn encTuple Bs) :
    ComputableInSpace (fun c => Tuple.equiv (g c)) encIn encTupleFields Bs :=
  h.of_enc_eq fun _ => rfl

@[scoped fun_prop]
theorem encTuple_ell_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ} {g : γ → Tuple}
    (h : ComputableInSpace g encIn encTuple Bs) :
    ComputableInSpace (fun c => (g c).ell) encIn encNat Bs :=
  fst' (fst' (fst' (encTuple_fields_budget h)))

@[scoped fun_prop]
theorem encTuple_height_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ} {g : γ → Tuple}
    (h : ComputableInSpace g encIn encTuple Bs) :
    ComputableInSpace (fun c => (g c).height) encIn encNat Bs :=
  fst' (snd' (fst' (fst' (encTuple_fields_budget h))))

@[scoped fun_prop]
theorem encTuple_p_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ} {g : γ → Tuple}
    (h : ComputableInSpace g encIn encTuple Bs) :
    ComputableInSpace (fun c => (g c).p) encIn encNat Bs :=
  snd' (snd' (fst' (fst' (encTuple_fields_budget h))))

@[scoped fun_prop]
theorem encTuple_regs_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ} {g : γ → Tuple}
    (h : ComputableInSpace g encIn encTuple Bs) :
    ComputableInSpace (fun c => (g c).regs) encIn encRegs Bs :=
  snd' (fst' (encTuple_fields_budget h))

@[scoped fun_prop]
theorem encTuple_stack_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ} {g : γ → Tuple}
    (h : ComputableInSpace g encIn encTuple Bs) :
    ComputableInSpace (fun c => (g c).stack) encIn (encList encFrame) Bs :=
  fst' (fst' (snd' (encTuple_fields_budget h)))

@[scoped fun_prop]
theorem encTuple_mode_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ} {g : γ → Tuple}
    (h : ComputableInSpace g encIn encTuple Bs) :
    ComputableInSpace (fun c => (g c).mode) encIn encMode Bs :=
  snd' (fst' (snd' (encTuple_fields_budget h)))

@[scoped fun_prop]
theorem encTuple_ctl_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ} {g : γ → Tuple}
    (h : ComputableInSpace g encIn encTuple Bs) :
    ComputableInSpace (fun c => (g c).ctl) encIn encCtlTuple Bs :=
  snd' (snd' (encTuple_fields_budget h))

@[scoped fun_prop]
theorem encTuple_mk_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ}
    {e h p : γ → ℕ} {R : γ → Regs} {st : γ → List Frame} {m : γ → Mode} {ctl : γ → CtlTuple}
    (he : ComputableInSpace e encIn encNat Bs)
    (hh : ComputableInSpace h encIn encNat Bs)
    (hp : ComputableInSpace p encIn encNat Bs)
    (hR : ComputableInSpace R encIn encRegs Bs)
    (hst : ComputableInSpace st encIn (encList encFrame) Bs)
    (hm : ComputableInSpace m encIn encMode Bs)
    (hctl : ComputableInSpace ctl encIn encCtlTuple Bs) :
    ComputableInSpace (fun x => (⟨e x, h x, p x, R x, st x, m x, ctl x⟩ : Tuple))
      encIn encTuple Bs :=
  (budget_prod (budget_prod (budget_prod he (budget_prod hh hp)) hR)
    (budget_prod (budget_prod hst hm) hctl)).of_enc_eq fun _ => rfl

end TupleFunProp

/-- **The encoding of states.** -/
def encState : State ↪ List Bool :=
  ⟨fun s => encTuple s.toTuple, encTuple.injective.comp State.toTuple_injective⟩

@[simp] theorem encState_apply (s : State) : encState s = encTuple s.toTuple := rfl

@[simp] theorem encCtl_apply (c : Ctl) : encCtl c = encCtlTuple c.toTuple := rfl

end Reader

end Cslib.TreeEval
