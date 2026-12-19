/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Hardwire
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# The s-m-n theorem in polynomial time

The description `Turing.MultiTapeTM.Universal.hardwire d p`, which behaves on every input `x` as
`d` behaves on `p ++ x` (`Turing.MultiTapeTM.Universal.Desc.computes_hardwire`), is computed from
`d` and `p` in polynomial time (`Turing.MultiTapeTM.Universal.computableInPolyTime_hardwire`):
this is the s-m-n theorem for native descriptions, the counterpart of
[Sipser, Lemma 6.1][Sipser2013]. The transitions of `hardwire d p` are lists built from those of
`d` and from the symbols of `p` by the list operations of the polynomial-time calculus, which
`fun_prop` assembles from the fields of keys, actions and descriptions, using the shared bit
coding rules in `CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime`.
The exact framed unary length of the generated description and a concrete quadratic upper bound
are proved separately in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SMNBounds`. The transformation is
offline; its runtime is not part of executing the generated description.

## Main definitions

* `Turing.MultiTapeTM.Universal.eTable`: the encoding of transition tables.

## Main results

* `Turing.MultiTapeTM.Universal.computableInPolyTime_hardwire`: the s-m-n theorem.
* `Turing.MultiTapeTM.Universal.computableInPolyTime_hardwire_comp`: composition rule for
  `hardwire` under `ComputableInPolyTime`.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Turing.MultiTapeTM.Universal

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-! ### Fields of keys, actions and descriptions -/

/-- Transition tables, the `table` field of `eDesc`: the concatenation of the framed entries, each
entry the framed `eKey` of its key followed by the `eAct` of its action. -/
abbrev eTable : List (Key × Act) ↪ List Bool := encList (encProd eKey eAct)

theorem computableInPolyTime_keyFields :
    ComputableInPolyTime (fun k : Key => (k.state, k.input, k.work)) eKey
      eKeyFields :=
  of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_key_state : ComputableInPolyTime Key.state eKey encUnary :=
  (fst _ _).comp computableInPolyTime_keyFields

@[fun_prop]
theorem computableInPolyTime_key_input : ComputableInPolyTime Key.input eKey eSym :=
  ((fst _ _).comp (snd _ _)).comp computableInPolyTime_keyFields

@[fun_prop]
theorem computableInPolyTime_key_work :
    ComputableInPolyTime Key.work eKey (encList eSym) :=
  ((snd _ _).comp (snd _ _)).comp computableInPolyTime_keyFields

theorem computableInPolyTime_actFields :
    ComputableInPolyTime (fun a : Act => (a.inputTape, a.workTapes, a.output, a.state)) eAct
      eActFields :=
  of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_act_inputTape :
    ComputableInPolyTime Act.inputTape eAct encSign :=
  (fst _ _).comp computableInPolyTime_actFields

@[fun_prop]
theorem computableInPolyTime_act_workTapes :
    ComputableInPolyTime Act.workTapes eAct (encList eTA) :=
  ((fst _ _).comp (snd _ _)).comp computableInPolyTime_actFields

@[fun_prop]
theorem computableInPolyTime_act_output : ComputableInPolyTime Act.output eAct eSym :=
  (((fst _ _).comp (snd _ _)).comp (snd _ _)).comp computableInPolyTime_actFields

@[fun_prop]
theorem computableInPolyTime_act_state : ComputableInPolyTime Act.state eAct eSym :=
  (((snd _ _).comp (snd _ _)).comp (snd _ _)).comp computableInPolyTime_actFields

theorem computableInPolyTime_descFields :
    ComputableInPolyTime (fun d : Desc => (d.tapes, d.q₀, d.table)) eDesc
      eDescFields :=
  of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_desc_tapes :
    ComputableInPolyTime Desc.tapes eDesc encUnary :=
  (fst _ _).comp computableInPolyTime_descFields

@[fun_prop]
theorem computableInPolyTime_desc_q₀ : ComputableInPolyTime Desc.q₀ eDesc encUnary :=
  ((fst _ _).comp (snd _ _)).comp computableInPolyTime_descFields

@[fun_prop]
theorem computableInPolyTime_desc_table :
    ComputableInPolyTime Desc.table eDesc eTable :=
  ((snd _ _).comp (snd _ _)).comp computableInPolyTime_descFields

namespace Hardwire

open Redirect

theorem vlift_eq_elim (i : Option ℕ) :
    vlift i = i.elim [some marker, none] fun b => if b = marker then [] else [some b] := by
  cases i <;> rfl

theorem redirectEntry_hardwire (e : Key × Act) :
    redirectEntry (fun q => 2 * q + 1) none [] 0 id e = fun s =>
      (⟨2 * e.1.state + 1, none, s :: e.1.work⟩,
        ⟨.zero, (none, vmove s e.2.inputTape) :: e.2.workTapes, e.2.output,
          e.2.state.map fun q => 2 * q + 1⟩) := by
  funext s
  simp [redirectEntry]

/-! ### The transitions of `hardwire d p` -/

theorem computableInPolyTime_writeEntries :
    ComputableInPolyTime (fun dp : Desc × List Bool => writeEntries dp.2 dp.1.tapes)
      (encProd eDesc encBits) eTable := by
  have := zipIdx encBool
  polytime [writeEntries, eTable]

theorem computableInPolyTime_redirect :
    ComputableInPolyTime (fun d : Desc => redirect (fun q => 2 * q + 1) none [] 0 id d.table)
      eDesc eTable := by
  simp only [redirect, redirectEntry_hardwire, vlift_eq_elim, vmove]
  fun_prop

end Hardwire

open Redirect Hardwire in
/-- **The s-m-n theorem**: the description with an input prefix built in,
`Turing.MultiTapeTM.Universal.hardwire d p`, is computed from `d` and `p` in polynomial time. -/
theorem computableInPolyTime_hardwire :
    ComputableInPolyTime (fun dp : Desc × List Bool => hardwire dp.1 dp.2)
      (encProd eDesc encBits) eDesc := by
  have := computableInPolyTime_writeEntries
  have := computableInPolyTime_redirect
  unfold hardwire
  exact eDesc_mk_polyTime (by polytime) (const 0) (by polytime [copyEntries, rewindEntries])

/-- `Turing.MultiTapeTM.Universal.hardwire` preserves polynomial-time computability under
composition. -/
@[fun_prop]
theorem computableInPolyTime_hardwire_comp {α : Type} {enc : α ↪ List Bool}
    {d : α → Desc} {p : α → List Bool}
    (hd : ComputableInPolyTime d enc eDesc)
    (hp : ComputableInPolyTime p enc encBits) :
    ComputableInPolyTime (fun a => hardwire (d a) (p a)) enc eDesc :=
  computableInPolyTime_hardwire.comp (hd.prod hp)

end Turing.MultiTapeTM.Universal
