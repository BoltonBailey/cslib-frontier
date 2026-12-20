/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TakeDropUnary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeUnaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut

/-!
# `fun_prop` rules for list, option, number and test operations

These rules assemble `Turing.MultiTapeTM.ComputableInOWithOutput` certificates with explicit time
and charged-space bounds. `fun_prop` composes the primitives through
`Turing.MultiTapeTM.ComputableInOWithOutput.comp'`;
`Turing.MultiTapeTM.ComputableInOWithOutput.mono` then compares the assembled bounds with the
client's target bounds.

The list, option, bit-word and unary-number primitives are linear in their encoded arguments.
Captured framing, option-to-list and unary-length rules compose linearly via
`Turing.MultiTapeTM.ComputableInOWithOutput.comp_linear`, preserving the inner computation's bounds
without adding an output-length term. The registered binary `natSucc` and `natPred` certificates
instead have quadratic time and linear charged space. General equality `eq'` adds its explicit
product-of-lengths time charge and encoded-pair space charge; clients enable it locally. Tests
against a fixed value of a finite type and binary zero retain the tested computation's bounds,
whereas `isEmpty'` adds the computed list's encoded length to both time and space. A test takes
that computation as a premise, since its Boolean result does not determine the tested value's
encoding.

## Main results

* `Turing.MultiTapeTM.ComputableInOWithOutput.cons'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.snoc'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.tail'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.headD'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.isEmpty'`: linear-time list constructors, destructors
  and emptiness test.
* `Turing.MultiTapeTM.ComputableInOWithOutput.take'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.drop'`: prefixes and suffixes of a list, with a unary
  count.
* `Turing.MultiTapeTM.ComputableInOWithOutput.listAppend'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.delimit'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.undelimit'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.dropDelimited'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.bitsAppend'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.bitsTake'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.bitsDrop'`: list concatenation, framing and bit-string
  concatenation and cuts preserving producer bounds.
* `Turing.MultiTapeTM.ComputableInOWithOutput.some'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.optionIsNone`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.optionToList`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.optionToList'`: option construction, emptiness test
  and option-to-list conversion without assuming an inhabited payload type.
* `Turing.MultiTapeTM.ComputableInOWithOutput.unarySucc'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.unaryPred'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.bitsLengthUnary'`: unary arithmetic and unary length
  of a computed bit string.
* `Turing.MultiTapeTM.ComputableInOWithOutput.not'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.and'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.or'`: Boolean connectives.
* `Turing.MultiTapeTM.ComputableInOWithOutput.decideEq'`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.natIsZero'`: tests against a constant.
* `Turing.MultiTapeTM.ComputableInOWithOutput.eq'`: equality of computed values, enabled locally by
  a client.
* `Turing.MultiTapeTM.ComputableInOWithOutput.iteDecide`: case distinction on a decidable
  proposition.
-/

public section

namespace Turing.MultiTapeTM.ComputableInOWithOutput

variable {α γ : Type} {enc : α ↪ List Bool} {encIn : γ ↪ List Bool}
  {T S T₁ S₁ T₂ S₂ T₃ S₃ : γ → ℕ}

/-- The linear primitive `h` as a `fun_prop` rule. -/
local macro "linear_rule " n:ident " : " f:term " from " e₁:term " to " e₂:term " := " h:term :
    command =>
  `(@[fun_prop] theorem $n : ComputableInOWithOutput $f $e₁ $e₂
      (fun a => ($e₁ a).length) fun a => ($e₁ a).length := ComputableInDegree.inO_one $h)

linear_rule cons' : (fun p : α × List α => p.1 :: p.2) from (encProd enc (encList enc))
  to (encList enc) := ComputableInDegree.cons enc
linear_rule snoc' : (fun p : List α × α => p.1 ++ [p.2]) from (encProd (encList enc) enc)
  to (encList enc) := ComputableInDegree.snoc enc
linear_rule tail' : (fun l : List α => l.tail) from (encList enc) to (encList enc) :=
  ComputableInDegree.listTail enc

/-- Whether a computed list is empty. The list is a premise since a Boolean does not determine its
encoding. -/
@[fun_prop]
theorem isEmpty' {l : γ → List α} (hl : ComputableInOWithOutput l encIn (encList enc) T₁ S₁) :
    ComputableInOWithOutput (fun x => (l x).isEmpty) encIn encBool
      (fun x => T₁ x + (encList enc (l x)).length) fun x => S₁ x + (encList enc (l x)).length :=
  ComputableInOWithOutput.comp' (ComputableInDegree.listIsEmpty enc).inO_one hl

/-- The head of a framed list with a fixed default, in linear time and charged space. -/
@[fun_prop]
theorem headD' (d : α) : ComputableInOWithOutput (fun l : List α => l.headD d) (encList enc) enc
    (fun l => (encList enc l).length) fun l => (encList enc l).length :=
  (ComputableInDegree.listHeadD enc d).inO_one

/-- Wrap a value in `Option.some` under `encSilentOption`, in linear time and charged space. -/
@[fun_prop]
theorem some' : ComputableInOWithOutput (fun a : α => some a) enc (encSilentOption enc)
    (fun a => (enc a).length) fun a => (enc a).length :=
  (ComputableInDegree.optionSome (enc₁ := enc) (enc := encSilentOption enc)).inO_one

/-- Successor on unary natural numbers, in linear time and charged space. -/
@[fun_prop]
theorem unarySucc' : ComputableInOWithOutput (fun n : ℕ => n + 1) encUnary encUnary
    (fun n => (encUnary n).length) fun n => (encUnary n).length :=
  ComputableInDegree.unary_succ.inO_one

/-- Saturating predecessor on unary natural numbers, in linear time and charged space. -/
@[fun_prop]
theorem unaryPred' : ComputableInOWithOutput (fun n : ℕ => n - 1) encUnary encUnary
    (fun n => (encUnary n).length) fun n => (encUnary n).length :=
  ComputableInDegree.unary_pred.inO_one

/-- The first `n x` elements of `l x`, with the count in unary. -/
@[fun_prop]
theorem take' {l : γ → List α} {n : γ → ℕ}
    (hl : ComputableInOWithOutput l encIn (encList enc) T₁ S₁)
    (hn : ComputableInOWithOutput n encIn encUnary T₂ S₂) :
    ComputableInOWithOutput (fun x => (l x).take (n x)) encIn (encList enc)
      (fun x => T₁ x + T₂ x + (encProd (encList enc) encUnary (l x, n x)).length)
      fun x => S₁ x + S₂ x + (encProd (encList enc) encUnary (l x, n x)).length :=
  ComputableInOWithOutput.comp' (f := fun p : List α × ℕ => p.1.take p.2)
    (ComputableInDegree.takeUnary enc).inO_one (hl.prod hn)

/-- All but the first `n x` elements of `l x`, with the count in unary. -/
@[fun_prop]
theorem drop' {l : γ → List α} {n : γ → ℕ}
    (hl : ComputableInOWithOutput l encIn (encList enc) T₁ S₁)
    (hn : ComputableInOWithOutput n encIn encUnary T₂ S₂) :
    ComputableInOWithOutput (fun x => (l x).drop (n x)) encIn (encList enc)
      (fun x => T₁ x + T₂ x + (encProd (encList enc) encUnary (l x, n x)).length)
      fun x => S₁ x + S₂ x + (encProd (encList enc) encUnary (l x, n x)).length :=
  ComputableInOWithOutput.comp' (f := fun p : List α × ℕ => p.1.drop p.2)
    (ComputableInDegree.dropUnary enc).inO_one (hl.prod hn)

attribute [fun_prop] natSucc natPred

/-- The negation of a computed Boolean. -/
@[fun_prop]
theorem not' {b : γ → Bool} (hb : ComputableInOWithOutput b encIn encBool T S) :
    ComputableInOWithOutput (fun x => !b x) encIn encBool T S :=
  (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool) not).inO_one.comp_linear hb

/-- The conjunction of two computed Booleans. -/
@[fun_prop]
theorem and' {a b : γ → Bool} (ha : ComputableInOWithOutput a encIn encBool T₁ S₁)
    (hb : ComputableInOWithOutput b encIn encBool T₂ S₂) :
    ComputableInOWithOutput (fun x => a x && b x) encIn encBool (fun x => T₁ x + T₂ x)
      fun x => S₁ x + S₂ x :=
  (ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun q : Bool × Bool => q.1 && q.2).inO_one.comp_linear (ha.prod hb)

/-- The disjunction of two computed Booleans. -/
@[fun_prop]
theorem or' {a b : γ → Bool} (ha : ComputableInOWithOutput a encIn encBool T₁ S₁)
    (hb : ComputableInOWithOutput b encIn encBool T₂ S₂) :
    ComputableInOWithOutput (fun x => a x || b x) encIn encBool (fun x => T₁ x + T₂ x)
      fun x => S₁ x + S₂ x :=
  (ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun q : Bool × Bool => q.1 || q.2).inO_one.comp_linear (ha.prod hb)

/-- Whether two computed values agree. This is not a global `fun_prop` rule, since it would also
apply to tests against a constant, which have cheaper rules; a client enables it locally. -/
theorem eq' [DecidableEq α] {a b : γ → α} (ha : ComputableInOWithOutput a encIn enc T₁ S₁)
    (hb : ComputableInOWithOutput b encIn enc T₂ S₂) :
    ComputableInOWithOutput (fun x => decide (a x = b x)) encIn encBool
      (fun x => T₁ x + T₂ x +
        ((enc (a x)).length + 1) * ((enc (a x)).length + (enc (b x)).length + 1))
      fun x => S₁ x + S₂ x + (encProd enc enc (a x, b x)).length :=
  (eq enc).comp' (ha.prod hb)

/-- Whether a computed option is empty, within the bounds of the option. -/
@[fun_prop]
theorem optionIsNone {o : γ → Option α}
    (h : ComputableInOWithOutput o encIn (encSilentOption enc) T S) :
    ComputableInOWithOutput (fun x => (o x).isNone) encIn encBool T S :=
  (not' h.optionIsSome).of_enc_eq fun x => by cases o x <;> rfl

/-- Convert an option to a zero- or one-element list in linear time and space, without assuming `α`
is inhabited. -/
theorem optionToList :
    ComputableInOWithOutput (Option.toList (α := α)) (encSilentOption enc) (encList enc)
    (fun o => (encSilentOption enc o).length) fun o => (encSilentOption enc o).length := by
  rcases isEmpty_or_nonempty α with h | h
  · exact (const []).of_enc_eq fun | none => rfl | some a => isEmptyElim a
  · obtain ⟨d⟩ := h
    have hsingle : ComputableInOWithOutput (fun a : α => [a]) enc (encList enc)
        (fun a => (enc a).length) fun a => (enc a).length :=
      of_linear (.of_delimit fun _ => by rw [encList_cons, encList_nil, List.append_nil])
    refine (((optionIsSome id').ite (hsingle.comp_linear (optionGetD d id'))
      (const [])).of_enc_eq fun o => by cases o <;> rfl).mono 2 (fun _ => ?_) fun _ => ?_
    all_goals split_ifs <;> omega

/-- Convert a computed option to a zero- or one-element list, within the bounds of the option. -/
@[fun_prop]
theorem optionToList' {o : γ → Option α}
    (h : ComputableInOWithOutput o encIn (encSilentOption enc) T S) :
    ComputableInOWithOutput (fun x => (o x).toList) encIn (encList enc) T S :=
  optionToList.comp_linear h

/-- Concatenate two computed framed lists, adding their bounds. -/
@[fun_prop]
theorem listAppend' {u v : γ → List α} (hu : ComputableInOWithOutput u encIn (encList enc) T₁ S₁)
    (hv : ComputableInOWithOutput v encIn (encList enc) T₂ S₂) :
    ComputableInOWithOutput (fun x => u x ++ v x) encIn (encList enc) (fun x => T₁ x + T₂ x)
      fun x => S₁ x + S₂ x :=
  (ComputableInDegree.listAppend enc).inO_one.comp_linear (hu.prod hv)

/-- Frame a computed bit string, within its bounds. -/
@[fun_prop]
theorem delimit' {w : γ → List Bool} (hw : ComputableInOWithOutput w encIn encBits T S) :
    ComputableInOWithOutput (fun x => delimit (w x)) encIn encBits T S :=
  (of_linear (ComputableInDegree.of_delimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl)).comp_linear hw

/-- Read the first framed word of a computed bit string, within its bounds. -/
@[fun_prop]
theorem undelimit' {w : γ → List Bool} (hw : ComputableInOWithOutput w encIn encBits T S) :
    ComputableInOWithOutput (fun x => undelimit (w x)) encIn encBits T S :=
  (of_linear (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl)).comp_linear hw

/-- Drop the first framed word of a computed bit string, within its bounds. -/
@[fun_prop]
theorem dropDelimited' {w : γ → List Bool} (hw : ComputableInOWithOutput w encIn encBits T S) :
    ComputableInOWithOutput (fun x => dropDelimited (w x)) encIn encBits T S :=
  (of_linear (ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
    fun _ => rfl)).comp_linear hw

/-- Concatenate two computed bit strings, adding their bounds. -/
@[fun_prop]
theorem bitsAppend' {u v : γ → List Bool} (hu : ComputableInOWithOutput u encIn encBits T₁ S₁)
    (hv : ComputableInOWithOutput v encIn encBits T₂ S₂) :
    ComputableInOWithOutput (fun x => u x ++ v x) encIn encBits (fun x => T₁ x + T₂ x)
      fun x => S₁ x + S₂ x :=
  hu.append hv fun _ => rfl

/-- Take a unary number of bits from a computed bit string, adding the bounds. -/
@[fun_prop]
theorem bitsTake' {w : γ → List Bool} {n : γ → ℕ}
    (hw : ComputableInOWithOutput w encIn encBits T₁ S₁)
    (hn : ComputableInOWithOutput n encIn encUnary T₂ S₂) :
    ComputableInOWithOutput (fun x => (w x).take (n x)) encIn encBits
      (fun x => T₁ x + T₂ x) fun x => S₁ x + S₂ x :=
  ComputableInDegree.bitsTake.inO_one.comp_linear (hw.prod hn)

/-- Drop a unary number of bits from a computed bit string, adding the bounds. -/
@[fun_prop]
theorem bitsDrop' {w : γ → List Bool} {n : γ → ℕ}
    (hw : ComputableInOWithOutput w encIn encBits T₁ S₁)
    (hn : ComputableInOWithOutput n encIn encUnary T₂ S₂) :
    ComputableInOWithOutput (fun x => (w x).drop (n x)) encIn encBits
      (fun x => T₁ x + T₂ x) fun x => S₁ x + S₂ x :=
  ComputableInDegree.bitsDrop.inO_one.comp_linear (hw.prod hn)

/-- The unary length of a computed bit string, within its bounds. -/
@[fun_prop]
theorem bitsLengthUnary' {w : γ → List Bool} (hw : ComputableInOWithOutput w encIn encBits T S) :
    ComputableInOWithOutput (fun x => (w x).length) encIn encUnary T S :=
  lengthUnary.comp_linear hw

/-- Whether a computed value of a finite type equals a fixed value. -/
@[fun_prop]
theorem decideEq' [Finite α] [DecidableEq α] (c : α) {v : γ → α}
    (hv : ComputableInOWithOutput v encIn enc T S) :
    ComputableInOWithOutput (fun x => decide (v x = c)) encIn encBool T S :=
  (ComputableInDegree.of_finite (encIn := enc) (encMid := encBool)
    fun a => decide (a = c)).inO_one.comp_linear hv

/-- Whether a computed binary number is zero. -/
@[fun_prop]
theorem natIsZero' {n : γ → ℕ} (hn : ComputableInOWithOutput n encIn encNat T S) :
    ComputableInOWithOutput (fun x => decide (n x = 0)) encIn encBool T S :=
  natIsZero.comp_linear hn

/-- Case distinction on a decidable proposition, through its computed `decide`. -/
@[fun_prop]
theorem iteDecide {β : Type} {encOut : β ↪ List Bool} {c : γ → Prop} [DecidablePred c]
    {f g : γ → β} (hc : ComputableInOWithOutput (fun x => decide (c x)) encIn encBool T₁ S₁)
    (hf : ComputableInOWithOutput f encIn encOut T₂ S₂)
      (hg : ComputableInOWithOutput g encIn encOut T₃ S₃) :
    ComputableInOWithOutput (fun x => if c x then f x else g x) encIn encOut
      (fun x => T₁ x + if decide (c x) then T₂ x else T₃ x)
      fun x => S₁ x + if decide (c x) then S₂ x else S₃ x :=
  (hc.ite hf hg).of_enc_eq fun x => by simp only [decide_eq_true_eq]

-- Registered again so that a Boolean condition is tried here before `iteDecide`.
attribute [fun_prop] ite

end Turing.MultiTapeTM.ComputableInOWithOutput
