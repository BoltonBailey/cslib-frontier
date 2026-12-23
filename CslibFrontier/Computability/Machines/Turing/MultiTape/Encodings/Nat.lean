/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.TransducerDefs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer.Copy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer -- shake: keep

/-!
# The successor, predecessor and zero test in binary

`encNat`, reexported from `Encodings.Nat.Bits`, encodes a natural number by its binary digits,
least significant first (`Nat.bits`).
Each of the three counter operations is computed by one streaming transducer that reads its input
once and uses no work tape:

* the successor's state is the carry: on each digit `b` in carry `c` it emits `c ^^ b` and keeps
  the carry `c && b`, and at the end it emits a final `1` exactly when a carry remains;
* the predecessor turns the borrowed `0`s into `1`s and the first `1` into a `0`, which it holds
  back until a further digit shows that it is not the leading digit, and then copies the rest;
* the zero test emits whether the input was empty.

## Main definitions

* `Turing.MultiTapeTM.encNat3`: framed binary encoding of triples of natural numbers.
* `Turing.MultiTapeTM.NatSucc.succTransducer`: the retained binary-successor transducer.
* `Turing.MultiTapeTM.NatPred.predTransducer`: the retained binary-predecessor transducer.
* `Turing.MultiTapeTM.NatPred.isZeroTransducer`: the retained binary-zero-test transducer.

## Main results

* `Turing.MultiTapeTM.NatSucc.run_succTransducer_q₀`,
  `Turing.MultiTapeTM.NatPred.run_predTransducer_q₀`,
  `Turing.MultiTapeTM.NatPred.run_isZeroTransducer_q₀`: correctness of the streaming transducers
  from their initial states.
* `Turing.MultiTapeTM.computableInTimeAndSpace_succ`,
  `Turing.MultiTapeTM.computableInTimeAndSpace_pred`,
  `Turing.MultiTapeTM.computableInTimeAndSpace_isZero`: the operations are computable within
  `2 * (encNat n).length + 3` steps and zero work space.
* `Turing.MultiTapeTM.ComputableInDegree.natSucc`,
  `Turing.MultiTapeTM.ComputableInDegree.natPred`,
  `Turing.MultiTapeTM.ComputableInDegree.natIsZero`: their linear degree forms.
-/
namespace Turing.MultiTapeTM

/-- The framed binary encoding of triples of natural numbers. -/
public abbrev encNat3 : ℕ × ℕ × ℕ ↪ List Bool := encProd encNat (encProd encNat encNat)

namespace NatSucc

/-- The successor as a transducer: the state is the carry, initially set. -/
public def succTransducer : Transducer Bool Bool where
  q₀ := true
  step c b := (c && b, [c ^^ b])
  final c := if c then [true] else []
  length_step_le _ _ := by simp
  length_final_le c := by cases c <;> simp

/-- Running `succTransducer` from carry `c` on a bit list `l` agrees with `incr c l`. -/
public lemma run_succTransducer (c : Bool) (l : List Bool) :
    succTransducer.run c l = incr c l := by
  induction l generalizing c with
  | nil => cases c <;> rfl
  | cons b l ih =>
    rw [Transducer.run_cons, ih]
    cases c <;> cases b <;> simp [succTransducer, incr]

/-- The successor transducer, started in its designated initial state, computes binary
successor. -/
public lemma run_succTransducer_q₀ (n : ℕ) :
    succTransducer.run succTransducer.q₀ n.bits = (n + 1).bits := by
  change succTransducer.run true n.bits = (n + 1).bits
  rw [NatSucc.bits_succ, ← run_succTransducer]

end NatSucc

namespace NatPred

/-- The predecessor as a transducer. In the borrow state `none` each `0` becomes `1`; the first
`1` becomes a pending `0` (state `some false`), emitted only once a further digit shows it is not
the leading digit; from then on (state `some true`) the digits are copied. -/
public def predTransducer : Transducer Bool (Option Bool) where
  q₀ := none
  step
    | none, false => (none, [true])
    | none, true => (some false, [])
    | some false, b => (some true, [false, b])
    | some true, b => (some true, [b])
  final _ := []
  length_step_le q b := by rcases q with _ | _ | _ <;> cases b <;> simp
  length_final_le _ := by simp

private lemma run_predTransducer_pending (l : List Bool) :
    predTransducer.run (some false) l = if l = [] then [] else false :: l := by
  cases l with
  | nil => rfl
  | cons b l =>
    change [false, b] ++ predTransducer.run (some true) l = _
    rw [Transducer.run_eq_self predTransducer (some true) (fun _ => rfl) rfl]
    rfl

/-- Running `predTransducer` from the initial borrow state `none` on `n.bits` yields
`(n - 1).bits`. -/
public lemma run_predTransducer (n : ℕ) : predTransducer.run none n.bits = (n - 1).bits := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · rw [Nat.bit0_bits m (by omega), show 2 * m - 1 = 2 * (m - 1) + 1 by omega,
          Nat.bit1_bits, ← ih m (by omega)]
        rfl
    · rw [Nat.bit1_bits, Nat.add_sub_cancel]
      change predTransducer.run (some false) m.bits = _
      rw [run_predTransducer_pending]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · rw [Nat.bit0_bits m hm.ne']
        simp [hm.ne']

/-- The predecessor transducer, started in its designated initial state, computes saturating
binary predecessor. -/
public lemma run_predTransducer_q₀ (n : ℕ) :
    predTransducer.run predTransducer.q₀ n.bits = (n - 1).bits := by
  change predTransducer.run none n.bits = (n - 1).bits
  exact run_predTransducer n

/-- The zero test as a transducer: the state records that no digit has been read yet. -/
public def isZeroTransducer : Transducer Bool Bool where
  q₀ := true
  step _ _ := (false, [])
  final b := [b]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

/-- Running `isZeroTransducer` from state `q` on `l` emits the singleton bit `[q && l.isEmpty]`. -/
public lemma run_isZeroTransducer (q : Bool) (l : List Bool) :
    isZeroTransducer.run q l = [q && l.isEmpty] := by
  induction l generalizing q with
  | nil => simp [isZeroTransducer]
  | cons b l ih =>
    change [] ++ isZeroTransducer.run false l = _
    simp [ih]

/-- The zero-test transducer, started in its designated initial state, emits the Boolean zero
test. -/
public lemma run_isZeroTransducer_q₀ (n : ℕ) :
    isZeroTransducer.run isZeroTransducer.q₀ n.bits = [decide (n = 0)] := by
  change isZeroTransducer.run true n.bits = [decide (n = 0)]
  rw [run_isZeroTransducer]
  congr 1
  rw [Bool.true_and, Bool.eq_iff_iff, List.isEmpty_iff, Nat.bits_eq_nil,
    decide_eq_true_iff]

end NatPred

/-- A transducer certificate on `encNat` is linear in time and work space. -/
private theorem ComputableInTimeAndSpace.linear {β : Type} {encOut : β ↪ List Bool} {f : ℕ → β}
    (h : ComputableInTimeAndSpace f encNat encOut (fun n => 2 * (encNat n).length + 3)
      (fun _ => 0)) :
    ComputableInDegree f encNat encOut 1 1 :=
  ComputableInDegree.of_bounds ⟨3, fun _ => by simp only [pow_one]; omega⟩
    (DegreeBounded.const 0) h

open NatSucc in
/-- **Binary successor in linear time and zero work space.** One streaming transducer computes
`n + 1` from `encNat n` within `2 * (encNat n).length + 3` steps without work tapes. -/
public theorem computableInTimeAndSpace_succ :
    ComputableInTimeAndSpace (· + 1) encNat encNat (fun n => 2 * (encNat n).length + 3)
      (fun _ => 0) :=
  ⟨0, _, inferInstance, succTransducer.toTM, fun n => by
    rw [encNat_apply, encNat_apply, bits_succ, ← run_succTransducer]
    exact succTransducer.computesInTimeAndSpace_toTM n.bits⟩

/-- Binary successor in linear time and work space, from `computableInTimeAndSpace_succ`. -/
public theorem ComputableInDegree.natSucc :
    ComputableInDegree (· + 1) encNat encNat 1 1 :=
  computableInTimeAndSpace_succ.linear

open NatPred in
/-- **Binary predecessor in linear time and zero work space.** One streaming transducer computes
`n - 1` (so `0 ↦ 0`) from `encNat n` within `2 * (encNat n).length + 3` steps without work
tapes. -/
public theorem computableInTimeAndSpace_pred :
    ComputableInTimeAndSpace (· - 1) encNat encNat (fun n => 2 * (encNat n).length + 3)
      (fun _ => 0) :=
  ⟨0, _, inferInstance, predTransducer.toTM, fun n => by
    rw [encNat_apply, encNat_apply, ← run_predTransducer]
    exact predTransducer.computesInTimeAndSpace_toTM n.bits⟩

/-- Binary predecessor in linear time and work space, from `computableInTimeAndSpace_pred`. -/
public theorem ComputableInDegree.natPred :
    ComputableInDegree (· - 1) encNat encNat 1 1 :=
  computableInTimeAndSpace_pred.linear

open NatPred in
/-- **Binary zero test in linear time and zero work space.** One streaming transducer decides
`n = 0` from `encNat n` within `2 * (encNat n).length + 3` steps without work tapes. -/
public theorem computableInTimeAndSpace_isZero :
    ComputableInTimeAndSpace (fun n => decide (n = 0)) encNat encBool
      (fun n => 2 * (encNat n).length + 3) (fun _ => 0) :=
  ⟨0, _, inferInstance, isZeroTransducer.toTM, fun n => by
    beta_reduce
    rw [encNat_apply, encBool_apply, show decide (n = 0) = (true && n.bits.isEmpty) by
      rw [Bool.true_and, Bool.eq_iff_iff, List.isEmpty_iff, Nat.bits_eq_nil,
        decide_eq_true_iff], ← run_isZeroTransducer]
    exact isZeroTransducer.computesInTimeAndSpace_toTM n.bits⟩

/-- Binary zero test in linear time and work space, from `computableInTimeAndSpace_isZero`. -/
public theorem ComputableInDegree.natIsZero :
    ComputableInDegree (fun n => decide (n = 0)) encNat encBool 1 1 :=
  computableInTimeAndSpace_isZero.linear

end Turing.MultiTapeTM
