/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClockCount
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClockWitnesses
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyEventRows
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralSlices
import CslibFrontier.Computability.WordRAM.Trace.ObservedCount

/-!
# Weighted histories on the physical butterfly grid

Each bucket guesses a slot, a register row and an event at its active ticks. The
literal prefix initializes memory before those ticks. Only the bucket containing
the last physical row contributes the terminal weight, even for an empty clock.

## Main definitions

* `Tick` groups the public slot, register row and event guessed at one active tick.
* `lastWeight` assigns the terminal weight to the bucket containing `finalPos`.

## Main results

* `sum_bucket_histories` recovers the native path sum from the bucket assignments
  satisfying memory replay, register transitions and event emission.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers RowAdjacency BinaryChoice Jobs Circuits Circuits.Boolean PublicWiring PublicBuses Probe

variable {h low t r k w : ℕ}

open Classical in
/-- Summing the complete local tick assignments with the register, emission and replay
predicates gives the true native terminal path sum over the public binary choices. -/
private theorem sum_valid {R : Type*} [AddCommMonoid R]
    (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) (w : ℕ)
    (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (hs : ∀ i, Fits w (s.regs i))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (ha : adviceMemory advice (2 ^ w) = 0)
    (g : Result r → R) :
    let k := busWidth r w s.pc t
    let start := initialRow k s
    (∑ xs : Fin t → BinaryChoice.Slot w, ∑ ys : Fin t → Row r k,
      ∑ es, if Valid cmp family alu p start (adviceMemory advice) xs ys es then
        terminalWeight start ys g else 0) =
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach (adviceMemory advice))))).map
          (fun o => o.elim 0 (fun z => g z.result))).sum := by
  obtain ⟨emit⟩ := EventOutput.exists_family
  obtain ⟨addr⟩ := PublicWiring.exists_address
  obtain ⟨sel⟩ := PublicWiring.exists_select
  intro k start
  rw [← PublicCount.sum_observed emit addr sel cmp family alu w p hp t s hs advice ha]
  apply Finset.sum_congr rfl
  intro xs _
  rw [← (rowBits r k t).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro ys _
  exact count_events emit addr sel cmp family alu w p t s advice xs ys g

/-- All local data guessed at one active tick. -/
abbrev Tick (r k w : ℕ) := BinaryChoice.Slot w × Row r k × BitString (EventOutput.outputWidth w)

/-- Public choice guessed at an active tick. -/
def Tick.slot : Tick r k w → BinaryChoice.Slot w := Prod.fst

/-- Register word guessed at an active tick. -/
def Tick.row : Tick r k w → Row r k
  | (_, y, _) => y

/-- Probe and command guessed at an active tick. -/
def Tick.event : Tick r k w → BitString (EventOutput.outputWidth w)
  | (_, _, e) => e

/-- Address of the last physical row. -/
def finalPos (h low : ℕ) : Fin (2 ^ (h + low)) :=
  ⟨2 ^ (h + low) - 1, by have := Nat.two_pow_pos (h + low); omega⟩

private theorem replay_literals (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    replayMemory ((literals h low t advice).map (fun e =>
      Probe.readProbe (w + 1) w (e ∘ Fin.castAdd 3))) (fun _ => 0) =
      some (adviceMemory advice) := by
  simpa only [literals, paddedAdviceRows, List.map_append, List.map_replicate, List.map_map,
    Function.comp_def, Fin.append_left, id_eq] using
    Probe.replay_paddedAdviceRows advice (2 ^ (h + low)) t

private theorem ofFn_events (pre : List (BitString (EventOutput.outputWidth w)))
    (cap : pre.length + t = 2 ^ (h + low)) (z : ∀ l, Local pre.length cap.le (Tick r k w) l) :
    let event := field pre.length cap.le (@Tick.event r k w) (literalAt pre)
    let raw := fun l a o => event l a o ∘ Fin.castAdd 3
    List.ofFn (Memory.guessedEvents raw z) =
      (pre ++ List.ofFn (fun j => (histories pre.length cap.le _ z j).2.2)).map
        (fun v => Probe.readProbe (w + 1) w (v ∘ Fin.castAdd 3)) := by
  intro event raw
  change List.ofFn ((fun v => Probe.readProbe (w + 1) w (v ∘ Fin.castAdd 3)) ∘
    atRow event z) = _
  rw [← List.map_ofFn]
  congr 1
  apply List.ext_getElem (by simp [cap])
  intro i hi hj
  rw [List.getElem_ofFn]
  by_cases hp : i < pre.length
  · rw [List.getElem_append_left hp]
    have inactive : ¬(pre.length ≤ i ∧ i < pre.length + t) := by omega
    rw [atRow_field_inactive _ _ _ _ _ _ inactive]
    simp [literalAt, hp]
  · rw [List.getElem_append_right (Nat.le_of_not_gt hp), List.getElem_ofFn]
    let j : Fin t := ⟨i - pre.length, by simp only [List.length_ofFn] at hi; omega⟩
    have eqn : (⟨i, by simpa using hi⟩ : Fin (2 ^ (h + low))) = position pre.length cap.le j :=
      Fin.ext (by dsimp [position, j]; omega)
    rw [eqn, atRow_field]
    rfl

/-- Only the bucket containing the final physical word charges the terminal outcome. -/
def lastWeight {R : Type*} [Zero R] [One R] (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (start : Row r k) (g : Result r → R) (l : Lane h) (z : Local pre cap.le (Tick r k w) l) : R :=
  let q := Batcher.coordinates h low (finalPos h low)
  if l = q.1 then
    (readRow (field pre cap.le (@Tick.row r k w) (fun _ => start) l z q.2)).elim 0 g
  else 1

private theorem prod_lastWeight {R : Type*} [CommSemiring R] (pre : ℕ)
    (cap : pre + t = 2 ^ (h + low)) (start : Row r k) (g : Result r → R)
    (z : ∀ l, Local pre cap.le (Tick r k w) l) :
    (∏ l, lastWeight pre cap start g l (z l)) =
      terminalWeight start (fun j => (histories pre cap.le _ z j).2.1) g := by
  simp only [lastWeight, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, terminalWeight]
  apply congrArg (fun y => (readRow y).elim 0 g)
  change atRow (field pre cap.le (@Tick.row r k w) (fun _ => start)) z
    (finalPos h low) = _
  cases t with
  | zero =>
    rw [atRow_field_inactive]
    · simp [terminalRow]
    · omega
  | succ t =>
    have eqn : finalPos h low = position pre cap.le (Fin.last t) := by
      apply Fin.ext
      change 2 ^ (h + low) - 1 = pre + t
      omega
    rw [eqn, atRow_field]
    simp [terminalRow, Tick.row]

open Classical in
/-- Summing over physical buckets preserves the weight and multiplicity of every native path. -/
theorem sum_bucket_histories {R : Type*} [CommSemiring R]
    (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) (w : ℕ)
    (p : List (Instruction .exact r)) (hp : ∀ pc : ℕ, let f := fields p[pc]?
      Fits w f.first ∧ Fits w f.second ∧ Fits w f.third) (t : ℕ) (s : Registers r)
    (hs : ∀ i, Fits w (s.regs i)) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (ha : adviceMemory advice (2 ^ w) = 0) (bound : advice.length + t ≤ 2 ^ (h + low))
    (g : Result r → R) :
    let k := busWidth r w s.pc t
    let start := initialRow k s
    let pre := literals h low t advice
    let cap : pre.length + t = 2 ^ (h + low) := length_literals advice bound
    let row := field pre.length cap.le (@Tick.row r k w) (fun _ => start)
    let slot := field pre.length cap.le (@Tick.slot r k w) (fun _ => (false, 0))
    let event := field pre.length cap.le (@Tick.event r k w) (literalAt pre)
    let raw := fun l z o => event l z o ∘ Fin.castAdd 3
    (∑ z : ∀ l, Local pre.length cap.le (Tick r k w) l,
        let ys := atRow row z ∘ position pre.length cap.le
        let xs := atRow slot z ∘ position pre.length cap.le
        let es := atRow event z ∘ position pre.length cap.le
        if (replayMemory (List.ofFn (Memory.guessedEvents raw z)) (fun _ => 0)).isSome ∧
          BankAccepts cmp (clockSignals family alu w p) t xs (readRow start) ys ∧
          ∀ j, let y := PublicBuses.previous start ys j
            List.ofFn (es j) = EventOutput.format w (y .status).val
              (clockSignals family alu w p (readRow y) (xs j)).action
        then ∏ l, lastWeight pre.length cap start g l (z l) else 0) =
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach (adviceMemory advice))))).map
          (fun o => o.elim 0 (fun z => g z.result))).sum := by
  intro k start pre cap row slot event raw
  let term (v : Fin t → Tick r k w) :=
    if Valid cmp family alu p start (adviceMemory advice) (fun j => (v j).1)
      (fun j => (v j).2.1) (fun j => (v j).2.2) then terminalWeight start (fun j => (v j).2.1) g
    else 0
  trans ∑ v, term v
  · rw [← (histories pre.length cap.le _).sum_comp term]
    apply Finset.sum_congr rfl
    intro z _
    have get {B : Type} (f : Tick r k w → B) (lit : Fin (2 ^ (h + low)) → B) :
        atRow (field pre.length cap.le f lit) z ∘ position pre.length cap.le =
          fun j => f (histories pre.length cap.le _ z j) := by
      funext j
      exact atRow_field _ _ _ _ _ _
    simp only [ofFn_events pre cap, List.map_append, List.map_ofFn, replayMemory_append,
      replay_literals, Option.bind_some, prod_lastWeight, raw, row, slot, event, term, Valid, pre]
    rw [get (@Tick.slot r k w) (fun _ => (false, 0)),
      get (@Tick.row r k w) (fun _ => start),
      get (@Tick.event r k w) (literalAt pre)]
    split
    next ok => exact (ite_eq_left ok).symm
    next bad => exact (ite_eq_right bad).symm
  · rw [← sum_valid cmp family alu w p hp t s hs advice ha g]
    let e := Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => BinaryChoice.Slot w)
      (fun _ => Row r k × BitString (EventOutput.outputWidth w))
    rw [← e.symm.sum_comp term, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro xs _
    let e' := Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => Row r k)
      (fun _ => BitString (EventOutput.outputWidth w))
    rw [← e'.symm.sum_comp, Fintype.sum_prod_type]
    rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
