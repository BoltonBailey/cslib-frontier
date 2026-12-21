/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Foundations.Data.List.LastOccurrence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.LastOccurrence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Executable copy-chain predecessors

List the original pins in order and record the label each pin reads. Allocate a copy gate
at `labels + p` for pin `p`. Its first input reads the original label if this is its first
use, or the copy for the preceding use. The two cases reserve output ports zero and one,
respectively. This supplies one slot of the executable fan-out construction for #8457.

## Main results

* `Cslib.copyChainPredecessor_injective`: distinct copies read distinct supplying ports.
* `Cslib.eq_source_of_copyChain`: the copy equations propagate the original label value.
* `Cslib.eq_predecessor_of_copyChain_sources`: assigning the original values satisfies
  the predecessor equations.
* `Cslib.computableInPolyTime_copyChainPredecessor`: compute the supplying port from binary
  labels and a unary pin index.
-/

public section

namespace Cslib

open Cslib.ForMathlib.List (lastOcc lastOcc_eq_none lastOcc_eq_some)

/-- The first input of the copy at `labels + p` reads an original port zero or a preceding
copy's port one. Labels are read from `qs` with a zero fallback. -/
@[expose] def copyChainPredecessor (qs : List ℕ) (labels p : ℕ) : ℕ × Bool :=
  match lastOcc qs (qs.getD p 0) p with
  | none => (qs.getD p 0, false)
  | some q => (labels + q, true)

/-- Each supplying port is the first input of at most one copy gate. -/
theorem copyChainPredecessor_injective (qs : List ℕ) (labels : ℕ) :
    Function.Injective (copyChainPredecessor qs labels) := by
  have hne (p q : ℕ) (hpq : p < q) : copyChainPredecessor qs labels p ≠
      copyChainPredecessor qs labels q := by
    intro h
    unfold copyChainPredecessor at h
    cases hp : lastOcc qs (qs.getD p 0) p <;> cases hq : lastOcc qs (qs.getD q 0) q <;>
      simp only [hp, hq] at h
    · exact (lastOcc_eq_none.mp hq) p hpq (congrArg Prod.fst h)
    · exact Bool.false_ne_true (congrArg Prod.snd h)
    · exact Bool.false_ne_true (congrArg Prod.snd h.symm)
    · rename_i prev₁ prev₂
      obtain rfl : prev₁ = prev₂ := Nat.add_left_cancel (congrArg Prod.fst h)
      obtain ⟨hprev, hlabel, _⟩ := lastOcc_eq_some hp
      obtain ⟨_, hlabel', hlast⟩ := lastOcc_eq_some hq
      exact hlast p hprev hpq (hlabel.symm.trans hlabel')
  intro p q h
  rcases lt_trichotomy p q with hpq | hpq | hqp
  · exact (hne p q hpq h).elim
  · exact hpq
  · exact (hne q p hqp h.symm).elim

/-- When a source is an original label, its predecessor lies before the new copy. -/
theorem copyChainPredecessor_fst_lt {qs : List ℕ} {labels p : ℕ}
    (hp : qs.getD p 0 < labels) : (copyChainPredecessor qs labels p).1 < labels + p := by
  unfold copyChainPredecessor
  split
  · exact hp.trans_le (Nat.le_add_right _ _)
  · rename_i q hq
    exact Nat.add_lt_add_left (lastOcc_eq_some hq).1 _

/-- A valuation satisfying the copy equations reads the original value at every copied pin. -/
theorem eq_source_of_copyChain (qs : List ℕ) (labels : ℕ) (val : ℕ → Bool)
    (hcopy : ∀ p < qs.length, val (labels + p) = val (copyChainPredecessor qs labels p).1)
    (p : ℕ) (hp : p < qs.length) : val (labels + p) = val (qs.getD p 0) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rw [hcopy p hp]
    unfold copyChainPredecessor
    split
    · rfl
    · rename_i q hq
      obtain ⟨hlt, hlabel, _⟩ := lastOcc_eq_some hq
      exact (ih q hlt (hlt.trans hp)).trans (congrArg val hlabel)

/-- If each copy has its original source value, it agrees with its predecessor. -/
theorem eq_predecessor_of_copyChain_sources (qs : List ℕ) (labels : ℕ) (val : ℕ → Bool)
    (hsource : ∀ p < qs.length, val (labels + p) = val (qs.getD p 0))
    (p : ℕ) (hp : p < qs.length) : val (labels + p) = val (copyChainPredecessor qs labels p).1 := by
  unfold copyChainPredecessor
  split
  · exact hsource p hp
  · rename_i q hq
    obtain ⟨hlt, hlabel, _⟩ := lastOcc_eq_some hq
    rw [hsource p hp, hsource q (hlt.trans hp), hlabel]

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.ForMathlib.List (computableInPolyTime_lastOcc)

/-- Compute a copy input's supplying port. Labels and the result index are binary, and the
scan bound is unary. The result encodes the label first and the port bit second. -/
theorem computableInPolyTime_copyChainPredecessor {α : Type} {inp : α ↪ List Bool}
    {qs : α → List ℕ} {labels p : α → ℕ}
    (hqs : ComputableInPolyTime qs inp (encList encNat))
    (hlabels : ComputableInPolyTime labels inp encNat)
    (hp : ComputableInPolyTime p inp encUnary) :
    ComputableInPolyTime (fun a => copyChainPredecessor (qs a) (labels a) (p a)) inp
      (encProd encNat encBool) := by
  unfold copyChainPredecessor
  option_match_to_elim
  apply optionElimWithInput (encB := encUnary)
  · exact computableInPolyTime_lastOcc hqs (listGetDWithInput hqs hp 0) hp
  · polytime
  · exact (binary_add' (hlabels.comp (fst inp encUnary))
      (unary_to_binary.comp (snd inp encUnary))).prod (.const true)

/-- The copy chain skips a use of another label and always reads the nearest prior use. -/
private example : ([0, 1, 2, 3] : List ℕ).map (copyChainPredecessor [5, 9, 5, 5] 10) =
    [(5, false), (9, false), (10, true), (12, true)] := by decide

end Cslib
