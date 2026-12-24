/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Verifier

/-!
# The native counting-machine characterization of #P

Every verifier-defined `#P` function is the accepting count of one fixed finite-control native
List-choice machine, with a polynomial all-branches clock in the encoded instance length.
The converse uses the certified binary replay checker. The reverse construction also preserves
the rejecting count: each unsuccessful witness contributes exactly one rejecting branch.

The machine, number of tapes, finite state type and clock are fixed before the input. For an
arbitrary instance encoding the halting contract is on its image; specializing to `encBits`
covers every binary input. `Classes.SharpP.GapMachine` uses balanced verdict routing to realize
arbitrary #P differences and prove the signed `GapP` characterization.

## Main results

* `Turing.MultiTapeCTM.exists_verifier_counting_machine`: exact accepting and rejecting counts.
* `Cslib.Complexity.mem_SharpP_iff_exists_machine`: the bidirectional #P characterization.
* `Cslib.Complexity.SharpP.exists_extension`: a total word extension of a counting function.

## References

* [L. Valiant, *The complexity of computing the permanent*][Valiant1979]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]

The native construction and earlier formalization credits are in `MultiTape.Counting.Verifier`;
the forward certified checker and its source credit are in `Classes.SharpP.Machine`.
-/

public section

open Cslib Turing Turing.MultiTapeTM

namespace Turing.MultiTapeCTM

variable {α : Type}

/-- Exact accepting and rejecting branch counts of a halting counting machine whose output multiset
is a permutation of `verifier (a, ·)` over all `m`-bit strings. -/
theorem acceptCount_and_rejectCount_of_perm_enumList {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapeCTM k Bool State) (steps : ℕ) (cfg : Cfg k Bool State input)
    (hhalt : machine.HaltsWithin steps cfg) {verifier : α × List Bool → Bool} {a : α} {m : ℕ}
    (hp : ((machine.runList steps cfg).map Cfg.output).Perm
      ((BitString.enumList m).map fun word => encBool (verifier (a, word)))) :
    machine.acceptCount steps cfg = Complexity.acceptCount verifier a m ∧
      machine.rejectCount steps cfg = 2 ^ m - Complexity.acceptCount verifier a m := by
  have hverdict (verdict : Bool) :
      machine.branchCount (fun out => (out == [true]) == verdict) steps cfg =
        (Finset.univ.filter fun word : BitString m =>
          verifier (a, List.ofFn word) = verdict).card := by
    rw [hhalt.branchCount_eq_countP]
    have hcount := hp.countP_eq (fun out => (out == [true]) == verdict)
    simp only [List.countP_map, Function.comp_def] at hcount
    rw [hcount]
    simpa [List.countP_map, Function.comp_def, encBool_apply] using
      BitString.countP_enumList m fun word => verifier (a, word) == verdict
  refine ⟨by simpa [acceptCount, Complexity.acceptCount] using hverdict true, ?_⟩
  have := Complexity.acceptCount_add_card_filter_eq_false (V := verifier) (a := a) (n := m)
  have hrej : machine.rejectCount steps cfg =
      (Finset.univ.filter fun word : BitString m => verifier (a, List.ofFn word) = false).card := by
    simpa [rejectCount] using hverdict false
  rw [hrej]
  lia

/-- Actual native guess-and-verify has one branch per witness, with both verdict counts exact.
Preparation, framing, buffers and tidy restoration are included in the polynomial clock. -/
theorem exists_verifier_counting_machine (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (verifier : α × List Bool → Bool)
    (hverify : ComputableInPolyTime verifier (encProd enc encBits) encBool) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
      (clock : Polynomial ℕ), machine.Nonblocking ∧ ∀ a,
        machine.HaltsWithin (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) ∧
        machine.acceptCount (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) =
          Complexity.acceptCount verifier a (p.eval (enc a).length) ∧
        machine.rejectCount (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) =
          2 ^ (p.eval (enc a).length) -
            Complexity.acceptCount verifier a (p.eval (enc a).length) := by
  obtain ⟨k, State, hfinite, machine, clock, hnon, hm⟩ :=
    exists_verifier_machine enc p verifier hverify
  exact ⟨k, State, hfinite, machine, clock, hnon, fun a =>
    ⟨(hm a).1, acceptCount_and_rejectCount_of_perm_enumList machine _ _ (hm a).1 (hm a).2⟩⟩

end Turing.MultiTapeCTM

namespace Cslib.Complexity

variable {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}

/-- The verifier definition of #P is exactly polynomial-time native accepting-path counting.
All machine parameters are fixed before the encoded instance; every branch halts without
getting stuck. The constructed machines have globally nonblocking transition tables. -/
theorem mem_SharpP_iff_exists_machine :
    f ∈ SharpP enc ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
        (clock : Polynomial ℕ), machine.Nonblocking ∧ ∀ a,
          machine.HaltsWithin (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) ∧
          machine.acceptCount (clock.eval (enc a).length)
            (Cfg.init machine.initial (enc a)) = f a := by
  constructor
  · rintro ⟨p, verifier, hverify, hf⟩
    obtain ⟨k, State, hfinite, machine, clock, hnon, hm⟩ :=
      MultiTapeCTM.exists_verifier_counting_machine enc p verifier hverify
    exact ⟨k, State, hfinite, machine, clock, hnon,
      fun a => ⟨(hm a).1, (hm a).2.1.trans (hf a).symm⟩⟩
  · rintro ⟨k, State, hfinite, machine, clock, _, hm⟩
    exact (funext fun a => (hm a).2.symm) ▸ machine.acceptCount_mem_SharpP enc clock

/-- A `#P` function on an arbitrary encoded type extends to a `#P` function on all words. The
extension counts branches halted by the machine's polynomial clock even on malformed codes. -/
theorem SharpP.exists_extension (hf : f ∈ SharpP enc) :
    ∃ g ∈ SharpP encBits, ∀ a, g (enc a) = f a := by
  obtain ⟨k, State, hfinite, machine, clock, _, hm⟩ := mem_SharpP_iff_exists_machine.mp hf
  exact ⟨_, machine.acceptCount_mem_SharpP encBits clock, fun a => (hm a).2⟩

end Cslib.Complexity
