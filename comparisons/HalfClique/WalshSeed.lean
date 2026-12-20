/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

-- upstream: local-only (external comparison clients)

import PCProof.WalshLayout
import CslibFrontier.Computability.Circuit.Boolean.SignedTranscript
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.WireNumber

/-!
# A native monotone test lower bound from Walsh span predicates

This external verification client numbers the inputs first, then the native gates
in their original order. Both models count constants as gates and allow sharing.
-/

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Signed

namespace WalshSeed
open scoped Classical

variable {n g s : ℕ}

private abbrev number (n g : ℕ) : Wire n g ≃ Fin (Fintype.card (Fin n) + g) :=
  (Wire.equivFin n g).trans (finCongr (by simp))

private theorem earlier (p : Program signature n g) (k : Fin g)
    (a : Fin (signature.Arity (p.lines k).op)) :
    number n g ((p.lines k).wires a) < number n g (.gate k) := by
  cases h : (p.lines k).wires a with
  | input i =>
    change i.val < n + k.val
    omega
  | gate j =>
    change n + j.val < n + k.val
    exact Nat.add_lt_add_left (p.lt_of_lines_wires_eq_gate k a j h) n

private noncomputable def bits (z : Fin n → Prop) : BitString n :=
  fun i => decide (z i)

/-- The Boolean function obtained by reading a predicate assignment as bits. -/
noncomputable def boolFn (f : (Fin n → Prop) → Prop) (x : BitString n) : Bool :=
  decide (f (fun i => x i = true))

/-- Number the wires of a native zero-NOT circuit without adding any gates. -/
noncomputable def toMono (c : Circuit signature n 1) (zero : c.program.cost notCost = 0) :
    PCL.MonoCircuit (Fin n) c.size where
  eval v z := c.program.trace interpretation (bits z) ((number n c.size).symm v) = true
  root := number n c.size (c.outputs 0)
  ports := finCongr (Fintype.card_fin n)
  input i z := by
    have e : Fin.castAdd c.size i =
        number n c.size (.input (finCongr (Fintype.card_fin n) i)) := Fin.ext rfl
    rw [e, Equiv.symm_apply_apply, Program.trace_input]
    exact decide_eq_true_iff
  gate v hv := by
    obtain ⟨w, rfl⟩ := (number n c.size).surjective v
    rw [Equiv.symm_apply_apply]
    cases w with
    | input i =>
      change Fintype.card (Fin n) ≤ i.val at hv
      rw [Fintype.card_fin] at hv
      omega
    | gate k =>
      have bound := earlier c.program k
      have value := fun x => c.program.trace_gate interpretation x k
      have free : notCost (c.program.lines k).op = 0 := by
        rw [Program.cost_eq_sum] at zero
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero k
          (Finset.mem_univ _)
      generalize c.program.lines k = l at bound value free
      obtain ⟨op, args⟩ := l
      cases op with
      | not => contradiction
      | const b =>
        left
        refine ⟨b = true, fun z => ?_⟩
        rw [value]
        rfl
      | and =>
        right
        refine ⟨_, _, bound 0, bound 1, Or.inl (fun z => ?_)⟩
        rw [value, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact Bool.and_eq_true_iff
      | or =>
        right
        refine ⟨_, _, bound 0, bound 1, Or.inr (fun z => ?_)⟩
        rw [value, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact Bool.or_eq_true_iff

/-- A direct translation preserving both the gate count and the output. -/
theorem computes (f : (Fin n → Prop) → Prop) (c : Circuit signature n 1)
    (zero : c.program.cost notCost = 0)
    (correct : ∀ x, c.eval interpretation x 0 = boolFn f x) :
    (toMono c zero).Computes f := by
  intro z
  change c.program.trace interpretation (bits z)
    ((number n c.size).symm (number n c.size (c.outputs 0))) = true ↔ f z
  rw [Equiv.symm_apply_apply]
  change c.eval interpretation (bits z) 0 = true ↔ f z
  rw [correct, boolFn, decide_eq_true_iff]
  have h : (fun i => bits z i = true) = z := by
    funext i
    exact propext decide_eq_true_iff
  rw [h]

theorem of_isTest {f : (Fin n → Prop) → Prop} (h : IsTest s (boolFn f)) :
    ∃ t ≤ s, ∃ C : PCL.MonoCircuit (Fin n) t, C.Computes f := by
  obtain ⟨c, hs, zero, eq⟩ := h
  exact ⟨c.size, hs, toMono c zero, computes f c zero eq⟩

/-- The arithmetic Walsh layout as a native Boolean function. -/
noncomputable def seed (q n : ℕ) : BitString n → Bool := boolFn (PCL.Walsh.language q n)

/-- A single alphabet works for all sufficiently large input lengths. -/
theorem exponential :
    ∃ q : ℕ, 0 < q ∧ (∀ L, Monotone (seed q L)) ∧
      ∀ L : ℕ, (384 + 4*q^16) * (4*q^16) ≤ L →
        ∀ s : ℕ, IsTest s (seed q L) → 2^(L/(4*q^16)) < s := by
  obtain ⟨q, hq, mono, hard⟩ := PCL.Walsh.exponential
  refine ⟨q, hq, ?_, ?_⟩
  · intro L x y hxy
    apply Bool.le_iff_imp.mpr
    simp only [seed, boolFn, decide_eq_true_iff]
    exact mono L (show (fun i => x i = true) ≤ (fun i => y i = true) from
      fun i => Bool.le_iff_imp.mp (hxy i))
  · intro L hL s test
    obtain ⟨t, hts, C, hc⟩ := of_isTest test
    exact (hard L hL t C hc).trans_le hts

end WalshSeed
