/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Generation
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Computability.Pebbling.Reversible
import CslibFrontier.Computability.Circuit.SpanProgram.RankLowerBound
import CslibFrontier.Computability.Circuit.SpanProgram.Restriction
import CslibFrontier.Computability.Communication.Lifting.ProtocolRank
import CslibFrontier.Computability.Pebbling.LiftedRank

/-!
# Monotone span programs and formulas for generation

Here the rank witness for lifted pebbling yields an exponential lower bound over every field.
The generation reduction turns each row and column of the witness into a positive and a
negative input, respectively. A span program gives a matrix for each input wire, supported
where that wire separates the two inputs. Its wire label identifies a pebbling clause.
Thus the local low-rank witnesses apply directly, even if several wires give the same clause.

## Main results

* `two_pow_le_six_mul_spanProgramSize_generationFn_of_card_le` bounds the row count below.
* `two_pow_le_six_mul_leafSize_generationFn` gives the same bound for monotone formula input
  leaves, by compiling the formula into a span program over the rationals.
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.Communication Cslib.Pebbling Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} {t : V} {d : ℕ}

/-- If visiting `t` requires at least `d` reversible pebbles, every monotone span program
for generation on at least sixteen copies per vertex has at least `2 ^ (d / 4) / 6` rows. -/
theorem two_pow_le_six_mul_spanProgramSize_generationFn_of_card_le {F : Type*} [Field F]
    {A : Type} [Fintype A] (ha : 16 ≤ Fintype.card A)
    (hwf : WellFounded G.Adj) (hne : ¬ ReversiblePebblable G (d - 1) t)
    (P : MonotoneSpanProgram F (Fin (generationInputSize G A)))
    (hP : ∀ x : BitString (generationInputSize G A),
      P.Accepts (univ.filter fun i => x i = true) ↔ generationFn G t A x = true) :
    2 ^ (d / 4) ≤ 6 * P.size := by
  obtain ⟨B, hB, x', y, M, N, r, hMN, hN, gap⟩ := exists_pebbling_rank_gap F hne
  obtain ⟨f⟩ : Nonempty (Fin 16 ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let x (a : B) := f ∘ x' a
  obtain ⟨left, right, label, hl, hr, decode⟩ := exists_generation_reduction (t := t) hwf
    (fun (a : A) (b : Fin 16 → Bool) => b (Function.invFun f a))
  let X (a : B) := univ.filter fun i => left (x a) i = true
  let Y (b : B) := univ.filter fun i => right (y b) i = true
  have hx (a : B) : P.Accepts (X a) := (hP _).mpr (hl (x a))
  have hy (b : B) : ¬ P.Accepts (Y b) := by
    unfold Y
    rw [hP, hr]
    exact Bool.false_ne_true
  obtain ⟨T, hT, hrank, hsum⟩ := P.exists_gal_partition X Y hx hy
  apply gap
  refine (rank_le_sum_rank_mul_of_tiling M (fun i => N (label i)) T ?_ hsum
    (fun i => hN (label i))).trans (Nat.mul_le_mul_right _ (sum_le_sum fun i _ => hrank i))
  intro i a b hi
  obtain ⟨hiX, hiY⟩ := hT i a b hi
  apply hMN a b (label i)
  have h := decode (x a) (y b) i (mem_filter.mp hiX).2
    (Bool.eq_false_iff.mpr fun he => hiY (mem_filter.mpr ⟨mem_univ _, he⟩))
  simpa only [x, Function.comp_apply, Function.leftInverse_invFun f.injective _] using h

/-- The same lower bound holds for input leaves of fan-in-two monotone Boolean formulas. -/
theorem two_pow_le_six_mul_leafSize_generationFn (hwf : WellFounded G.Adj)
    (hne : ¬ ReversiblePebblable G (d - 1) t)
    (φ : Formula signature (generationInputSize G (Fin 16)))
    (hφ : φ.Computes interpretation (generationFn G t (Fin 16))) :
    2 ^ (d / 4) ≤ 6 * φ.leafSize := by
  have h0 : φ.eval interpretation (fun _ => false) = false := by
    rw [hφ]
    simp [generationFn]
  obtain ⟨P, hsize, hP⟩ := MonotoneSpanProgram.exists_monotoneSpanProgram_of_formula ℚ φ h0
  refine (two_pow_le_six_mul_spanProgramSize_generationFn_of_card_le
    (A := Fin 16) (by simp) hwf hne P ?_).trans
    (Nat.mul_le_mul_left _ hsize)
  intro x
  rw [hP, hφ]

/-- Any span program for a Boolean function with extra unused input wires restricts to a
span program for the original function with no increase in row count. -/
theorem exists_spanProgram_of_wiring {F : Type*} [Field F] {m n : ℕ} (e : Fin m ↪ Fin n)
    (f : BooleanFunction m) (P : MonotoneSpanProgram F (Fin n))
    (hP : ∀ x : BitString n,
      P.Accepts (univ.filter fun i => x i = true) ↔ f (x ∘ e) = true) :
    ∃ Q : MonotoneSpanProgram F (Fin m), Q.size ≤ P.size ∧ ∀ x : BitString m,
      Q.Accepts (univ.filter fun i => x i = true) ↔ f x = true := by
  refine ⟨P.restrict e, P.size_restrict_le e, fun x => ?_⟩
  let s := univ.filter fun i => x i = true
  let y : BitString n := fun j => decide (j ∈ s.map e)
  have hy : y ∘ e = x := funext fun i => by simp [y, s]
  have hsy : univ.filter (fun i => y i = true) = s.map e := by
    ext
    simp [y]
  have hp := hP y
  rw [hsy, hy] at hp
  exact (P.accepts_restrict e s).trans hp

end Cslib.Circuits.Monotone
