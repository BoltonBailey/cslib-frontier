/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.KitaevOrderFinding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Foundations.Algebra.Order.Round
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Rat.Floor

/-!
# The phase decoder on bit strings

`Cslib.Quantum.phaseDecode` turns the outcomes of Kitaev's tests into a real phase estimate. On the
outcomes laid out by `Cslib.Quantum.kitaevLayout` it is the cast of a rational,
`Cslib.Quantum.phaseDecodeBits`, computed from the measured bit string by rational arithmetic
(`Cslib.Quantum.phaseDecode_kitaevLayout_eq`): counting the `false` outcomes in each block of the
bit string (`Cslib.BitString.listBlock`), the octant tournament of `Cslib.Quantum.octantIndex` on
rationals, and Kitaev's refinement with the distance `Cslib.distMul q 1` to the nearest integer in
place of the norm on the circle. That rational is computable in polynomial time from `m` and `K` in
unary and the bit string (`Cslib.Quantum.phaseDecodeBits_polyTime`): after `j` refinement steps
the estimate is a multiple of `2^-(3 + j)` in `[0, 1)`, so its encoding stays linear in `m`.

**Scope.** This is the first part of step 5c of the Shor plan (issue 20506): the classical
post-processing of the measured control qubits. Recovering the order from the phase estimate is a
separate step.

## Main definitions

* `Cslib.Quantum.phaseDecodeBits`: the phase decoder on bit strings.

## Main results

* `Cslib.Quantum.phaseDecode_kitaevLayout_eq`: the phase decoder is the cast of
  `phaseDecodeBits`.
* `Cslib.Quantum.phaseDecodeBits_polyTime`: `phaseDecodeBits` is computable in polynomial time.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Real Cslib.Probability.PMF Turing.MultiTapeTM

/-- `Cslib.Quantum.halveToward` on rationals, with the distance `distMul · 1` to the nearest
integer in place of the norm on the circle. -/
private def halveTowardRat (y a : ℚ) : ℚ :=
  if distMul (y / 2 - a) 1 ≤ distMul (y / 2 + 1 / 2 - a) 1 then y / 2 else y / 2 + 1 / 2

/-- `Cslib.Quantum.refinePhase` on rationals. -/
private def refinePhaseRat : List ℚ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: rest => halveTowardRat (refinePhaseRat (b :: rest)) a

/-- The angle estimate at one level from the numbers `c₀` and `c₁` of `false` outcomes among
`K` cosine and `K` sine tests. -/
private def levelEstimateRat (K c₀ c₁ : ℕ) : ℚ :=
  ((octantIndex (2 * (c₀ / K : ℚ) - 1) (1 - 2 * (c₁ / K : ℚ)) : ℕ) : ℚ) / 8

/-- **The phase decoder on bit strings.** Bit `K (2ℓ + b) + k` is the `k`-th outcome of the
cosine (`b = 0`) or sine (`b = 1`) test at level `ℓ < m`; the number of `false` outcomes of each
test is counted in its block (`Cslib.BitString.listBlock`). Bits from position `2 m K` on are
ignored, and missing bits of a shorter list are not counted. For `m = 0` the estimate is `0`, and
for `K = 0` both frequencies are taken as `0`, as in `Cslib.Quantum.phaseDecode`. -/
def phaseDecodeBits (m K : ℕ) (bits : List Bool) : ℚ :=
  refinePhaseRat ((List.range m).map fun ℓ =>
    levelEstimateRat K ((BitString.listBlock K bits (2 * ℓ)).count false)
      ((BitString.listBlock K bits (2 * ℓ + 1)).count false))

private theorem octantIndex_ratCast (c s : ℚ) :
    octantIndex (c : ℝ) (s : ℝ) = octantIndex c s := by
  have hb (i j : Fin 8) : octantBetter (c : ℝ) (s : ℝ) i j = octantBetter c s i j := by
    simp only [octantBetter, octantScore]
    congr 1
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    rfl
  simp only [octantIndex, hb]

private theorem norm_ratCast (q : ℚ) :
    ‖(((q : ℝ)) : UnitAddCircle)‖ = ((distMul q 1 : ℚ) : ℝ) := by
  rw [UnitAddCircle.norm_eq, distMul, div_one, one_mul, Rat.round_cast]
  push_cast
  rfl

private theorem halveToward_ratCast (y a : ℚ) :
    halveToward (y : ℝ) (a : ℝ) = (halveTowardRat y a : ℝ) := by
  have h1 : ‖(((y : ℝ) / 2 - a : ℝ) : UnitAddCircle)‖ =
      ((distMul (y / 2 - a) 1 : ℚ) : ℝ) := by
    rw [← norm_ratCast]
    push_cast
    rfl
  have h2 : ‖(((y : ℝ) / 2 + 1 / 2 - a : ℝ) : UnitAddCircle)‖ =
      ((distMul (y / 2 + 1 / 2 - a) 1 : ℚ) : ℝ) := by
    rw [← norm_ratCast]
    push_cast
    rfl
  rw [halveToward, halveTowardRat, h1, h2]
  simp only [Rat.cast_le]
  split_ifs <;> push_cast <;> rfl

private theorem refinePhase_ratCast (as : List ℚ) :
    refinePhase (as.map ((↑) : ℚ → ℝ)) = (refinePhaseRat as : ℝ) := by
  match as with
  | [] => simp [refinePhase, refinePhaseRat]
  | [a] => simp [refinePhase, refinePhaseRat]
  | a :: b :: rest =>
    rw [List.map_cons, List.map_cons, refinePhase, ← List.map_cons,
      refinePhase_ratCast (b :: rest), refinePhaseRat, halveToward_ratCast]

private theorem card_kitaevLayout {m K : ℕ} (c : Fin (m * 2 * K) → Bool) (ℓ : Fin m)
    (b : Bool) : (Finset.univ.filter fun k : Fin K =>
      c (kitaevLayout m K ((ℓ, b), k)) ∈ ({false} : Set Bool)).card =
      (BitString.listBlock K (List.ofFn c) (2 * ℓ + b.toNat)).count false := by
  set i : Fin (m * 2) := finProdFinEquiv (ℓ, finTwoEquiv.symm b)
  have hi : (i : ℕ) = 2 * ℓ + b.toNat := by
    have h0 : ((finTwoEquiv.symm false : Fin 2) : ℕ) = 0 := rfl
    have h1 : ((finTwoEquiv.symm true : Fin 2) : ℕ) = 1 := rfl
    cases b
    · simp [i, finProdFinEquiv, h0]
    · simp [i, finProdFinEquiv, h1]
      ring
  rw [← hi, BitString.listBlock_ofFn c i, List.count_ofFn]
  rfl

/-- **The decoder is computed from the bit string.** On the outcomes of Kitaev's tests laid out by
`Cslib.Quantum.kitaevLayout`, the phase decoder is the cast of `phaseDecodeBits`. -/
theorem phaseDecode_kitaevLayout_eq {m K : ℕ} (c : Fin (m * 2 * K) → Bool) :
    phaseDecode (fun i k => c (kitaevLayout m K (i, k))) =
      (phaseDecodeBits m K (List.ofFn c) : ℝ) := by
  rw [phaseDecodeBits, ← refinePhase_ratCast, phaseDecode]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [empiricalFrequency_eq, empiricalFrequency_eq, Finset.sum_boole, Finset.sum_boole,
    card_kitaevLayout, card_kitaevLayout, levelEstimateRat, angleEstimate, ← octantIndex_ratCast]
  push_cast
  rfl

/-! ### Polynomial time -/

/-- Of two directions with their scores, the one of higher score, the first one on ties. -/
private def scoredBetter (p q : ℚ × ℚ) : ℚ × ℚ := if p.2 < q.2 then q else p

/-- The direction `k` with its score. -/
private def scoredLeaf (c s : ℚ) (k : Fin 8) : ℚ × ℚ := (((k : ℕ) : ℚ), octantScore c s k)

private theorem scoredBetter_leaf (c s : ℚ) (i j : Fin 8) :
    scoredBetter (scoredLeaf c s i) (scoredLeaf c s j) =
      scoredLeaf c s (octantBetter c s i j) := by
  unfold scoredBetter scoredLeaf octantBetter
  split_ifs <;> rfl

private theorem octantIndex_eq (c s : ℚ) : (((octantIndex c s : ℕ) : ℚ)) =
    (scoredBetter (scoredBetter (scoredBetter (scoredLeaf c s 0) (scoredLeaf c s 1))
      (scoredBetter (scoredLeaf c s 2) (scoredLeaf c s 3)))
      (scoredBetter (scoredBetter (scoredLeaf c s 4) (scoredLeaf c s 5))
      (scoredBetter (scoredLeaf c s 6) (scoredLeaf c s 7)))).1 := by
  simp only [scoredBetter_leaf, octantIndex]
  rfl

private theorem refinePhaseRat_eq_foldl (l : List ℚ) :
    refinePhaseRat l = (l.reverse.drop 1).foldl halveTowardRat (l.reverse.headD 0) := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    obtain ⟨c, R, hR⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr
      (List.cons_ne_nil b rest))
    rw [refinePhaseRat, refinePhaseRat_eq_foldl (b :: rest), List.reverse_cons (a := a), hR]
    simp

private theorem octantIndex_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ => (((octantIndex p.1 p.2 : ℕ) : ℚ)))
      (encProd encRat encRat) encRat := by
  have hb : ComputableInPolyTime (fun p : (ℚ × ℚ) × (ℚ × ℚ) => scoredBetter p.1 p.2)
      (encProd (encProd encRat encRat) (encProd encRat encRat)) (encProd encRat encRat) := by
    unfold scoredBetter
    polytime
  have hB {f g : ℚ × ℚ → ℚ × ℚ}
      (hf : ComputableInPolyTime f (encProd encRat encRat) (encProd encRat encRat))
      (hg : ComputableInPolyTime g (encProd encRat encRat) (encProd encRat encRat)) :
      ComputableInPolyTime (fun p => scoredBetter (f p) (g p)) (encProd encRat encRat)
        (encProd encRat encRat) :=
    hb.comp (hf.prod hg)
  have hl (k : Fin 8) : ComputableInPolyTime (fun p : ℚ × ℚ => scoredLeaf p.1 p.2 k)
      (encProd encRat encRat) (encProd encRat encRat) := by
    simp only [scoredLeaf, octantScore, Rat.cast_id]
    polytime
  simp only [octantIndex_eq]
  exact (ComputableInPolyTime.fst _ _).comp
    (hB (hB (hB (hl 0) (hl 1)) (hB (hl 2) (hl 3))) (hB (hB (hl 4) (hl 5)) (hB (hl 6) (hl 7))))

/-- The refinement accumulator after `j` steps is a multiple of `2^-(3 + j)` in `[0, 1)`. -/
private def DyadicAt (j : ℕ) (y : ℚ) : Prop := ∃ Z : ℕ, Z < 2 ^ (3 + j) ∧ y = Z / 2 ^ (3 + j)

private theorem dyadicAt_halveTowardRat {j : ℕ} {y a : ℚ} (hy : DyadicAt j y) :
    DyadicAt (j + 1) (halveTowardRat y a) := by
  obtain ⟨Z, hZ, rfl⟩ := hy
  have h2' : 2 ^ (3 + (j + 1)) = 2 ^ (3 + j) * 2 := by
    rw [← pow_succ, Nat.add_assoc]
  have h2 : (2 : ℚ) ^ (3 + (j + 1)) = 2 ^ (3 + j) * 2 := by
    exact_mod_cast h2'
  unfold halveTowardRat
  split_ifs
  · refine ⟨Z, by omega, ?_⟩
    rw [h2, div_div]
  · refine ⟨Z + 2 ^ (3 + j), by omega, ?_⟩
    rw [h2]
    push_cast
    field_simp

private theorem levelEstimateRat_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => levelEstimateRat p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encRat := by
  have hd : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2)
      (encProd encUnary encUnary) encRat := by
    polytime
  have harg : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => ((p.2.1 : ℚ) / p.1, (p.2.2 : ℚ) / p.1))
      (encProd encUnary (encProd encUnary encUnary)) (encProd encRat encRat) :=
    (hd.comp ((ComputableInPolyTime.snd _ _).fst'.prod (ComputableInPolyTime.fst _ _))).prod
      (hd.comp ((ComputableInPolyTime.snd _ _).snd'.prod (ComputableInPolyTime.fst _ _)))
  have h := (by polytime : ComputableInPolyTime (fun q : ℚ => q / 8) encRat encRat).comp
    (octantIndex_polyTime.comp ((by polytime : ComputableInPolyTime
      (fun p : ℚ × ℚ => (2 * p.1 - 1, 1 - 2 * p.2)) (encProd encRat encRat)
        (encProd encRat encRat)).comp harg))
  refine h.of_enc_eq fun p => congrArg encRat ?_
  simp only [levelEstimateRat, Function.comp_apply]

private theorem blockCount_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (BitString.listBlock p.1.1 p.2 p.1.2).count false)
      (encProd (encProd encUnary encUnary) encBits) encUnary := by
  unfold BitString.listBlock
  polytime

/-- The input of the decoder: `m` and `K` in unary and the bit string. -/
private abbrev encDecodeInput := encProd (encProd encUnary encUnary) encBits

/-- The angle estimates of the levels `ℓ < m`. -/
private def levels (p : (ℕ × ℕ) × List Bool) : List ℚ :=
  (List.range p.1.1).map fun ℓ =>
    levelEstimateRat p.1.2 ((BitString.listBlock p.1.2 p.2 (2 * ℓ)).count false)
      ((BitString.listBlock p.1.2 p.2 (2 * ℓ + 1)).count false)

private theorem levels_polyTime : ComputableInPolyTime levels encDecodeInput (encList encRat) := by
  have hb := blockCount_polyTime
  have hl := levelEstimateRat_polyTime
  unfold levels
  polytime

private theorem halveTowardRat_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ => halveTowardRat p.1 p.2)
      (encProd encRat encRat) encRat := by
  unfold halveTowardRat distMul
  simp only [div_one, one_mul, abs_eq_max_neg]
  polytime

private theorem mem_levels {x : (ℕ × ℕ) × List Bool} {a : ℚ} (ha : a ∈ levels x) :
    ∃ k : ℕ, k < 8 ∧ a = (k : ℚ) / 8 := by
  simp only [levels, List.mem_map] at ha
  obtain ⟨ℓ, -, rfl⟩ := ha
  exact ⟨_, (octantIndex _ _).isLt, rfl⟩

private theorem le_length_encDecodeInput (x : (ℕ × ℕ) × List Bool) :
    x.1.1 ≤ (encDecodeInput x).length := by
  exact (length_le_encProd_left encUnary encUnary _).trans
    (length_le_encProd_left (encProd encUnary encUnary) encBits _) |>.trans' (by simp)

/-- **The phase decoder is polynomial-time**, from `m` and `K` in unary and the bit string to
the binary rational encoding `encRat`. -/
@[fun_prop]
theorem phaseDecodeBits_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => phaseDecodeBits p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encRat := by
  have hrev := (ComputableInPolyTime.listReverse encRat).comp levels_polyTime
  have h := (ComputableInPolyTime.foldl_spec (encIn := encDecodeInput) (encA := encRat)
    (encB := encRat) (encL := encList encRat) (step := halveTowardRat)
    (list := fun x => (levels x).reverse.drop 1) (init := fun x => (levels x).reverse.headD 0)
    (ComputableInPolyTime.listDropWithInput hrev (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.listHeadDWithInput hrev (ComputableInPolyTime.const 0))
    halveTowardRat_polyTime
    (fun _ consumed y => DyadicAt consumed.length y) ?_ ?_
    (size := fun x => 3 * (encDecodeInput x).length + 15) (by growth_poly) ?_).1
  · refine h.of_enc_eq fun x => congrArg encRat ?_
    rw [phaseDecodeBits, refinePhaseRat_eq_foldl]
    rfl
  · intro x
    rcases hr : (levels x).reverse with _ | ⟨a, rest⟩
    · exact ⟨0, by norm_num, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := mem_levels (List.mem_reverse.mp (hr ▸ List.mem_cons_self))
      exact ⟨k, by simpa using hk, by norm_num⟩
  · intro x consumed state value _ hinv
    simpa using dyadicAt_halveTowardRat (a := value) hinv
  · rintro x consumed _ hpre ⟨Z, hZ, rfl⟩
    have hnum : ((Z : ℚ) / 2 ^ (3 + consumed.length)).num.natAbs ≤ 2 ^ (3 + consumed.length) := by
      simpa using (Rat.natAbs_num_intCast_div_le Z (2 ^ (3 + consumed.length))).trans hZ.le
    have hden : ((Z : ℚ) / 2 ^ (3 + consumed.length)).den ≤ 2 ^ (3 + consumed.length) := by
      simpa using Rat.den_intCast_div_le Z (n := 2 ^ (3 + consumed.length)) (by positivity)
    have hlen := hpre.length_le
    simp only [List.length_drop, List.length_reverse, levels, List.length_map,
      List.length_range] at hlen
    have hm := le_length_encDecodeInput x
    refine (length_encRat_le _ hnum hden).trans ?_
    rw [Nat.size_pow]
    omega

end Cslib.Quantum

end
