/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Recursive presentations and finite-variation closure of standard complexity classes

Schöning observed that the standard classes between `P` and `EXP` are recursively presentable and
closed under finite variations, so uniform diagonalization applies directly between any two of them
whenever they differ [Schöning][Schoening1982].

This module establishes both hypotheses for `NP`, `coNP`, each level `SigmaP k` and `PiP k` of the
polynomial hierarchy, `PH`, `PSPACE`, and `EXP`:

* **Closure under finite variations** holds on any encoded domain `enc : α ↪ List Bool`: for
  `SigmaP k`, `PiP k`, `NP`, `coNP`, `PH`, and `PSPACE` via Boolean closure with `P`
  (`Cslib.Complexity.ClosedUnderFiniteVariation.of_inter_union_mem_P`), and for `EXP` via its
  `≤ₘᵖ`-complete problem `Cslib.Complexity.BoundedHalting`.
* **Recursive presentability** holds on bit words (`encBits`): for `PSPACE` and `EXP` via their
  decidable `≤ₘᵖ`-complete problems (`encQBF '' TQBF` and `BoundedHalting`) using
  `Cslib.Complexity.PolyTimeComplete.recursivelyPresentable`; for `SigmaP k` and `PH` via a single
  computable alternating-block evaluator over clocked polynomial-time verifiers; and for `PiP k`,
  `NP`, and `coNP` by complementation (`Πₖ = coΣₖ`) and specialization at level `1`.

## Source notes

The printed theorem and example numbers in [Schöning][Schoening1982] were not consulted directly;
these presentations are stated in the library's binary-alphabet (`encBits`) and total native machine
(`Turing.MultiTapeTM`) conventions without quotation.

## Main results

* `Cslib.Complexity.closedUnderFiniteVariation_SigmaP`,
  `Cslib.Complexity.closedUnderFiniteVariation_PiP`,
  `Cslib.Complexity.closedUnderFiniteVariation_NP`,
  `Cslib.Complexity.closedUnderFiniteVariation_coNP`,
  `Cslib.Complexity.closedUnderFiniteVariation_PH`,
  `Cslib.Complexity.closedUnderFiniteVariation_PSPACE`,
  `Cslib.Complexity.closedUnderFiniteVariation_EXP`: closure under finite variations.
* `Cslib.Complexity.recursivelyPresentable_PSPACE`,
  `Cslib.Complexity.recursivelyPresentable_EXP`: presentations of `PSPACE` and `EXP` from their
  complete problems.
* `Cslib.Complexity.recursivelyPresentable_SigmaP`,
  `Cslib.Complexity.recursivelyPresentable_PiP`,
  `Cslib.Complexity.recursivelyPresentable_NP`,
  `Cslib.Complexity.recursivelyPresentable_coNP`,
  `Cslib.Complexity.recursivelyPresentable_PH`: presentations of the polynomial hierarchy and its
  levels.

## References

* [U. Schöning, *A uniform approach to obtain diagonal sets in complexity
  classes*][Schoening1982]
* [L. J. Stockmeyer, *The polynomial-time hierarchy*][Stockmeyer1976]
-/

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

public section

namespace Cslib.Complexity

/-! ### Closure under finite variations -/

/-- **Each level `Σₖᵖ` is closed under finite variations.** -/
theorem closedUnderFiniteVariation_SigmaP {α : Type} (k : ℕ) (enc : α ↪ List Bool) :
    ClosedUnderFiniteVariation (SigmaP k enc) :=
  ClosedUnderFiniteVariation.of_inter_union_mem_P (enc := enc)
    (fun _ _ hL hM => inter_mem_SigmaP hL (SigmaP_mono (Nat.zero_le k) (P_subset_SigmaP_zero hM)))
    (fun _ _ hL hM => union_mem_SigmaP hL (SigmaP_mono (Nat.zero_le k) (P_subset_SigmaP_zero hM)))

/-- **Each level `Πₖᵖ` is closed under finite variations.** -/
theorem closedUnderFiniteVariation_PiP {α : Type} (k : ℕ) (enc : α ↪ List Bool) :
    ClosedUnderFiniteVariation (PiP k enc) :=
  PiP_eq_preimage_compl_SigmaP (k := k) (enc := enc) ▸
    (closedUnderFiniteVariation_SigmaP k enc).compl

/-- **`NP` is closed under finite variations.** -/
theorem closedUnderFiniteVariation_NP {α : Type} (enc : α ↪ List Bool) :
    ClosedUnderFiniteVariation (NP enc) :=
  SigmaP_one (enc := enc) ▸ closedUnderFiniteVariation_SigmaP 1 enc

/-- **`coNP` is closed under finite variations.** -/
theorem closedUnderFiniteVariation_coNP {α : Type} (enc : α ↪ List Bool) :
    ClosedUnderFiniteVariation (coNP enc) :=
  PiP_one_eq_coNP (enc := enc) ▸ closedUnderFiniteVariation_PiP 1 enc

/-- **`PH` is closed under finite variations.** -/
theorem closedUnderFiniteVariation_PH {α : Type} (enc : α ↪ List Bool) :
    ClosedUnderFiniteVariation (PH enc) :=
  ClosedUnderFiniteVariation.of_inter_union_mem_P (enc := enc)
    (fun _ _ hL hM => inter_mem_PH hL (P_subset_PH hM))
    (fun _ _ hL hM => union_mem_PH hL (P_subset_PH hM))

/-- **`PSPACE` is closed under finite variations.** -/
theorem closedUnderFiniteVariation_PSPACE {α : Type} (enc : α ↪ List Bool) :
    ClosedUnderFiniteVariation (PSPACE enc) :=
  ClosedUnderFiniteVariation.of_inter_union_mem_P (enc := enc)
    (fun _ _ hL hM => inter_mem_PSPACE hL (P_subset_PSPACE hM))
    (fun _ _ hL hM => union_mem_PSPACE hL (P_subset_PSPACE hM))

/-- **`EXP` is closed under finite variations.** -/
theorem closedUnderFiniteVariation_EXP {α : Type} (enc : α ↪ List Bool) :
    ClosedUnderFiniteVariation (EXP enc) := by
  obtain ⟨⟨b₀, hb₀⟩, ⟨b₁, hb₁⟩⟩ := exists_notMem_and_mem_of_notMem_P BoundedHalting.notMem_P
  have heq : EXP enc = {A | PolyTimeReducible enc encBits A BoundedHalting} :=
    Set.ext fun A => ⟨fun hA => BoundedHalting.polyTimeHard_EXP enc A hA,
      fun hAB => hAB.mem_EXP BoundedHalting.mem_EXP⟩
  exact heq ▸ closedUnderFiniteVariation_polyTimeReducible_le hb₀ hb₁

/-! ### `PSPACE` and `EXP` via their `≤ₘᵖ`-complete languages -/

/-- **`PSPACE` on bit words is recursively presentable**, as the lower `≤ₘᵖ`-cone of
`encQBF '' TQBF`. -/
theorem recursivelyPresentable_PSPACE : RecursivelyPresentable encBits (PSPACE encBits) :=
  PolyTimeComplete.recursivelyPresentable image_TQBF_pspaceComplete
    (isDecidable_of_mem_EXP (PSPACE_subset_EXP image_TQBF_mem_PSPACE))
    fun _ h => h.mem_PSPACE image_TQBF_mem_PSPACE

/-- **`EXP` on bit words is recursively presentable**, as the lower `≤ₘᵖ`-cone of
`BoundedHalting`. -/
theorem recursivelyPresentable_EXP : RecursivelyPresentable encBits (EXP encBits) :=
  BoundedHalting.polyTimeComplete_EXP.recursivelyPresentable BoundedHalting.isDecidable
    fun _ h => h.mem_EXP BoundedHalting.mem_EXP

/-! ### Uniform presentation of `Σₖᵖ`, `Πₖᵖ`, `NP`, `coNP`, and `PH` -/

namespace RecursivelyPresentablePH

private noncomputable def clockPoly (d : ℕ) : Polynomial ℕ := (2 * Polynomial.X + 2) ^ d

private theorem eval_clockPoly (d n : ℕ) : (clockPoly d).eval n = Ladner.clock d n := by
  simp only [clockPoly, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Ladner.clock]

private theorem exists_clock_ge (ps : List (Polynomial ℕ)) :
    ∃ d : ℕ, ∀ p ∈ ps, ∀ n : ℕ, p.eval n ≤ Ladner.clock d n := by
  have hpoly : PolyBounded (fun n : ℕ => (encUnary n).length)
      (fun n : ℕ => (encUnary (ps.sum.eval n)).length) :=
    (ComputableInPolyTime.unary_eval ps.sum).polyBounded_length
  obtain ⟨c, e, hle⟩ := hpoly.exists_le
  refine ⟨c + e, fun p hp n => ?_⟩
  have hsum : ps.sum.eval n ≤ c * (n + 1) ^ e := by
    simpa only [encUnary_apply, List.length_replicate] using hle n
  have hp' : p.eval n ≤ ps.sum.eval n := by
    rw [Polynomial.eval_listSum]; exact List.le_sum_of_mem (List.mem_map_of_mem hp)
  exact hp'.trans (hsum.trans (Ladner.le_clock le_rfl n))

private theorem mem_SigmaP_encBits_iff {k : ℕ} {A : Set (List Bool)} :
    A ∈ SigmaP k encBits ↔
      ∃ d i : ℕ, ∀ a : List Bool, a ∈ A ↔
        Alternation true (List.replicate k (Ladner.clock d a.length))
          fun w => UniformDiagonalization.pIndexed (i, delimit a ++ w) = true := by
  constructor
  · rintro ⟨ps, V, hk, hV, hA⟩
    obtain ⟨d, hd⟩ := exists_clock_ge ps
    let V' : List Bool × List Bool → Bool := fun x =>
      V (x.1, trimUniformBlocks ps x.1.length (Ladner.clock d x.1.length) x.2)
    have hV' : ComputableInPolyTime V' (encProd encBits encBits) encBool :=
      hV.comp (.prod (by polytime) (computableInPolyTime_trimUniformBlocks ps
        (by polytime) (by polytime [Ladner.clock]) (by polytime)))
    have hW : {u : List Bool | V' (undelimit u, dropDelimited u) = true} ∈ P encBits :=
      ⟨fun u => V' (undelimit u, dropDelimited u), by polytime, fun _ => Iff.rfl⟩
    obtain ⟨i, -, hi⟩ := UniformDiagonalization.exists_setOf_pIndexed_eq hW 0
    refine ⟨d, i, fun a => ?_⟩
    rw [hA a, encBits_apply, ← alternation_trimUniformBlocks (fun p hp => hd p hp a.length), hk]
    refine alternation_congr fun w => ?_
    have hu := Set.ext_iff.mp hi (delimit a ++ w)
    simpa only [Set.mem_ofPred_eq, undelimit_delimit_append, dropDelimited_delimit_append] using
      hu.symm
  · rintro ⟨d, i, h⟩
    obtain ⟨f, hf, hfi⟩ := UniformDiagonalization.setOf_pIndexed_mem_P i
    have hfeq : f = fun u => UniformDiagonalization.pIndexed (i, u) :=
      funext fun u => Bool.eq_iff_iff.mpr (hfi u).symm
    have hpair : ComputableInPolyTime (fun x : List Bool × List Bool => delimit x.1 ++ x.2)
        (encProd encBits encBits) encBits := .of_eq fun _ => rfl
    refine ⟨List.replicate k (clockPoly d),
      fun x => UniformDiagonalization.pIndexed (i, delimit x.1 ++ x.2),
      List.length_replicate, (hfeq ▸ hf).comp hpair, fun a => ?_⟩
    simpa only [List.map_replicate, eval_clockPoly, encBits_apply] using h a

/-! #### Truth-table folding of alternating bit blocks -/

/-- Combine consecutive bit pairs by `||` (`pol = true`) or `&&` (`pol = false`). -/
private def foldPair (pol : Bool) : List Bool → List Bool
  | b₀ :: b₁ :: rest => (if pol then b₀ || b₁ else b₀ && b₁) :: foldPair pol rest
  | _ => []

private theorem length_foldPair_le (pol : Bool) :
    ∀ l : List Bool, (foldPair pol l).length ≤ l.length
  | [] => le_rfl
  | [_] => Nat.zero_le _
  | _ :: _ :: rest => by
    simp only [foldPair, List.length_cons]
    have := length_foldPair_le pol rest
    omega

private theorem foldPair_flatMap_pair {α : Type} (pol : Bool) (xs : List α) (a b : α → Bool) :
    foldPair pol (xs.flatMap fun x => [a x, b x]) =
      xs.map fun x => if pol then a x || b x else a x && b x := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, foldPair, ih, List.map_cons]

private theorem iterate_foldPair_enumList_add (pol : Bool) (m : ℕ) :
    ∀ (n : ℕ) (g : List Bool → Bool),
      (foldPair pol)^[n] ((Cslib.BitString.enumList (m + n)).map g) =
        (Cslib.BitString.enumList m).map fun u =>
          if pol then (Cslib.BitString.enumList n).any fun v => g (v ++ u)
          else (Cslib.BitString.enumList n).all fun v => g (v ++ u)
  | 0, g => by
    simp only [Nat.add_zero, Function.iterate_zero, id_eq, Cslib.BitString.enumList_zero,
      List.any_cons, List.any_nil, Bool.or_false, List.all_cons, List.all_nil, Bool.and_true,
      List.nil_append, ite_self]
  | n + 1, g => by
    rw [show m + (n + 1) = (m + n) + 1 by omega, Function.iterate_succ_apply,
      Cslib.BitString.enumList_succ, List.map_flatMap]
    simp only [List.map_cons, List.map_nil]
    rw [foldPair_flatMap_pair, iterate_foldPair_enumList_add pol m n]
    refine List.map_congr_left fun u _ => ?_
    cases pol <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Cslib.BitString.enumList_succ, List.all_flatMap,
        List.all_cons, List.all_nil, Bool.and_true, List.any_flatMap, List.any_cons, List.any_nil,
        Bool.or_false, List.cons_append]

private def initPol (q : Bool) (k : ℕ) : Bool := (!·)^[k + 1] q

/-- State `(pol, bits)` of the alternating-block evaluator. -/
private structure BlockState where
  /-- Current quantifier polarity (`false` = universal, `true` = existential). -/
  pol : Bool
  /-- Remaining truth-table bits. -/
  bits : List Bool

/-- Encoding of `BlockState` matching `encProd encBool encBits`. -/
private enc_structure encBlockState : BlockState where
  pol : encBool, bits : encBits

private def stepBlock (M : ℕ) (s : BlockState) : BlockState :=
  ⟨!s.pol, (foldPair s.pol)^[M] s.bits⟩

open Classical in
private theorem iterate_stepBlock_enumList (M : ℕ) (f : List Bool → Bool) :
    ∀ (k : ℕ) (q : Bool) (p : ℕ),
      (stepBlock M)^[k] ⟨initPol q k, (Cslib.BitString.enumList (p + k * M)).map fun u =>
          f u.reverse⟩ =
        ⟨!q, (Cslib.BitString.enumList p).map fun u =>
          decide (Alternation q (List.replicate k M) fun w => f (u.reverse ++ w) = true)⟩
  | 0, q, p => by
    simp only [Nat.zero_mul, Nat.add_zero, Function.iterate_zero, id_eq, BlockState.mk.injEq]
    refine ⟨rfl, List.map_congr_left fun u _ => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [List.replicate_zero, alternation_nil, List.append_nil, decide_eq_true_eq]
  | k + 1, q, p => by
    have hinit : initPol q (k + 1) = initPol (!q) k := by
      unfold initPol
      rw [Function.iterate_succ_apply]
    have hlen : p + (k + 1) * M = (p + M) + k * M := by ring
    rw [Function.iterate_succ_apply', hinit, hlen, iterate_stepBlock_enumList M f k (!q) (p + M)]
    simp only [stepBlock, Bool.not_not, BlockState.mk.injEq, true_and]
    rw [iterate_foldPair_enumList_add q p M]
    refine List.map_congr_left fun u _ => ?_
    apply Bool.eq_iff_iff.mpr
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Cslib.BitString.mem_enumList,
        decide_eq_true_eq, Bool.not_false, List.replicate_succ, alternation_false_cons]
      constructor
      · intro h w hw
        simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc] using
          h w.reverse (by simp only [List.length_reverse, hw])
      · intro h v hv
        simpa only [List.reverse_append, List.append_assoc] using
          h v.reverse (by simp only [List.length_reverse, hv])
    · simp only [↓reduceIte, List.any_eq_true, Cslib.BitString.mem_enumList,
        decide_eq_true_eq, Bool.not_true, List.replicate_succ, alternation_true_cons]
      constructor
      · rintro ⟨v, hv, h⟩
        refine ⟨v.reverse, by simp only [List.length_reverse, hv], ?_⟩
        simpa only [List.reverse_append, List.append_assoc] using h
      · rintro ⟨w, hw, h⟩
        refine ⟨w.reverse, by simp only [List.length_reverse, hw], ?_⟩
        simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc] using h

open Classical in
private theorem eval_alternation_eq_true_iff (q : Bool) (k M : ℕ) (f : List Bool → Bool) :
    ((stepBlock M)^[k] ⟨initPol q k,
        (Cslib.BitString.enumList (k * M)).map fun u => f u.reverse⟩).bits.headD false = true ↔
      Alternation q (List.replicate k M) fun w => f w = true := by
  have h := congrArg (fun l => l.headD false = true)
    (congrArg BlockState.bits (iterate_stepBlock_enumList M f k q 0))
  rw [Nat.zero_add, Cslib.BitString.enumList_zero, List.map_cons, List.map_nil,
    List.headD_cons] at h
  rw [h, decide_eq_true_iff]
  exact alternation_congr fun w => by simp only [List.reverse_nil, List.nil_append]

/-! #### Polynomial-time certificate for capped evaluation -/

/-- Accumulator `(hasFirst, firstBit, out)` for `stepPair`. -/
private structure PairAcc where
  /-- Whether an unpaired first bit is waiting for its partner. -/
  hasFirst : Bool
  /-- Buffered first bit when `hasFirst = true`. -/
  firstBit : Bool
  /-- Folded output bits accumulated so far. -/
  out : List Bool

/-- Purely private right-nested `encProd` layout of `PairAcc`:
`(hasFirst, (firstBit, out))` encoded with `encBool`, `encBool`, `encBits`. -/
private enc_structure encPairAcc : PairAcc where
  hasFirst : encBool, firstBit : encBool, out : encBits

private def stepPair (pol : Bool) (acc : PairAcc) (b : Bool) : PairAcc :=
  if acc.hasFirst then
    ⟨false, false, acc.out ++ [if pol then acc.firstBit || b else acc.firstBit && b]⟩
  else
    ⟨true, b, acc.out⟩

private theorem foldl_stepPair (pol : Bool) :
    ∀ (l : List Bool) (ys : List Bool),
      ((l.foldl (stepPair pol) ⟨false, false, ys⟩).out = ys ++ foldPair pol l) ∧
      (∀ x, (l.foldl (stepPair pol) ⟨true, x, ys⟩).out = ys ++ foldPair pol (x :: l))
  | [], ys => ⟨by simp only [List.foldl_nil, foldPair, List.append_nil],
      fun _ => by simp only [List.foldl_nil, foldPair, List.append_nil]⟩
  | b :: l, ys => by
    refine ⟨(foldl_stepPair pol l ys).2 b, fun x => ?_⟩
    simp only [List.foldl_cons, stepPair, ↓reduceIte, (foldl_stepPair pol l _).1,
      List.append_assoc, List.singleton_append, foldPair]

private theorem computableInPolyTime_foldPair :
    ComputableInPolyTime (fun p : Bool × List Bool => foldPair p.1 p.2)
      (encProd encBool encBits) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : (Bool × PairAcc) × Bool => stepPair q.1.1 q.1.2 q.2)
      (encProd (encProd encBool encPairAcc) encBool) encPairAcc := by
    unfold stepPair
    fun_prop
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encProd encBool encBits) (encP := encBool)
    (encB := encPairAcc) (encA := encBool) (encL := encBits)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ => (⟨false, false, []⟩ : PairAcc))
    (step := stepPair) (.fst encBool encBits) (.snd encBool encBits)
    (.const (⟨false, false, []⟩ : PairAcc))
    hstep (.const 1) fun _ state b _ => by
      by_cases h : state.hasFirst <;>
        enc_len [stepPair, encPairAcc_apply, h, Bool.false_eq_true, ↓reduceIte]
  have heq : (fun p : Bool × List Bool => foldPair p.1 p.2) =
      PairAcc.out ∘ fun p : Bool × List Bool =>
        p.2.foldl (stepPair p.1) ⟨false, false, []⟩ := by
    funext ⟨pol, l⟩
    simpa only [Function.comp_apply, List.nil_append] using (foldl_stepPair pol l []).1.symm
  exact heq ▸ encPairAcc_out_polyTime hfold

private theorem length_iterate_foldPair_le (pol : Bool) :
    ∀ (r : ℕ) (l : List Bool), ((foldPair pol)^[r] l).length ≤ l.length
  | 0, _ => le_rfl
  | r + 1, l => by
    rw [Function.iterate_succ_apply']
    exact (length_foldPair_le pol _).trans (length_iterate_foldPair_le pol r l)

private theorem computableInPolyTime_stepBlock :
    ComputableInPolyTime (fun p : ℕ × BlockState => stepBlock p.1 p.2)
      (encProd encUnary encBlockState) encBlockState := by
  have hiter := ComputableInPolyTime.iterateWith
    (encIn := encProd encUnary encBlockState)
    (encPar := encBool) (encState := encBits)
    (par := fun p => p.2.pol) (count := fun p => p.1) (init := fun p => p.2.bits) (step := foldPair)
    (by fun_prop) (by fun_prop) (by fun_prop) computableInPolyTime_foldPair
    (bound := fun p => (encProd encUnary encBlockState p).length) .self
    fun p r _ => by
      have := length_iterate_foldPair_le p.2.pol r p.2.bits
      enc_len [encBlockState_apply]
  have hnot : ComputableInPolyTime (fun p : ℕ × BlockState => !p.2.pol)
      (encProd encUnary encBlockState) encBool := by fun_prop
  exact encBlockState_mk_polyTime hnot hiter

private theorem length_iterate_stepBlock_le (M : ℕ) :
    ∀ (r : ℕ) (s : BlockState), ((stepBlock M)^[r] s).bits.length ≤ s.bits.length
  | 0, _ => le_rfl
  | r + 1, s => by
    rw [Function.iterate_succ_apply', stepBlock]
    exact (length_iterate_foldPair_le _ M _).trans (length_iterate_stepBlock_le M r s)

private theorem computableInPolyTime_initPol_true :
    ComputableInPolyTime (initPol true) encUnary encBool :=
  ComputableInPolyTime.iterate (encIn := encUnary) (encState := encBool)
    (count := fun k => k + 1) (init := fun _ => true) (step := Bool.not)
    (by fun_prop) (.const true) (by fun_prop) (.const 1)
    fun _ _ _ => by simp only [encBool_apply, List.length_singleton, le_rfl]

/-- Query `(level, code, word)` for `phPresent`. -/
private structure PhQuery where
  /-- Alternation level `k` (unary). -/
  level : ℕ
  /-- Paired degree/machine index `Nat.pair d i` (unary). -/
  code : ℕ
  /-- Input bitstring `a`. -/
  word : List Bool

/-- Purely private right-nested `encProd` layout of `PhQuery`:
`(level, (code, word))` encoded with `encUnary`, `encUnary`, `encBits`. -/
private enc_structure encPhQuery : PhQuery where
  level : encUnary, code : encUnary, word : encBits

/-- Clocked query `(level, code, word, clock)` before attaching the outer step cap. -/
private structure PhClocked where
  /-- Alternation level `k` (unary). -/
  level : ℕ
  /-- Paired degree/machine index `Nat.pair d i` (unary). -/
  code : ℕ
  /-- Input bitstring `a`. -/
  word : List Bool
  /-- Witness block width `M` (unary). -/
  clock : ℕ

/-- Purely private right-nested `encProd` layout of `PhClocked`:
`(level, (code, (word, clock)))` encoded with `encUnary`, `encUnary`, `encBits`, `encUnary`. -/
private enc_structure encPhClocked : PhClocked where
  level : encUnary, code : encUnary, word : encBits, clock : encUnary

/-- Capped evaluation input `(level, code, word, clock, cap)` for `phEvalCap`. -/
private structure CapInput where
  /-- Alternation level `k` (unary). -/
  level : ℕ
  /-- Paired degree/machine index `Nat.pair d i` (unary). -/
  code : ℕ
  /-- Input bitstring `a`. -/
  word : List Bool
  /-- Witness block width `M` (unary). -/
  clock : ℕ
  /-- Step cap `P₂` (unary). -/
  cap : ℕ

/-- Purely private right-nested `encProd` layout of `CapInput`:
`(level, (code, (word, (clock, cap))))` encoded with `encUnary`, `encUnary`, `encBits`,
`encUnary`, `encUnary`. -/
private enc_structure encCapInput : CapInput where
  level : encUnary, code : encUnary, word : encBits, clock : encUnary, cap : encUnary

private def capWidth (s : CapInput) : ℕ :=
  let km := s.level * s.clock
  km - (km - Nat.log 2 s.cap)

private theorem capWidth_le_log (s : CapInput) : capWidth s ≤ Nat.log 2 s.cap := by
  dsimp only [capWidth]
  omega

private theorem two_pow_capWidth_budget (s : CapInput) :
    2 ^ capWidth s * (2 * capWidth s + 1) ≤
      ((encCapInput s).length + 1) * (2 * (encCapInput s).length + 1) := by
  have hle : capWidth s ≤ Nat.log 2 s.cap := capWidth_le_log s
  have hN : s.cap ≤ (encCapInput s).length := by
    enc_len [encCapInput_apply]
  rcases Nat.eq_zero_or_pos s.cap with hs | hs
  · simp only [capWidth, hs, Nat.log_zero_right, Nat.sub_zero, Nat.sub_self, Nat.pow_zero,
      Nat.mul_zero, Nat.zero_add, one_mul]
    exact Nat.mul_pos (by omega) (by omega)
  · have hpow : 2 ^ capWidth s ≤ s.cap :=
      (Nat.pow_le_pow_right (by decide) hle).trans (Nat.pow_log_le_self 2 (by omega))
    have hlt : capWidth s < 2 ^ capWidth s := Nat.lt_two_pow_self
    have hcw_le : capWidth s ≤ s.cap := hlt.le.trans hpow
    exact Nat.mul_le_mul (by omega) (by omega)

private def phEvalCap (s : CapInput) : Bool :=
  let k := s.level
  let i := s.code.unpair.2
  let a := s.word
  let M := s.clock
  let P₂ := s.cap
  let table := (Cslib.BitString.enumList (capWidth s)).map fun u =>
    UniformDiagonalization.pIndexedCap ((i, delimit a ++ u.reverse), P₂)
  ((stepBlock M)^[k] ⟨initPol true k, table⟩).bits.headD false

private theorem computableInPolyTime_phEvalCap :
    ComputableInPolyTime phEvalCap encCapInput encBool := by
  have henum : ComputableInPolyTime (fun s : CapInput => Cslib.BitString.enumList (capWidth s))
      encCapInput (encList encBits) :=
    ComputableInPolyTime.bitsEnumList (by polytime [capWidth])
      (size := fun L => (L + 1) * (2 * L + 1)) (by fun_prop) two_pow_capWidth_budget
  have _ := UniformDiagonalization.computableInPolyTime_pIndexedCap
  have _ := computableInPolyTime_initPol_true
  have hiter := ComputableInPolyTime.iterateWith
    (encIn := encCapInput) (encPar := encUnary) (encState := encBlockState)
    (par := fun s => s.clock) (count := fun s => s.level)
    (init := fun s =>
      (⟨initPol true s.level,
        (Cslib.BitString.enumList (capWidth s)).map fun u =>
          UniformDiagonalization.pIndexedCap
            ((s.code.unpair.2, delimit s.word ++ u.reverse), s.cap)⟩ : BlockState))
    (step := stepBlock)
    (by polytime) (by polytime) (by polytime) computableInPolyTime_stepBlock
    (bound := fun s => 3 + ((encCapInput s).length + 1) * (2 * (encCapInput s).length + 1))
    (by growth_poly)
    fun s r _ => by
      have hlen := length_iterate_stepBlock_le s.clock r
        ⟨initPol true s.level,
          (Cslib.BitString.enumList (capWidth s)).map fun u =>
            UniformDiagonalization.pIndexedCap
              ((s.code.unpair.2, delimit s.word ++ u.reverse), s.cap)⟩
      simp only [List.length_map, Cslib.BitString.length_enumList] at hlen
      have hbud := two_pow_capWidth_budget s
      have hpow : 2 ^ capWidth s ≤
          ((encCapInput s).length + 1) * (2 * (encCapInput s).length + 1) := by
        calc 2 ^ capWidth s ≤ 2 ^ capWidth s * (2 * capWidth s + 1) :=
              Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ _ := hbud
      enc_len [encBlockState_apply] at hpow ⊢
  exact (by fun_prop : ComputableInPolyTime (fun q : BlockState => q.bits.headD false)
    encBlockState encBool).comp hiter

open Classical in
private noncomputable def phPresentStruct (p : PhQuery) : Bool :=
  let k := p.level
  let d := p.code.unpair.1
  let i := p.code.unpair.2
  let a := p.word
  let M := Ladner.clock d a.length
  decide (Alternation true (List.replicate k M)
    fun w => UniformDiagonalization.pIndexed (i, delimit a ++ w) = true)

open Classical in
private noncomputable def phPresent : (ℕ × ℕ) × List Bool → Bool
  | ((k, m), a) => phPresentStruct ⟨k, m, a⟩

private theorem isComputable_phPresent_struct :
    IsComputable phPresentStruct encPhQuery encBool := by
  have hclockArgs : ComputableInPolyTime
      (fun p : PhQuery => (p.code.unpair.1, p.word.length))
      encPhQuery (encProd encUnary encUnary) := by fun_prop
  have hstage₁ :=
    (by fun_prop : ComputableInPolyTime
      (fun (p, M) => (⟨p.level, p.code, p.word, M⟩ : PhClocked))
      (encProd encPhQuery encUnary) encPhClocked).isComputable.comp
      ((isComputable_id encPhQuery).prod (enc := encProd encPhQuery encUnary)
        (Ladner.isComputable_clock.comp hclockArgs.isComputable))
  let exp₂ : PhClocked → ℕ := fun r =>
    r.level * r.clock +
      (2 * r.word.length + 2 + r.level * r.clock) * r.code.unpair.2 + 1
  have hexp₂ : ComputableInPolyTime exp₂ encPhClocked encUnary := by
    unfold exp₂
    fun_prop
  obtain ⟨_, _, hpad₂, -⟩ := hexp₂.exists_computableInO_unary_two_pow
  have hstage₂ :=
    (by fun_prop : ComputableInPolyTime
      (fun (r, cap) => (⟨r.level, r.code, r.word, r.clock, cap⟩ : CapInput))
      (encProd encPhClocked encUnary) encCapInput).isComputable.comp
      ((isComputable_id encPhClocked).prod (enc := encProd encPhClocked encUnary)
        hpad₂.isComputable)
  have htot := computableInPolyTime_phEvalCap.isComputable.comp (hstage₂.comp hstage₁)
  convert htot using 1
  funext p
  let M := Ladner.clock p.code.unpair.1 p.word.length
  let E := exp₂ ⟨p.level, p.code, p.word, M⟩
  let s : CapInput := ⟨p.level, p.code, p.word, M, 2 ^ E⟩
  change phPresentStruct p = phEvalCap s
  have hlog : Nat.log 2 (2 ^ E) = E := Nat.log_pow (by decide) E
  have hcw : capWidth s = p.level * M := by
    simp only [capWidth, s, hlog, E, exp₂]
    omega
  have htable : ((Cslib.BitString.enumList (capWidth s)).map fun u =>
      UniformDiagonalization.pIndexedCap
        ((p.code.unpair.2, delimit p.word ++ u.reverse), 2 ^ E)) =
      (Cslib.BitString.enumList (p.level * M)).map fun u =>
        UniformDiagonalization.pIndexed (p.code.unpair.2, delimit p.word ++ u.reverse) := by
    rw [hcw]
    refine List.map_congr_left fun u hu => ?_
    have hulen : u.length = p.level * M := Cslib.BitString.mem_enumList.mp hu
    have hflen : (delimit p.word ++ u.reverse).length =
        2 * p.word.length + 1 + p.level * M := by
      rw [List.length_append, length_delimit, List.length_reverse, hulen]
    have hclk : Ladner.clock p.code.unpair.2 (delimit p.word ++ u.reverse).length ≤ 2 ^ E := by
      have hexp_le : ((delimit p.word ++ u.reverse).length + 1) * p.code.unpair.2 ≤ E :=
        (Nat.mul_le_mul_right _
          (show _ ≤ 2 * p.word.length + 2 + p.level * M by rw [hflen]; omega)).trans
          (by simp only [E, exp₂]; omega)
      exact (Ladner.clock_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) hexp_le)
    exact UniformDiagonalization.pIndexedCap_eq_pIndexed_of_le hclk
  simp only [phEvalCap, s, htable, phPresentStruct, M]
  classical
  exact Bool.eq_iff_iff.mpr
    (decide_eq_true_iff.trans (eval_alternation_eq_true_iff true p.level M
      (fun w => UniformDiagonalization.pIndexed (p.code.unpair.2, delimit p.word ++ w))).symm)

private theorem isComputable_phPresent :
    IsComputable phPresent (encProd (encProd encUnary encUnary) encBits) encBool :=
  isComputable_phPresent_struct.comp
    (by fun_prop : ComputableInPolyTime
      (fun ((k, m), a) => (⟨k, m, a⟩ : PhQuery))
      (encProd (encProd encUnary encUnary) encBits) encPhQuery).isComputable

private theorem sigmaP_eq_range_phPresent (k : ℕ) :
    SigmaP k encBits = Set.range fun m => {a | phPresent ((k, m), a) = true} := by
  ext A
  rw [mem_SigmaP_encBits_iff]
  simp only [Set.mem_range, phPresent, phPresentStruct, decide_eq_true_eq]
  constructor
  · rintro ⟨d, i, h⟩
    refine ⟨Nat.pair d i, Set.ext fun a => ?_⟩
    simp only [Set.mem_ofPred_eq, Nat.unpair_pair, ← h a]
  · rintro ⟨m, rfl⟩
    exact ⟨m.unpair.1, m.unpair.2, fun _ => Iff.rfl⟩

end RecursivelyPresentablePH

/-- **Each level `Σₖᵖ` on bit words is recursively presentable.** -/
theorem recursivelyPresentable_SigmaP (k : ℕ) :
    RecursivelyPresentable encBits (SigmaP k encBits) := by
  have hin : ComputableInPolyTime (fun p : ℕ × List Bool => ((k, p.1), p.2))
      (encProd encUnary encBits) (encProd (encProd encUnary encUnary) encBits) := by fun_prop
  exact ⟨fun p => RecursivelyPresentablePH.phPresent ((k, p.1), p.2),
    RecursivelyPresentablePH.isComputable_phPresent.comp hin.isComputable,
    RecursivelyPresentablePH.sigmaP_eq_range_phPresent k⟩

/-- **Each level `Πₖᵖ` on bit words is recursively presentable.** -/
theorem recursivelyPresentable_PiP (k : ℕ) :
    RecursivelyPresentable encBits (PiP k encBits) :=
  PiP_eq_preimage_compl_SigmaP (k := k) (enc := encBits) ▸
    (recursivelyPresentable_SigmaP k).compl

/-- **`NP` on bit words is recursively presentable.** -/
theorem recursivelyPresentable_NP : RecursivelyPresentable encBits (NP encBits) :=
  SigmaP_one (enc := encBits) ▸ recursivelyPresentable_SigmaP 1

/-- **`coNP` on bit words is recursively presentable.** -/
theorem recursivelyPresentable_coNP : RecursivelyPresentable encBits (coNP encBits) :=
  PiP_one_eq_coNP (enc := encBits) ▸ recursivelyPresentable_PiP 1

/-- **`PH` on bit words is recursively presentable**, as the countable union of the uniformly
presented levels `Σₖᵖ`. -/
theorem recursivelyPresentable_PH : RecursivelyPresentable encBits (PH encBits) :=
  RecursivelyPresentable.iUnion_of_isComputable RecursivelyPresentablePH.isComputable_phPresent
    RecursivelyPresentablePH.sigmaP_eq_range_phPresent

end Cslib.Complexity
