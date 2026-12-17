/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Defs
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Algebra
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.CRT
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Compression
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Execution
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Field.ZMod

/-!
# Sparse-Exponent Commutative Raz–Shpilka PIT in `P` and Pre-Grouped Word-RAM Core

Top-level module formalizing white-box deterministic polynomial identity testing (PIT) for
commutative read-once oblivious algebraic branching programs (`Cslib.Circuits.Arithmetic.roabpProd`)
with binary-encoded sparse exponents, adapting [Raz and Shpilka][RazShpilka2005] and
[Nisan][Nisan1991NonCommutative]:

* **Raw-input multi-tape Turing machine `P` theorem (`sparseRatROABPPIT_mem_P`):** deterministic
  polynomial-time membership `SparseRatROABPPIT ∈ Complexity.P encIntSparseROABP` for
  integer-coefficient sparse ROABPs over `ℚ` directly on the raw binary-exponent encoding
  `encIntSparseROABP`. The multi-tape TM genuinely charges active-state compression, arbitrary
  binary-exponent equality/grouping (`encodeModSparseROABP_polyTime`), modular reduction,
  zero-swell multi-prime Chinese Remainder Theorem (CRT) iteration up to `crtPrimeBound`, and
  [Cook and Reckhow][CookReckhow1973] simulation of the Word-RAM core.
* **Pre-grouped Word-RAM core step (`sparseRazShpilkaProgram`,
  `answers_sparseRazShpilkaProgram_fromGroupedStream`):** an intermediate 28-register standard-basis
  Word-RAM (`Program .standard 28`) core over prime fields `ZMod p` that operates on the externally
  preprocessed, exponent-grouped, active-state-compressed single-word stream `encodeModSparseROABP`.
* **Algebraic core and Boolean-cube applications:** active-exponent linear independence
  (`linearIndependent_mul_X_pow_of_notMem`), Boolean-quotient layer reduction (`boolReduceLayers`,
  `forall_boolEval_eq_zero_iff_roabpProd_boolReduce_eq_zero`), and exact hypercube `#SAT`
  contraction (`sum_boolCube_eval_roabpProd`).

## Module structure

Publicly re-exported modules:
* `Defs`: data types (`ModSparseROABP`, `IntSparseROABP`), `enc_structure` binary encodings,
  `WellFormed` structures, polynomial semantics, Boolean-quotient definitions, Word-RAM stream
  layout (`encodeModSparseROABP`, `FitsModROABPWidth`, `modSparseROABPTime`), and CRT prime bounds
  (`intCoeffBitBudget`, `crtNumPrimes`, `crtPrimeBound`).
* `Algebra`: active-exponent linear independence, Boolean-quotient equivalence over any field,
  and exact hypercube `#SAT` sum contraction.

Privately imported internal modules (excluded from the public surface):
* `Echelon`: online-echelon functional model (`EchelonState`, `EchelonShape`, `GhostBasisInv`,
  `echelonFinalState`).
* `Compression`: active-state matrix compression and layer-loop ghost-basis invariant.
* `CRT`: integer coefficient magnitude bounds and modular reduction lemmas.
* `Subroutines`: 28-register Word-RAM code, register allocation, and low-level subroutine contracts.
* `Execution`: loop-level execution verification and worst-case instruction bound.
* `PolyTime`: multi-tape Turing-machine lowering and Cook–Reckhow simulation helpers.

## Main definitions

* `Cslib.Algorithms.WordRAM.ROABP.sparseRazShpilkaDecide`: functional online row-echelon PIT
  decider over active-state-compressed, exponent-grouped layers.
* `Cslib.Algorithms.WordRAM.ROABP.sparseRazShpilkaProgram`: compiled 28-register standard-basis
  Word-RAM core decider operating on pre-grouped streams `encodeModSparseROABP`.

## Main results

* `Cslib.Algorithms.WordRAM.ROABP.sparseRazShpilkaDecide_eq_true_iff`: exact identity-testing
  characterization for prime-modulus sparse ROABPs.
* `Cslib.Algorithms.WordRAM.ROABP.toRatMvPolynomial_eq_zero_iff_forall_prime_le`: zero-swell
  multi-prime CRT criterion over `ℚ`.
* `Cslib.Algorithms.WordRAM.ROABP.answers_sparseRazShpilkaProgram_fromGroupedStream`: intermediate
  Word-RAM core step certifying `sparseRazShpilkaProgram` on `encodeModSparseROABP` within
  `modSparseROABPTime` (with `not_readsWidth_sparseRazShpilkaProgram` and
  `isRandFree_sparseRazShpilkaProgram`).
* `Cslib.Algorithms.WordRAM.ROABP.ModSparseROABP.boolReduce_polyTime`,
  `Cslib.Algorithms.WordRAM.ROABP.encodeModSparseROABP_polyTime`: polynomial-time preprocessing
  certificates.
* `Cslib.Algorithms.WordRAM.ROABP.sparseRatROABPPIT_mem_P`: deterministic polynomial-time
  membership `SparseRatROABPPIT ∈ Complexity.P encIntSparseROABP` on the raw binary-exponent
  encoding.

## Implementation notes

* All three headline theorems registered in the results entry
  (`sparseRatROABPPIT_mem_P`, `sparseRazShpilkaDecide_eq_true_iff`,
  `toRatMvPolynomial_eq_zero_iff_forall_prime_le`) are defined in this top-level module while
  internal echelon, compression, CRT, Word-RAM, and Turing-lowering machinery stays private under
  `Cslib.Algorithms.WordRAM.ROABP.Internal`.
* Structural well-formedness (`ModSparseROABP.WellFormed`, `IntSparseROABP.WellFormed`) is
  modeled via `Prop`-valued `structure`s with named fields.

## References

* [N. Nisan, *Lower Bounds for Non-Commutative Computation*][Nisan1991NonCommutative]
* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
* [M. A. Forbes and A. Shpilka, *Quasipolynomial-Time Identity Testing of Non-Commutative and
  Read-Once Oblivious Algebraic Branching Programs*][ForbesShpilka2013]
* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP

open Cslib.WordRAM Cslib.Complexity Cslib.Algorithms.WordRAM.ROABP.Internal
open Cslib.Algorithms.WordRAM.ROABP.Internal.Reg
open _root_.Turing.MultiTapeTM

/-! ## Pure functional decider and correctness -/

/-- Pure functional mirror of `sparseRazShpilkaProgram`: returns `true` iff every entry of column
`snk` in the final compressed basis matrix is zero. -/
def sparseRazShpilkaDecide (inst : ModSparseROABP) : Bool :=
  (List.finRange inst.activeStates.length).all fun u =>
    decide ((echelonFinalState inst).mat u
      ⟨inst.activeStates.idxOf inst.snk, activeStates_snk_lt inst⟩ = 0)

/-- Pure correctness of `sparseRazShpilkaDecide`: for any prime modulus and structurally
well-formed modular sparse ROABP, `sparseRazShpilkaDecide inst = true` iff
`inst.toMvPolynomial = 0`. -/
theorem sparseRazShpilkaDecide_eq_true_iff (inst : ModSparseROABP)
    (hprime : inst.modulus.Prime) (hwf : inst.WellFormed) :
    sparseRazShpilkaDecide inst = true ↔ inst.toMvPolynomial = 0 := by
  have : Fact inst.modulus.Prime := ⟨hprime⟩
  set states := inst.activeStates
  set w := states.length
  set src' := states.idxOf inst.src
  set snk' := states.idxOf inst.snk
  have hsnk_lt : snk' < w := activeStates_snk_lt inst
  set groupsList := inst.layers.map (groupedLayerTerms inst.modulus states)
  have hdone := ghostBasisInv_layerLoop inst hprime hwf inst.layers.length le_rfl
  have htake_g : groupsList.take inst.layers.length = groupsList :=
    List.take_of_length_le (by simp [groupsList])
  rw [htake_g] at hdone
  set finalState := groupsList.foldl (processLayerNat inst.modulus) (EchelonState.init w src')
  obtain ⟨hshF, bF, hbF⟩ := hdone
  have htake_z :
      (inst.order.zip inst.layers).take inst.layers.length = inst.order.zip inst.layers :=
    List.take_of_length_le (by rw [List.length_zip, hwf.order_length_eq, Nat.min_self])
  have hpoly_eq : inst.toMvPolynomial =
      ∑ c : Fin w, if finalState.has c = 1 then
        (finalState.mat c ⟨snk', hsnk_lt⟩ : ZMod inst.modulus) • bF c else 0 := by
    rw [toMvPolynomial_eq_activeCompressed_prod inst hwf]
    simpa only [prefixVec, htake_z] using hbF.target_eq ⟨snk', hsnk_lt⟩
  have hdec : sparseRazShpilkaDecide inst = true ↔
      ∀ u : Fin w, finalState.mat u ⟨snk', hsnk_lt⟩ = 0 := by
    dsimp only [sparseRazShpilkaDecide, echelonFinalState]
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    exact forall_congr' fun _ => decide_eq_true_iff
  -- By linear independence of active basis elements, `toMvPolynomial = 0` iff column `snk'` is `0`.
  rw [hdec, hpoly_eq]
  refine ⟨fun hall => Finset.sum_eq_zero fun c _ => by simp [hall c], fun hsum0 u => ?_⟩
  have hsum_sub :
      (∑ c : {c : Fin w // finalState.has c = 1},
        (finalState.mat c.val ⟨snk', hsnk_lt⟩ : ZMod inst.modulus) • bF c.val) = 0 := by
    rw [← Finset.sum_filter] at hsum0
    rw [← hsum0]
    exact Finset.sum_bij (fun c _ => c.val)
      (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).right⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  by_cases hu : finalState.has u = 1
  · have hz := Fintype.linearIndependent_iff.mp hbF.linearIndependent
      (fun c => (finalState.mat c.val ⟨snk', hsnk_lt⟩ : ZMod inst.modulus)) hsum_sub ⟨u, hu⟩
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      (hshF.mat_lt u ⟨snk', hsnk_lt⟩)
  · have hu0 : finalState.has u = 0 := by
      have := hshF.has_le u
      omega
    exact hshF.inactive_zero u hu0 ⟨snk', hsnk_lt⟩

/-! ## Multi-prime CRT criterion over `ℚ` -/

/-- Zero-swell multi-prime CRT criterion: a well-formed integer-coefficient sparse ROABP over `ℚ`
is identically zero iff its reduction modulo every prime `p ≤ crtPrimeBound inst` is zero. -/
theorem toRatMvPolynomial_eq_zero_iff_forall_prime_le (inst : IntSparseROABP)
    (hwf : inst.WellFormed) :
    inst.toRatMvPolynomial = 0 ↔
      ∀ p ≤ crtPrimeBound inst, p.Prime → (inst.reduceMod p).toMvPolynomial = 0 := by
  rw [toRatMvPolynomial_eq_zero_iff_toIntMvPolynomial]
  constructor
  · intro h0 p _ hp
    rw [reduceMod_toMvPolynomial hp.pos, h0, map_zero]
    rfl
  · intro hall
    by_contra hne
    -- Pick a nonzero integer coefficient `a`; every prime `p ≤ crtPrimeBound inst` divides `a`.
    have hex : ∃ m : Fin inst.numVars →₀ ℕ, inst.toIntMvPolynomial.coeff m ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (MvPolynomial.ext _ _ fun m => by
        simpa [AddMonoidAlgebra.coeff_zero, zero_apply] using h m)
    obtain ⟨m, hm⟩ := hex
    set a := (inst.toIntMvPolynomial.coeff m).natAbs
    have ha_pos : 0 < a := Int.natAbs_pos.mpr hm
    have ha_lt : a < 2 ^ crtNumPrimes inst := toIntMvPolynomial_coeff_lt inst hwf m
    have hdvd_each : ∀ p ∈ Nat.primesLE (crtPrimeBound inst), p ∣ a := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
      have hz := hall p (Nat.le_of_mem_primesLE hp) hp_prime
      rw [reduceMod_toMvPolynomial hp_prime.pos] at hz
      have hcm : ((inst.toIntMvPolynomial.coeff m : ℤ) : ZMod p) = 0 := by
        have h1 := MvPolynomial.coeff_map (Int.castRingHom (ZMod p)) inst.toIntMvPolynomial m
        have h2 := congrArg (fun f : MvPolynomial (Fin inst.numVars) (ZMod p) => f.coeff m) hz
        have h3 : (MvPolynomial.map (Int.castRingHom (ZMod p))
            inst.toIntMvPolynomial).coeff m = 0 := h2.trans rfl
        simpa [Int.coe_castRingHom] using h1.symm.trans h3
      exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcm)
    have hprod_dvd : (∏ p ∈ Nat.primesLE (crtPrimeBound inst), p) ∣ a :=
      Finset.prod_primes_dvd a (fun p hp => (Nat.prime_of_mem_primesLE hp).prime) hdvd_each
    exact ((two_pow_crtNumPrimes_le_prod_primesLE inst).trans
      (Nat.le_of_dvd ha_pos hprod_dvd)).not_gt ha_lt

/-! ## Compiled 28-register Word-RAM core and certification -/

/-- Compiled 28-register standard-basis Word-RAM core program for modular Raz–Shpilka PIT over
pre-grouped, active-state-compressed single-word streams (`encodeModSparseROABP`). -/
def sparseRazShpilkaProgram : Program .standard 28 :=
  sparseRazShpilkaCode.program outReg

/-- `sparseRazShpilkaProgram` never reads the physical machine word width `width%`. -/
theorem not_readsWidth_sparseRazShpilkaProgram : ¬sparseRazShpilkaProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_sparseRazShpilkaCode outReg

/-- `sparseRazShpilkaProgram` is completely deterministic (`rand`-free). -/
theorem isRandFree_sparseRazShpilkaProgram : sparseRazShpilkaProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_sparseRazShpilkaCode

/-- Intermediate Word-RAM core step (not full raw-input sparse-exponent Word-RAM PIT): given the
externally preprocessed, exponent-grouped, active-state-compressed single-word stream
`encodeModSparseROABP inst` for a prime modulus, well-formed `inst`, and fitting single-word width
`ω`, `sparseRazShpilkaProgram` halts within `modSparseROABPTime inst` instructions with output
`1 ↔ inst.toMvPolynomial = 0`.

This is a step after [RazShpilka2005]: arbitrary-exponent grouping (`eraseDupsBy` / `filter`),
active-state compression (`states.idxOf`), and modular reduction (`t.coeff % p`) are performed
outside the Word-RAM by `encodeModSparseROABP` in `0` instructions, so `FitsModROABPWidth` and
`modSparseROABPTime` are independent of raw exponent magnitudes and unused `width`. For the
end-to-end raw-input complexity theorem charging all preprocessing on the binary-exponent encoding
`encIntSparseROABP`, see `sparseRatROABPPIT_mem_P`. -/
theorem answers_sparseRazShpilkaProgram_fromGroupedStream (inst : ModSparseROABP) (ω : ℕ)
    (hprime : inst.modulus.Prime) (hwf : inst.WellFormed)
    (hfit : FitsModROABPWidth inst ω) :
    sparseRazShpilkaProgram.Answers ω (encodeModSparseROABP inst)
      (inst.toMvPolynomial = 0) (modSparseROABPTime inst) := by
  obtain ⟨y, ⟨n, hn, hexec⟩, hout⟩ := exec_sparseRazShpilkaCode inst ω hprime hfit
  have hpos : 1 ≤ modSparseROABPTime inst := by
    unfold modSparseROABPTime
    dsimp only
    omega
  refine ⟨y.regs outReg, n + 1, hexec.executes outReg, by omega, ?_, ?_⟩
  · rw [hout]
    split_ifs <;> omega
  · rw [hout]
    change (if sparseRazShpilkaDecide inst = true then 1 else 0) = 1 ↔ _
    rw [← sparseRazShpilkaDecide_eq_true_iff inst hprime hwf]
    cases sparseRazShpilkaDecide inst <;> simp

/-! ## Polynomial-time preprocessing and `SparseRatROABPPIT ∈ P` -/

/-- `ModSparseROABP.boolReduce` is computable in polynomial time. -/
theorem ModSparseROABP.boolReduce_polyTime :
    ComputableInPolyTime ModSparseROABP.boolReduce encModSparseROABP encModSparseROABP := by
  have _ := boolReduceNatTerm_polyTime
  polytime [ModSparseROABP.boolReduce]

/-- WordRAM input encoding `encodeModSparseROABP` is computable in polynomial time. -/
theorem encodeModSparseROABP_polyTime :
    ComputableInPolyTime encodeModSparseROABP encModSparseROABP (encList encNat) := by
  have _ := activeStates_polyTime
  unfold encodeModSparseROABP
  refine Turing.MultiTapeTM.ComputableInPolyTime.listAppend' ?_
    (Turing.MultiTapeTM.ComputableInPolyTime.flatMapWith encodeGroupedLayer_polyTime
      (par := fun inst : ModSparseROABP => (inst.modulus, inst.activeStates))
      (list := ModSparseROABP.layers) ?_ ?_)
  all_goals polytime

/-- Deterministic polynomial-time membership `SparseRatROABPPIT ∈ Complexity.P encIntSparseROABP`,
certified by lowering `sparseRazShpilkaProgram` via Cook–Reckhow
(`CslibFrontier.Computability.WordRAM.Turing`) across the Chebyshev CRT prime bound
`crtPrimeBound`. -/
theorem sparseRatROABPPIT_mem_P :
    SparseRatROABPPIT ∈ Complexity.P encIntSparseROABP := by
  refine ⟨decideSparseRatROABPPIT sparseRazShpilkaDecide,
    decideSparseRatROABPPIT_polyTime sparseRazShpilkaDecide (fun _ => rfl)
      encodeModSparseROABP_polyTime,
    fun inst => ?_⟩
  unfold decideSparseRatROABPPIT
  rw [Bool.and_eq_true, decideIntWellFormed_eq_true_iff, SparseRatROABPPIT, Set.mem_ofPred_eq]
  refine and_congr_right fun hwf => ?_
  rw [toRatMvPolynomial_eq_zero_iff_forall_prime_le inst hwf, List.all_eq_true]
  constructor
  · intro hall p hp_mem
    have hp_lt : p < crtPrimeBound inst + 1 := List.mem_range.mp hp_mem
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hp : p.Prime
    · right
      have hsafe : safeReduceMod (inst, p) = inst.reduceMod p := by
        simp [safeReduceMod, (decideIntWellFormed_eq_true_iff inst).mpr hwf, hp]
      have hdec : sparseRazShpilkaDecide (inst.reduceMod p) = true :=
        (sparseRazShpilkaDecide_eq_true_iff (inst.reduceMod p) hp
          (reduceMod_wellFormed hwf p)).mpr (hall p (by omega) hp)
      unfold safeModDecideNat
      rw [hsafe]
      exact ite_eq_left hdec
    · exact Or.inl hp
  · intro hall p hp_le hp
    have hcase := hall p (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hcase
    have h1 : safeModDecideNat sparseRazShpilkaDecide (inst, p) = 1 :=
      hcase.resolve_left (not_not.mpr hp)
    have hsafe : safeReduceMod (inst, p) = inst.reduceMod p := by
      simp [safeReduceMod, (decideIntWellFormed_eq_true_iff inst).mpr hwf, hp]
    have hdec : sparseRazShpilkaDecide (inst.reduceMod p) = true := by
      unfold safeModDecideNat at h1
      rw [hsafe] at h1
      cases hd : sparseRazShpilkaDecide (inst.reduceMod p) with
      | true => rfl
      | false => simp [hd] at h1
    exact (sparseRazShpilkaDecide_eq_true_iff (inst.reduceMod p) hp
      (reduceMod_wellFormed hwf p)).mp hdec

end Cslib.Algorithms.WordRAM.ROABP
