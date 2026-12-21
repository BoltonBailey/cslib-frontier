/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.InnerSize
public import CslibFrontier.Computability.Circuit.Parallel
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.Algebra.DFT
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
public import Cslib.Computability.Circuit.Depth
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.AlmanWilliams
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Morgenstern's `Ω(N log N)` Linear-Circuit Bound and the Walsh–Hadamard Rigidity Dichotomy

This module formalizes Morgenstern's determinant bound for arbitrary-depth linear circuits
([Morgenstern][Morgenstern1973]; [Bürgisser, Clausen and
Shokrollahi][BurgisserClausenShokrollahi1997]), applies it to all `Matrix.IsHadamard`
transforms—including Sylvester–Hadamard (`Matrix.sylvesterHadamard`) and discrete Fourier
transforms (`Cslib.dft`)—constructs the matching depth-`≤ k`, size-`k · 2 ^ k` radix-2 Fast
Walsh–Hadamard Transform (`Cslib.Circuits.Linear.sylvesterHadamardCircuit`, after
[Cooley and Tukey][CooleyTukey1965]), and pairs it with the asymptotic Sylvester–Hadamard
non-rigidity of `AlmanWilliams.lean` ([Alman and Williams][AlmanWilliams2017]) to record the
dichotomy between Morgenstern's bounded-coefficient determinant barrier and Valiant's
unbounded-coefficient rigidity barrier ([Valiant][Valiant1977]) on Walsh–Hadamard matrices:

1. **Morgenstern's minor/determinant bound at arbitrary depth
   (`Computes.norm_det_le_prod_max_one_sum_norm`, `Computes.norm_det_le_pow_innerSize_of_norm_le`,
   `Computes.norm_det_le_two_pow_multiarySize_of_norm_le_one`):**
   Over every `[NormedCommRing K] [NormOneClass K]` (covering `ℤ`, `ℚ`, `ℝ`, `ℂ`, and all
   `[NormedField K]` and `[RCLike K]`), for every `c : Circuit (affineSignature K) n n` computing
   `x ↦ A *ᵥ x` (with no depth restriction):
   * *General product form (arbitrary fan-in):*
     `‖A.det‖ ≤ ∏ k : Fin c.size, max 1 (∑ a, ‖(c.program.lines k).op.coeffs a‖)`.
   * *Bounded-coefficient fan-in-2 form (`1 / 2 ≤ M`):* if `c.FanInAtMost 2` and every gate weight
     has `‖a_i‖ ≤ M`, then nullary constant gates contribute `1` and inner gates contribute at most
     `2 * M`, so `‖A.det‖ ≤ (2 * M) ^ c.innerSize ≤ (2 * M) ^ c.size`.
   * *Unit-modulus fan-in-2 form (`‖a_i‖ ≤ 1`):* both nullary constant gates and unary
     unit-scalar/phase gates (`arity ≤ 1`) contribute `1`, so
     `‖A.det‖ ≤ 2 ^ c.multiarySize ≤ 2 ^ c.innerSize ≤ 2 ^ c.size`.

2. **Unconditional `Ω(N log N)` lower bounds for Hadamard, Sylvester–Hadamard, and cyclic DFTs:**
   * Over any `[RCLike K]` (`ℝ` or `ℂ`), every finite Hadamard matrix `H : Matrix ι ι K` with
     `H.IsHadamard` satisfies `‖H.det‖ ^ 2 = (Fintype.card ι : ℝ) ^ Fintype.card ι`
     (`Matrix.IsHadamard.norm_det_sq`), yielding
     `(n : ℝ) * log₂ n ≤ 2 * log₂ (2 * M) * c.innerSize` for `‖a_i‖ ≤ M` (`1 / 2 ≤ M`,
     `Computes.mul_logb_le_innerSize_of_isHadamard_of_norm_le`) and
     `(n : ℝ) * log₂ n ≤ 2 * c.multiarySize` for `‖a_i‖ ≤ 1`
     (`Computes.mul_logb_le_multiarySize_of_isHadamard_of_norm_le_one`).
   * On `Matrix.sylvesterHadamard K k` (`N = 2 ^ k`), unit-modulus fan-in-2 circuits satisfy the
     exact integer bound `k * 2 ^ k ≤ 2 * c.multiarySize`
     (`Computes.mul_two_pow_le_multiarySize_sylvesterHadamard_of_norm_le_one`).
   * Over any `[RCLike K]` (in particular `ℂ` and `ℝ`), for every primitive `n`-th root of unity
     `ω : K` (`IsPrimitiveRoot ω n`), the Vandermonde DFT matrix
     `Matrix.vandermonde (fun j : Fin n => ω ^ (j : ℕ))` computing `Cslib.dft ω` satisfies
     `IsHadamard` (`Matrix.isHadamard_vandermonde_of_isPrimitiveRoot`), giving
     `(n : ℝ) * log₂ n ≤ 2 * log₂ (2 * M) * c.innerSize` (`1 / 2 ≤ M`) and
     `(n : ℝ) * log₂ n ≤ 2 * c.multiarySize` (`Computes.mul_logb_le_innerSize_dft_of_norm_le`,
     `Computes.mul_logb_le_multiarySize_dft_of_norm_le_one`).

3. **Matching radix-2 FWHT synthesis and the Morgenstern vs. Valiant-rigidity dichotomy:**
   * `Cslib.Circuits.Linear.sylvesterHadamardCircuit K k` computes `(sylvesterHadamard K k) *ᵥ ·`
     over any `[CommRing K]` in depth `≤ k`, fan-in `2`, `{1, -1}` gate weights, and exact size
     `multiarySize = size = k * 2 ^ k` (within a factor of `2` of Morgenstern's `k * 2 ^ (k - 1)`
     lower bound).
   * `Cslib.Circuits.Linear.sylvesterHadamard_morgenstern_vs_valiant_rigidity` combines the
     arbitrary-depth `k * 2 ^ k ≤ 2 * c.multiarySize` bounded-coefficient lower bound, the
     log-depth `k * 2 ^ k` `{1, -1}` synthesis upper bound, and the asymptotic failure of Valiant's
     rigidity premise for `sylvesterHadamard F k` over every field `F` (`AlmanWilliams.lean`).

## Main definitions

* `Cslib.Circuits.Linear.sylvesterHadamardCircuit`: explicit depth-`≤ k`, size-`k · 2 ^ k`
  fan-in-2 `{1, -1}` affine circuit computing `(sylvesterHadamard K k) *ᵥ ·`.

## Main results

* `Cslib.Circuits.Circuit.Computes.norm_det_le_prod_max_one_sum_norm`,
  `Cslib.Circuits.Circuit.Computes.norm_det_le_pow_innerSize_of_norm_le`,
  `Cslib.Circuits.Circuit.Computes.norm_det_le_two_pow_multiarySize_of_norm_le_one`: Morgenstern's
  determinant bounds over any normed commutative ring with `‖1‖ = 1`.
* `Matrix.IsHadamard.norm_det_sq`,
  `Matrix.isHadamard_vandermonde_of_isPrimitiveRoot`: Hadamard determinant identity and DFT
  Vandermonde Hadamard property over `[RCLike K]`.
* `Cslib.Circuits.Circuit.Computes.mul_logb_le_innerSize_of_isHadamard_of_norm_le`,
  `Cslib.Circuits.Circuit.Computes.mul_logb_le_multiarySize_of_isHadamard_of_norm_le_one`,
  `Cslib.Circuits.Circuit.Computes.mul_two_pow_le_multiarySize_sylvesterHadamard_of_norm_le_one`,
  `Cslib.Circuits.Circuit.Computes.mul_logb_le_innerSize_dft_of_norm_le`,
  `Cslib.Circuits.Circuit.Computes.mul_logb_le_multiarySize_dft_of_norm_le_one`: unconditional
  `Ω(N log N)` bounded-coefficient linear-circuit lower bounds at arbitrary depth.
* `Cslib.Circuits.Linear.computes_sylvesterHadamardCircuit`,
  `Cslib.Circuits.Linear.size_sylvesterHadamardCircuit`,
  `Cslib.Circuits.Linear.multiarySize_sylvesterHadamardCircuit`,
  `Cslib.Circuits.Linear.depth_sylvesterHadamardCircuit_le`: correctness, size, and log-depth of
  the radix-2 Fast Walsh–Hadamard Transform circuit.
* `Cslib.Circuits.Linear.sylvesterHadamard_morgenstern_vs_valiant_rigidity`: the Walsh–Hadamard
  bounded-coefficient vs. unbounded-coefficient rigidity dichotomy.

## References

* [J. Morgenstern, *Note on a Lower Bound of the Linear Complexity of the Fast Fourier
  Transform*][Morgenstern1973]
* [P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity
  Theory*][BurgisserClausenShokrollahi1997]
* [J. W. Cooley and J. W. Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*][CooleyTukey1965]
* [J. Alman and R. Williams, *Probabilistic Rank and Matrix Rigidity*][AlmanWilliams2017]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

open Finset Filter Matrix

/-! ### Section 1: Morgenstern's Minor and Determinant Bound over Normed Commutative Rings -/

namespace Cslib.Circuits

section MorgensternMinor

variable {K : Type*} {n g : ℕ}

/-- Linear coefficient of input `j` at wire `w` of an `affineSignature K` program. -/
private def wireCoeff [Ring K] (p : Program (affineSignature K) n g) (w : Wire n g)
    (j : Fin n) : K :=
  p.trace (affineInterpretation K) (Pi.single j 1) w - p.trace (affineInterpretation K) 0 w

private theorem wireCoeff_input [Ring K] (p : Program (affineSignature K) n g) (i j : Fin n) :
    wireCoeff p (.input i) j = if i = j then 1 else 0 := by
  simp [wireCoeff, Pi.single_apply]

private theorem wireCoeff_gate [Ring K] (p : Program (affineSignature K) n g) (k : Fin g)
    (j : Fin n) :
    wireCoeff p (.gate k) j =
      ∑ a, (p.lines k).op.coeffs a * wireCoeff p ((p.lines k).wires a) j := by
  simp only [wireCoeff, Program.trace_gate, affineInterpretation]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => (mul_sub _ _ _).symm

/-- `Wire.Before m w` holds when `w` is an input wire or a gate `.gate k` with `k < m`. -/
private def Wire.Before {n g : ℕ} (m : ℕ) : Wire n g → Prop
  | .input _ => True
  | .gate k => (k : ℕ) < m

private theorem det_updateRow_finset_sum {ι α R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (i : ι) (s : Finset α) (f : α → ι → R) :
    (M.updateRow i (∑ a ∈ s, f a)).det = ∑ a ∈ s, (M.updateRow i (f a)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun c => by simp
  | insert a₀ s ha₀ ih =>
    rw [Finset.sum_insert ha₀, Matrix.det_updateRow_add, ih, Finset.sum_insert ha₀]

/-- Base case (`m = 0`): a wire matrix built solely from input wires is a row-selection of `1`,
so its determinant has norm at most `1`. -/
private theorem norm_det_wireMatrix_zero [NormedCommRing K] [NormOneClass K]
    (p : Program (affineSignature K) n g) (ws : Fin n → Wire n g)
    (hbefore : ∀ o, Wire.Before 0 (ws o)) :
    ‖(Matrix.of fun o j => wireCoeff p (ws o) j).det‖ ≤ 1 := by
  have hex : ∀ o, ∃ i, ws o = .input i := fun o => by
    cases hw : ws o with
    | input i => exact ⟨i, rfl⟩
    | gate k => exact False.elim (Nat.not_lt_zero k (by simpa [hw, Wire.Before] using hbefore o))
  let idx : Fin n → Fin n := fun o => Classical.choose (hex o)
  have hws : ∀ o, ws o = .input (idx o) := fun o => Classical.choose_spec (hex o)
  have hmat : (Matrix.of fun o j => wireCoeff p (ws o) j) =
      (1 : Matrix (Fin n) (Fin n) K).submatrix idx id := by
    ext o j
    simp [hws o, wireCoeff_input, Matrix.one_apply]
  rw [hmat]
  by_cases hinj : Function.Injective idx
  · let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).mpr ⟨hinj, rfl⟩)
    have hσ : (σ : Fin n → Fin n) = idx := rfl
    rw [← hσ, Matrix.det_permute σ 1, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨o₁, o₂, heq, hne⟩ := hinj
    rw [Matrix.det_zero_of_row_eq hne
      (funext fun j => by rw [Matrix.submatrix_apply, Matrix.submatrix_apply, heq]), norm_zero]
    exact zero_le_one

/-- Multilinear expansion of the wire-coefficient determinant along a row `o₀` reading gate `km`. -/
private theorem det_wireMatrix_expand_gate [CommRing K] (p : Program (affineSignature K) n g)
    (ws : Fin n → Wire n g) (o₀ : Fin n) (km : Fin g) (hws_o₀ : ws o₀ = .gate km) :
    (Matrix.of fun o j => wireCoeff p (ws o) j).det =
      ∑ a, (p.lines km).op.coeffs a *
        (Matrix.of fun o j =>
          wireCoeff p (Function.update ws o₀ ((p.lines km).wires a) o) j).det := by
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun o j => wireCoeff p (ws o) j
  have hM_eq : M = M.updateRow o₀ (∑ a, (p.lines km).op.coeffs a •
      fun j => wireCoeff p ((p.lines km).wires a) j) := by
    ext o j
    by_cases ho : o = o₀
    · subst ho
      simp [M, hws_o₀, wireCoeff_gate, Finset.sum_apply]
    · simp [M, ho]
  rw [congrArg Matrix.det hM_eq, det_updateRow_finset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.det_updateRow_smul]
  congr 2
  ext o j
  by_cases ho : o = o₀ <;> simp [M, ho]

private theorem Wire.before_of_before_succ_ne {n g m : ℕ} (hm1 : m < g) {w : Wire n g}
    (hb : Wire.Before (m + 1) w) (hno : w ≠ .gate ⟨m, hm1⟩) : Wire.Before m w := by
  cases w with
  | input _ => trivial
  | gate k =>
    dsimp only [Wire.Before] at hb ⊢
    have hkne : (k : ℕ) ≠ m := fun he => hno (congrArg Wire.gate (Fin.ext he))
    omega

/-- Single-hit inductive step: when `ws o₀ = .gate km` and all other outputs are before stage `m`,
expanding along row `o₀` multiplies the stage-`m` determinant bound `Pm` by `∑ a, ‖w_{km, a}‖`. -/
private theorem norm_det_wireMatrix_expand_le [NormedCommRing K]
    (p : Program (affineSignature K) n g) {m : ℕ} (hm1 : m < g) (ws : Fin n → Wire n g)
    (o₀ : Fin n) (hws_o₀ : ws o₀ = .gate ⟨m, hm1⟩)
    (hbefore_other : ∀ o, o ≠ o₀ → Wire.Before m (ws o)) {Pm : ℝ}
    (ih : ∀ ws' : Fin n → Wire n g, (∀ o, Wire.Before m (ws' o)) →
      ‖(Matrix.of fun o j => wireCoeff p (ws' o) j).det‖ ≤ Pm) :
    ‖(Matrix.of fun o j => wireCoeff p (ws o) j).det‖ ≤
      (∑ a, ‖(p.lines ⟨m, hm1⟩).op.coeffs a‖) * Pm := by
  let km : Fin g := ⟨m, hm1⟩
  have hbefore_arg : ∀ a, Wire.Before m ((p.lines km).wires a) := fun a => by
    cases hw : (p.lines km).wires a with
    | input _ => trivial
    | gate j => exact p.lt_of_lines_wires_eq_gate km a j hw
  rw [det_wireMatrix_expand_gate p ws o₀ km hws_o₀]
  calc ‖∑ a, (p.lines km).op.coeffs a *
          (Matrix.of fun o j =>
            wireCoeff p (Function.update ws o₀ ((p.lines km).wires a) o) j).det‖
      ≤ ∑ a, ‖(p.lines km).op.coeffs a‖ *
          ‖(Matrix.of fun o j =>
            wireCoeff p (Function.update ws o₀ ((p.lines km).wires a) o) j).det‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_mul_le _ _)
    _ ≤ ∑ a, ‖(p.lines km).op.coeffs a‖ * Pm := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _ fun o => ?_)
          (norm_nonneg _)
        by_cases ho : o = o₀
        · subst ho
          simp [hbefore_arg a]
        · simp [ho, hbefore_other o ho]
    _ = (∑ a, ‖(p.lines km).op.coeffs a‖) * Pm := (Finset.sum_mul _ _ _).symm

/-- Stage-by-stage minor bound: for every `m ≤ g` and every tuple `ws : Fin n → Wire n g` of wires
strictly before stage `m`, the `n × n` matrix of input coefficients of `ws` has determinant norm
at most `∏_{k < m} max 1 (∑ a, ‖w_{k, a}‖)`. -/
private theorem norm_det_wireMatrix_le_stage [NormedCommRing K] [NormOneClass K]
    (p : Program (affineSignature K) n g) :
    ∀ {m : ℕ} (_ : m ≤ g) (ws : Fin n → Wire n g),
      (∀ o, Wire.Before m (ws o)) →
      ‖(Matrix.of fun o j => wireCoeff p (ws o) j).det‖ ≤
        ∏ k ∈ Finset.univ.filter (fun k : Fin g => (k : ℕ) < m),
          max (1 : ℝ) (∑ a, ‖(p.lines k).op.coeffs a‖) := by
  intro m
  induction m with
  | zero =>
    intro _ ws hbefore
    rw [show (Finset.univ.filter fun k : Fin g => (k : ℕ) < 0) = ∅ by simp, Finset.prod_empty]
    exact norm_det_wireMatrix_zero p ws hbefore
  | succ m ih =>
    intro hm1 ws hbefore
    let km : Fin g := ⟨m, hm1⟩
    have hm_le : m ≤ g := Nat.le_of_succ_le hm1
    have hfilt : (Finset.univ.filter fun k : Fin g => (k : ℕ) < m + 1) =
        insert km (Finset.univ.filter fun k : Fin g => (k : ℕ) < m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, km]
      omega
    rw [hfilt, Finset.prod_insert (by simp [km])]
    set Pm : ℝ := ∏ k ∈ Finset.univ.filter (fun k : Fin g => (k : ℕ) < m),
      max (1 : ℝ) (∑ a, ‖(p.lines k).op.coeffs a‖)
    have hPm_nonneg : 0 ≤ Pm := Finset.prod_nonneg fun _ _ => by positivity
    let hits : Finset (Fin n) := Finset.univ.filter fun o => ws o = .gate km
    rcases Nat.lt_trichotomy hits.card 1 with h0 | h1 | h2
    · have hempty : hits = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
      have hbefore_m : ∀ o, Wire.Before m (ws o) := fun o =>
        Wire.before_of_before_succ_ne hm1 (hbefore o) fun h =>
          Finset.notMem_empty o (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ o, h⟩)
      exact (ih hm_le ws hbefore_m).trans <| by
        simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) _) hPm_nonneg
    · obtain ⟨o₀, ho₀⟩ := Finset.card_eq_one.mp h1
      have hmem₀ : o₀ ∈ hits := ho₀ ▸ Finset.mem_singleton_self o₀
      have hws_o₀ : ws o₀ = .gate km := (Finset.mem_filter.mp hmem₀).2
      have hbefore_other : ∀ o, o ≠ o₀ → Wire.Before m (ws o) := fun o hne =>
        Wire.before_of_before_succ_ne hm1 (hbefore o) fun h =>
          hne (Finset.mem_singleton.mp (ho₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ o, h⟩))
      exact (norm_det_wireMatrix_expand_le p hm1 ws o₀ hws_o₀ hbefore_other (ih hm_le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hPm_nonneg)
    · obtain ⟨o₁, ho₁, o₂, ho₂, hne⟩ := Finset.one_lt_card.mp h2
      rw [Matrix.det_zero_of_row_eq hne
          (funext fun j => by simp [(Finset.mem_filter.mp ho₁).2, (Finset.mem_filter.mp ho₂).2]),
        norm_zero]
      positivity

/-- Collapse the stage product onto a subset `S` of counted gates when outside gates have weight
sum at most `1` and counted gates have weight sum at most `B` (`1 ≤ B`). -/
private theorem prod_max_one_sum_norm_le_pow [NormedCommRing K]
    (c : Circuit (affineSignature K) n n) (S : Finset (Fin c.size)) {B : ℝ} (hB : 1 ≤ B)
    (hin : ∀ k ∈ S, ∑ a, ‖(c.program.lines k).op.coeffs a‖ ≤ B)
    (hout : ∀ k ∉ S, ∑ a, ‖(c.program.lines k).op.coeffs a‖ ≤ 1) :
    (∏ k : Fin c.size, max (1 : ℝ) (∑ a, ‖(c.program.lines k).op.coeffs a‖)) ≤
      B ^ S.card := by
  calc (∏ k : Fin c.size, max (1 : ℝ) (∑ a, ‖(c.program.lines k).op.coeffs a‖))
      ≤ ∏ k : Fin c.size, if k ∈ S then B else 1 := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
        split_ifs with hk
        · exact max_le hB (hin k hk)
        · exact max_le le_rfl (hout k hk)
    _ = B ^ S.card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Finset.filter_univ_mem]

end MorgensternMinor

namespace Circuit

/-- **Morgenstern's determinant bound, general product form**
([Morgenstern][Morgenstern1973]; [Bürgisser, Clausen and
Shokrollahi][BurgisserClausenShokrollahi1997]): over any normed commutative ring `K` with
`‖(1 : K)‖ = 1` and at any circuit depth or fan-in, if `c : Circuit (affineSignature K) n n`
computes `x ↦ A *ᵥ x`, then
`‖A.det‖ ≤ ∏ k : Fin c.size, max 1 (∑ a, ‖(c.program.lines k).op.coeffs a‖)`. -/
theorem Computes.norm_det_le_prod_max_one_sum_norm {K : Type*} [NormedCommRing K] [NormOneClass K]
    {n : ℕ} {c : Circuit (affineSignature K) n n} {A : Matrix (Fin n) (Fin n) K}
    (hc : c.Computes (affineInterpretation K) (A *ᵥ ·)) :
    ‖A.det‖ ≤ ∏ k : Fin c.size, max (1 : ℝ) (∑ a, ‖(c.program.lines k).op.coeffs a‖) := by
  have hA : A = Matrix.of fun o j => wireCoeff c.program (c.outputs o) j := by
    ext o j
    have hcoeff := congrArg₂ (· - ·) (congrFun (hc (Pi.single j 1)) o) (congrFun (hc 0) o)
    simpa only [wireCoeff, Circuit.eval, Function.comp_apply, mulVec_zero, Pi.zero_apply,
      mulVec_single_one, sub_zero, col_apply, of_apply] using hcoeff.symm
  have hbefore : ∀ o, Wire.Before c.size (c.outputs o) := fun o => by
    cases h : c.outputs o with
    | input _ => trivial
    | gate k => exact k.isLt
  rw [hA, ← Finset.filter_true_of_mem (s := Finset.univ) fun k _ => k.isLt]
  exact norm_det_wireMatrix_le_stage c.program le_rfl c.outputs hbefore

/-- **Morgenstern's determinant bound for fan-in-2 bounded-coefficient circuits:**
if `c : Circuit (affineSignature K) n n` computes `x ↦ A *ᵥ x` with fan-in at most `2` and all gate
coefficients of norm at most `M` (`1 / 2 ≤ M`), then `‖A.det‖ ≤ (2 * M) ^ c.innerSize` (nullary
constant gates cost nothing). -/
theorem Computes.norm_det_le_pow_innerSize_of_norm_le {K : Type*} [NormedCommRing K]
    [NormOneClass K] {n : ℕ} {c : Circuit (affineSignature K) n n} {A : Matrix (Fin n) (Fin n) K}
    (hc : c.Computes (affineInterpretation K) (A *ᵥ ·)) (hfan : c.FanInAtMost 2)
    {M : ℝ} (hM : 1 / 2 ≤ M)
    (hw : ∀ (k : Fin c.size) (a : Fin ((affineSignature K).Arity (c.program.lines k).op)),
      ‖(c.program.lines k).op.coeffs a‖ ≤ M) :
    ‖A.det‖ ≤ (2 * M) ^ c.innerSize := by
  refine hc.norm_det_le_prod_max_one_sum_norm.trans
    (prod_max_one_sum_norm_le_pow c c.program.innerGates (by linarith) (fun k _ => ?_)
      (fun k hk => ?_))
  · have hsum : (∑ a, ‖(c.program.lines k).op.coeffs a‖) ≤
        ((affineSignature K).Arity (c.program.lines k).op : ℝ) * M := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => hw k a
    exact hsum.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Program.fanInAtMost_iff.mp hfan k) (by linarith))
  · have har0 : (affineSignature K).Arity (c.program.lines k).op = 0 := by
      simpa [Program.mem_innerGates] using hk
    rw [Finset.sum_eq_zero fun a _ => Fin.elim0 (har0 ▸ a)]
    exact zero_le_one

/-- **Morgenstern's unit-modulus determinant bound (`‖A.det‖ ≤ 2 ^ c.multiarySize`):**
if `c : Circuit (affineSignature K) n n` computes `x ↦ A *ᵥ x` with fan-in at most `2` and all gate
coefficients of norm at most `1`, then both nullary constant gates and unary unit-scalar/phase
gates contribute factor `1`, giving `‖A.det‖ ≤ 2 ^ c.multiarySize`. -/
theorem Computes.norm_det_le_two_pow_multiarySize_of_norm_le_one
    {K : Type*} [NormedCommRing K] [NormOneClass K] {n : ℕ}
    {c : Circuit (affineSignature K) n n} {A : Matrix (Fin n) (Fin n) K}
    (hc : c.Computes (affineInterpretation K) (A *ᵥ ·)) (hfan : c.FanInAtMost 2)
    (hw : ∀ (k : Fin c.size) (a : Fin ((affineSignature K).Arity (c.program.lines k).op)),
      ‖(c.program.lines k).op.coeffs a‖ ≤ 1) :
    ‖A.det‖ ≤ (2 : ℝ) ^ c.multiarySize := by
  have hsum_le : ∀ k : Fin c.size,
      (∑ a, ‖(c.program.lines k).op.coeffs a‖) ≤
        ((affineSignature K).Arity (c.program.lines k).op : ℝ) := fun k => by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => hw k a
  refine hc.norm_det_le_prod_max_one_sum_norm.trans
    (prod_max_one_sum_norm_le_pow c c.program.multiaryGates one_le_two (fun k _ => ?_)
      (fun k hk => ?_))
  · exact (hsum_le k).trans (by exact_mod_cast Program.fanInAtMost_iff.mp hfan k)
  · have har1 : (affineSignature K).Arity (c.program.lines k).op ≤ 1 := by
      have := Program.mem_multiaryGates.not.mp hk
      omega
    exact (hsum_le k).trans (by exact_mod_cast har1)

end Circuit

end Cslib.Circuits

/-! ### Section 2: `Ω(N log N)` Lower Bounds for Hadamard, Sylvester–Hadamard, and Cyclic DFTs -/

namespace Matrix

/-- Over `ℝ` or `ℂ` (`[RCLike K]`), every finite Hadamard matrix `H : Matrix ι ι K` satisfies
`‖H.det‖ ^ 2 = (Fintype.card ι : ℝ) ^ Fintype.card ι`. -/
theorem IsHadamard.norm_det_sq {ι K : Type*} [Fintype ι] [DecidableEq ι] [RCLike K]
    {H : Matrix ι ι K} (hH : H.IsHadamard) :
    ‖H.det‖ ^ 2 = (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  have hdet := congrArg Matrix.det hH.mul_conjTranspose
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  have hnorm := congrArg norm hdet
  rw [norm_mul, norm_star, ← sq, norm_pow, RCLike.norm_natCast] at hnorm
  exact hnorm

/-- Row orthogonality of the Vandermonde matrix `((ω ^ i) ^ j)` for a primitive `n`-th root of
unity `ω` over `ℝ` or `ℂ` (`n ≠ 0`). -/
private theorem vandermonde_primitiveRoot_row_dot {K : Type*} [RCLike K] {n : ℕ}
    {ω : K} (hω : IsPrimitiveRoot ω n) (hunit : ∀ k : ℕ, ω ^ k * star (ω ^ k) = 1)
    (i k : Fin n) :
    (∑ j : Fin n, (ω ^ (i : ℕ)) ^ (j : ℕ) * star ((ω ^ (k : ℕ)) ^ (j : ℕ))) =
      if i = k then (n : K) else 0 := by
  have hterm : ∀ j : Fin n,
      (ω ^ (i : ℕ)) ^ (j : ℕ) * star ((ω ^ (k : ℕ)) ^ (j : ℕ)) =
        (ω ^ (i : ℕ) * star (ω ^ (k : ℕ))) ^ (j : ℕ) := fun j => by
    rw [star_pow, mul_pow]
  simp_rw [hterm]
  by_cases hik : i = k
  · subst hik
    rw [hunit (i : ℕ)]
    simp
  · set z : K := ω ^ (i : ℕ) * star (ω ^ (k : ℕ))
    rw [ite_eq_right hik, Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
    have hzn : z ^ n = 1 := by
      dsimp only [z]
      rw [mul_pow, ← pow_mul, mul_comm (i : ℕ) n, pow_mul, hω.pow_eq_one, one_pow, one_mul,
        ← star_pow, ← pow_mul, mul_comm (k : ℕ) n, pow_mul, hω.pow_eq_one, one_pow, star_one]
    have hz_ne1 : z ≠ 1 := fun hz1 => hik <| Fin.ext <| by
      have hmul := congrArg (· * ω ^ (k : ℕ)) hz1
      dsimp only [z] at hmul
      rw [mul_assoc, mul_comm (star (ω ^ (k : ℕ))), hunit (k : ℕ), mul_one, one_mul] at hmul
      exact hω.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr k.isLt)) hmul
    have hgeom := geom_sum_mul z n
    rw [hzn, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne1)

/-- Over `ℝ` or `ℂ` (`[RCLike K]`), for any primitive `n`-th root of unity `ω : K`, the `n × n`
Vandermonde DFT matrix `Matrix.vandermonde (fun j : Fin n => ω ^ (j : ℕ))` (computing
`Cslib.dft ω`) is a Hadamard matrix (`IsHadamard`). -/
theorem isHadamard_vandermonde_of_isPrimitiveRoot {K : Type*} [RCLike K] {n : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω n) :
    (Matrix.vandermonde fun j : Fin n => ω ^ (j : ℕ)).IsHadamard := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨fun i => i.elim0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set V := Matrix.vandermonde fun j : Fin n => ω ^ (j : ℕ)
  have hnorm_ω : ‖ω‖ = 1 := by
    have hpow : ‖ω‖ ^ n = 1 := by rw [← norm_pow, hω.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hn0).mp hpow
  have hunit : ∀ k : ℕ, ω ^ k * star (ω ^ k) = 1 := fun k => by
    rw [RCLike.star_def, RCLike.mul_conj, norm_pow, hnorm_ω, one_pow, RCLike.ofReal_one, one_pow]
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    simp only [V, vandermonde_apply, ← pow_mul]
    exact ⟨(mul_comm _ _).trans (hunit _), hunit _⟩
  · ext i k
    simpa [V, Matrix.mul_apply, conjTranspose_apply, vandermonde_apply, Matrix.one_apply] using
      vandermonde_primitiveRoot_row_dot hω hunit i k
  · ext i k
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.card_fin]
    have hsum : (∑ j : Fin n, star (V j i) * V j k) =
        ∑ j : Fin n, (ω ^ (k : ℕ)) ^ (j : ℕ) * star ((ω ^ (i : ℕ)) ^ (j : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [V, vandermonde_apply, ← pow_mul]
      rw [mul_comm (star _), mul_comm (j : ℕ) (i : ℕ), mul_comm (j : ℕ) (k : ℕ)]
    rw [hsum, vandermonde_primitiveRoot_row_dot hω hunit k i]
    simp [Matrix.one_apply, eq_comm]

end Matrix

namespace Cslib.Circuits.Circuit

/-- Logarithmic consequence of a Hadamard determinant bound `‖H.det‖ ≤ B ^ s` (`1 ≤ B`). -/
private theorem mul_logb_le_of_isHadamard_of_norm_det_le {K : Type*} [RCLike K] {n s : ℕ}
    {H : Matrix (Fin n) (Fin n) K} (hH : H.IsHadamard) {B : ℝ} (hB : 1 ≤ B)
    (hdet : ‖H.det‖ ≤ B ^ s) :
    (n : ℝ) * Real.logb 2 n ≤ 2 * Real.logb 2 B * (s : ℝ) := by
  have hB_pos : 0 < B := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 B := Real.logb_nonneg one_lt_two hB
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [CharP.cast_eq_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) hlog_nonneg) (Nat.cast_nonneg _)
  have hnR_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hsq : (n : ℝ) ^ n ≤ (B ^ s) ^ 2 := by
    rw [← Fintype.card_fin n, ← hH.norm_det_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hdet 2
  real_log [Real.logb, hsq]

/-- **Morgenstern's `Ω(n log n)` bound for Hadamard matrices (`innerSize`, `1 / 2 ≤ M`):**
over `ℝ` or `ℂ` (`[RCLike K]`), every arbitrary-depth fan-in-2 circuit
`c : Circuit (affineSignature K) n n` with gate weights `‖a_i‖ ≤ M` (`1 / 2 ≤ M`) computing
`H *ᵥ ·` for an `n × n` Hadamard matrix `H` satisfies
`(n : ℝ) * Real.logb 2 n ≤ 2 * Real.logb 2 (2 * M) * c.innerSize`. -/
theorem Computes.mul_logb_le_innerSize_of_isHadamard_of_norm_le {K : Type*} [RCLike K] {n : ℕ}
    {c : Circuit (affineSignature K) n n} {H : Matrix (Fin n) (Fin n) K}
    (hH : H.IsHadamard) (hc : c.Computes (affineInterpretation K) (H *ᵥ ·))
    (hfan : c.FanInAtMost 2) {M : ℝ} (hM : 1 / 2 ≤ M)
    (hw : ∀ (k : Fin c.size) (a : Fin ((affineSignature K).Arity (c.program.lines k).op)),
      ‖(c.program.lines k).op.coeffs a‖ ≤ M) :
    (n : ℝ) * Real.logb 2 n ≤ 2 * Real.logb 2 (2 * M) * (c.innerSize : ℝ) :=
  mul_logb_le_of_isHadamard_of_norm_det_le hH (by linarith)
    (hc.norm_det_le_pow_innerSize_of_norm_le hfan hM hw)

/-- **Morgenstern's sharp `(n log₂ n) / 2` bound for Hadamard matrices (`multiarySize`, `M = 1`):**
over `ℝ` or `ℂ` (`[RCLike K]`), every arbitrary-depth fan-in-2 circuit
`c : Circuit (affineSignature K) n n` with unit-bounded gate weights `‖a_i‖ ≤ 1` computing
`H *ᵥ ·` for an `n × n` Hadamard matrix `H` satisfies
`(n : ℝ) * Real.logb 2 n ≤ 2 * (c.multiarySize : ℝ)` (constants and unary unit-phase scalings are
free). -/
theorem Computes.mul_logb_le_multiarySize_of_isHadamard_of_norm_le_one
    {K : Type*} [RCLike K] {n : ℕ}
    {c : Circuit (affineSignature K) n n} {H : Matrix (Fin n) (Fin n) K}
    (hH : H.IsHadamard) (hc : c.Computes (affineInterpretation K) (H *ᵥ ·))
    (hfan : c.FanInAtMost 2)
    (hw : ∀ (k : Fin c.size) (a : Fin ((affineSignature K).Arity (c.program.lines k).op)),
      ‖(c.program.lines k).op.coeffs a‖ ≤ 1) :
    (n : ℝ) * Real.logb 2 n ≤ 2 * (c.multiarySize : ℝ) := by
  have h := mul_logb_le_of_isHadamard_of_norm_det_le hH one_le_two
    (hc.norm_det_le_two_pow_multiarySize_of_norm_le_one hfan hw)
  simpa [Real.logb_self_eq_one one_lt_two] using h

/-- **Exact integer `k · 2 ^ k ≤ 2 · c.multiarySize` bound on `sylvesterHadamard K k`:**
over `ℝ` or `ℂ` (`[RCLike K]`), every arbitrary-depth fan-in-2 affine circuit `c` with gate weights
`‖a_i‖ ≤ 1` computing `(sylvesterHadamard K k) *ᵥ ·` uses at least `k * 2 ^ (k - 1)` multiary
gates (`k * 2 ^ k ≤ 2 * c.multiarySize`). -/
theorem Computes.mul_two_pow_le_multiarySize_sylvesterHadamard_of_norm_le_one
    {K : Type*} [RCLike K] {k : ℕ}
    {c : Circuit (affineSignature K) (2 ^ k) (2 ^ k)}
    (hc : c.Computes (affineInterpretation K) ((Matrix.sylvesterHadamard K k) *ᵥ ·))
    (hfan : c.FanInAtMost 2)
    (hw : ∀ (gIdx : Fin c.size) (a : Fin ((affineSignature K).Arity (c.program.lines gIdx).op)),
      ‖(c.program.lines gIdx).op.coeffs a‖ ≤ 1) :
    k * 2 ^ k ≤ 2 * c.multiarySize := by
  have h := hc.mul_logb_le_multiarySize_of_isHadamard_of_norm_le_one
    (Matrix.isHadamard_sylvesterHadamard K k) hfan hw
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
    Real.logb_rpow two_pos (by norm_num), Real.rpow_natCast] at h
  exact_mod_cast (by cast_linarith : ((k * 2 ^ k : ℕ) : ℝ) ≤ ((2 * c.multiarySize : ℕ) : ℝ))

/-- **Morgenstern's `Ω(n log n)` bound for cyclic DFT (`Cslib.dft ω`, `1 / 2 ≤ M`):**
over `ℝ` or `ℂ` (`[RCLike K]`), for any primitive `n`-th root of unity `ω : K`, every
arbitrary-depth fan-in-2 `Circuit (affineSignature K) n n` with gate weights `‖a_i‖ ≤ M`
(`1 / 2 ≤ M`) computing `Cslib.dft ω` satisfies
`(n : ℝ) * Real.logb 2 n ≤ 2 * Real.logb 2 (2 * M) * c.innerSize`. -/
theorem Computes.mul_logb_le_innerSize_dft_of_norm_le {K : Type*} [RCLike K] {n : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω n) {c : Circuit (affineSignature K) n n}
    (hc : c.Computes (affineInterpretation K) (Cslib.dft ω))
    (hfan : c.FanInAtMost 2) {M : ℝ} (hM : 1 / 2 ≤ M)
    (hw : ∀ (k : Fin c.size) (a : Fin ((affineSignature K).Arity (c.program.lines k).op)),
      ‖(c.program.lines k).op.coeffs a‖ ≤ M) :
    (n : ℝ) * Real.logb 2 n ≤ 2 * Real.logb 2 (2 * M) * (c.innerSize : ℝ) :=
  Computes.mul_logb_le_innerSize_of_isHadamard_of_norm_le
    (Matrix.isHadamard_vandermonde_of_isPrimitiveRoot hω)
    (fun x => (hc x).trans (Cslib.dft_eq_vandermonde_mulVec ω x)) hfan hM hw

/-- **Morgenstern's sharp `(n log₂ n) / 2` bound for cyclic DFT (`multiarySize`, `M = 1`):**
over `ℝ` or `ℂ` (`[RCLike K]`), for any primitive `n`-th root of unity `ω : K`, every
arbitrary-depth fan-in-2 `Circuit (affineSignature K) n n` with unit-bounded gate weights
`‖a_i‖ ≤ 1` computing `Cslib.dft ω` satisfies `(n : ℝ) * Real.logb 2 n ≤ 2 * (c.multiarySize : ℝ)`
(constants and unary twiddle-factor rotations `x ↦ ω ^ t * x` are free). -/
theorem Computes.mul_logb_le_multiarySize_dft_of_norm_le_one {K : Type*} [RCLike K] {n : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω n) {c : Circuit (affineSignature K) n n}
    (hc : c.Computes (affineInterpretation K) (Cslib.dft ω))
    (hfan : c.FanInAtMost 2)
    (hw : ∀ (k : Fin c.size) (a : Fin ((affineSignature K).Arity (c.program.lines k).op)),
      ‖(c.program.lines k).op.coeffs a‖ ≤ 1) :
    (n : ℝ) * Real.logb 2 n ≤ 2 * (c.multiarySize : ℝ) :=
  Computes.mul_logb_le_multiarySize_of_isHadamard_of_norm_le_one
    (Matrix.isHadamard_vandermonde_of_isPrimitiveRoot hω)
    (fun x => (hc x).trans (Cslib.dft_eq_vandermonde_mulVec ω x)) hfan hw

end Cslib.Circuits.Circuit

/-! ### Section 3: Radix-2 Fast Walsh–Hadamard Synthesis and Morgenstern vs. Valiant Dichotomy -/

namespace Cslib.Circuits.Linear

open Cslib.Circuits

/-- Single output butterfly gate at index `i : Fin (2 ^ (k + 1))`. -/
private def fwhtTopGate (K : Type*) [CommRing K] (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    Circuit (affineSignature K) (2 ^ k + 2 ^ k) 1 :=
  let j : Fin (2 ^ k) := ⟨i.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
  let sgn : K := if i.val < 2 ^ k then 1 else -1
  Circuit.oneGate ⟨2, ![1, sgn], 0⟩ ![Fin.castAdd (2 ^ k) j, Fin.natAdd (2 ^ k) j]

/-- Top butterfly stage of radix-2 Walsh–Hadamard on `2 ^ (k + 1)` wires from two `2 ^ k` halves. -/
private def fwhtTopStage (K : Type*) [CommRing K] (k : ℕ) :
    Circuit (affineSignature K) (2 ^ k + 2 ^ k) (2 ^ (k + 1)) :=
  Circuit.pi (fwhtTopGate K k)

/-- Explicit radix-2 Fast Walsh–Hadamard Transform circuit computing
`x ↦ (Matrix.sylvesterHadamard K k) *ᵥ x` over any commutative ring `K` using `k * 2 ^ k` binary
`{1, -1}` addition/subtraction gates in depth at most `k`. -/
def sylvesterHadamardCircuit (K : Type*) [CommRing K] :
    (k : ℕ) → Circuit (affineSignature K) (2 ^ k) (2 ^ k)
  | 0 => Circuit.id (affineSignature K) (2 ^ 0)
  | k + 1 =>
    let splitIn : Circuit (affineSignature K) (2 ^ (k + 1)) (2 ^ k + 2 ^ k) :=
      Circuit.wiring (affineSignature K) (finCongr (by ring : 2 ^ k + 2 ^ k = 2 ^ (k + 1)))
    (fwhtTopStage K k).comp
      (((sylvesterHadamardCircuit K k).parallel (sylvesterHadamardCircuit K k)).comp splitIn)

/-- `sylvesterHadamardCircuit K k` has exact gate count `k * 2 ^ k`. -/
@[simp] theorem size_sylvesterHadamardCircuit (K : Type*) [CommRing K] (k : ℕ) :
    (sylvesterHadamardCircuit K k).size = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have htop : (fwhtTopStage K k).size = 2 ^ (k + 1) := by
      simp [fwhtTopStage, fwhtTopGate]
    simp only [sylvesterHadamardCircuit, Circuit.size_comp, Circuit.size_parallel,
      Circuit.size_wiring, ih, htop]
    ring

/-- Every gate in `sylvesterHadamardCircuit K k` has arity `2` and weights in `{1, -1}`. -/
theorem arity_and_weights_sylvesterHadamardCircuit (K : Type*) [CommRing K] (k : ℕ)
    (gIdx : Fin (sylvesterHadamardCircuit K k).size) :
    (affineSignature K).Arity ((sylvesterHadamardCircuit K k).program.lines gIdx).op = 2 ∧
      ∀ a, (((sylvesterHadamardCircuit K k).program.lines gIdx).op.coeffs a = 1 ∨
        ((sylvesterHadamardCircuit K k).program.lines gIdx).op.coeffs a = -1) := by
  classical
  let badCost : (affineSignature K).Op → ℕ := fun op =>
    if op.arity = 2 ∧ ∀ a : Fin op.arity, (op.coeffs a = 1 ∨ op.coeffs a = -1) then
      0
    else 1
  have hzero_all : ∀ m, (sylvesterHadamardCircuit K m).program.cost badCost = 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [sylvesterHadamardCircuit]
      rw [Circuit.cost_program_comp, Circuit.cost_program_comp, Circuit.cost_program_wiring,
        zero_add, Circuit.cost_program_parallel, ih, add_zero, zero_add]
      unfold fwhtTopStage
      rw [Circuit.cost_program_pi]
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold fwhtTopGate
      rw [Circuit.cost_program_oneGate]
      dsimp only [badCost]
      rw [ite_eq_left]
      refine ⟨rfl, fun a => ?_⟩
      fin_cases a
      · simp
      · dsimp
        split_ifs <;> simp
  have hzero := hzero_all k
  rw [Program.cost_eq_sum, Finset.sum_eq_zero_iff] at hzero
  have hg := hzero gIdx (Finset.mem_univ gIdx)
  dsimp only [badCost] at hg
  by_contra hnot
  rw [ite_eq_right hnot] at hg
  exact one_ne_zero hg

/-- `sylvesterHadamardCircuit K k` has fan-in at most `2`. -/
theorem fanInAtMost_sylvesterHadamardCircuit (K : Type*) [CommRing K] (k : ℕ) :
    (sylvesterHadamardCircuit K k).FanInAtMost 2 :=
  Program.fanInAtMost_iff.mpr fun gIdx =>
    (arity_and_weights_sylvesterHadamardCircuit K k gIdx).1.le

/-- Every gate of `sylvesterHadamardCircuit K k` is multiary (`multiarySize = k * 2 ^ k`). -/
@[simp] theorem multiarySize_sylvesterHadamardCircuit (K : Type*) [CommRing K] (k : ℕ) :
    (sylvesterHadamardCircuit K k).multiarySize = k * 2 ^ k := by
  have huniv : (sylvesterHadamardCircuit K k).program.multiaryGates = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun gIdx =>
      Program.mem_multiaryGates.mpr (arity_and_weights_sylvesterHadamardCircuit K k gIdx).1.ge
  rw [Circuit.multiarySize, huniv, Finset.card_univ, Fintype.card_fin,
    size_sylvesterHadamardCircuit]

/-- `sylvesterHadamardCircuit K k` has depth at most `k`. -/
theorem depth_sylvesterHadamardCircuit_le (K : Type*) [CommRing K] (k : ℕ) :
    (sylvesterHadamardCircuit K k).depth ≤ k := by
  induction k with
  | zero => simp [sylvesterHadamardCircuit]
  | succ k ih =>
    circuit_bound [sylvesterHadamardCircuit, fwhtTopStage, fwhtTopGate, Circuit.parallel]

/-- Block relation for `sylvesterHadamard K (k + 1)` on lower (`u`) and upper (`2 ^ k + u`)
columns in terms of `j = i % 2 ^ k` and the top-bit sign `if i < 2 ^ k then 1 else -1`. -/
private theorem sylvesterHadamard_succ_blocks (K : Type*) [CommRing K] (k : ℕ)
    (i : Fin (2 ^ (k + 1))) (u : Fin (2 ^ k)) :
    let j : Fin (2 ^ k) := ⟨i.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
    let sgn : K := if i.val < 2 ^ k then 1 else -1
    Matrix.sylvesterHadamard K (k + 1) i ⟨u.val, by omega⟩ =
        Matrix.sylvesterHadamard K k j u ∧
      Matrix.sylvesterHadamard K (k + 1) i ⟨2 ^ k + u.val, by omega⟩ =
        sgn * Matrix.sylvesterHadamard K k j u := by
  intro j sgn
  have hi_lt : ∀ t < k, i.val.testBit t = j.val.testBit t := fun t htk => by
    simp [j, Nat.testBit_mod_two_pow, htk]
  have hu_k : u.val.testBit k = false := Nat.testBit_lt_two_pow u.isLt
  have hup_k : (2 ^ k + u.val).testBit k = true := by
    simpa [one_mul] using Nat.testBit_two_pow_mul_add 1 u.isLt k
  have hup_lt : ∀ t < k, (2 ^ k + u.val).testBit t = u.val.testBit t := fun t htk => by
    simpa [one_mul, htk] using Nat.testBit_two_pow_mul_add 1 u.isLt t
  have hi_k : i.val.testBit k = !decide (i.val < 2 ^ k) := by
    by_cases hi : i.val < 2 ^ k
    · simp [hi, Nat.testBit_lt_two_pow hi]
    · have hi' : i.val - 2 ^ k < 2 ^ k := by
        have hlt : i.val < 2 * 2 ^ k := i.isLt.trans_eq (by ring)
        omega
      have hdecomp : i.val = 2 ^ k * 1 + (i.val - 2 ^ k) := by omega
      rw [hdecomp, Nat.testBit_two_pow_mul_add 1 hi' k]
      simp
  constructor
  · simp only [Matrix.sylvesterHadamard_apply, Finset.prod_range_succ, hu_k, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, mul_one]
    exact Finset.prod_congr rfl fun t ht => by rw [hi_lt t (Finset.mem_range.mp ht)]
  · simp only [Matrix.sylvesterHadamard_apply, Finset.prod_range_succ, hup_k, Bool.and_true, hi_k]
    rw [mul_comm]
    congr 1
    · by_cases hi : i.val < 2 ^ k <;> simp [sgn, hi]
    · exact Finset.prod_congr rfl fun t ht => by
        rw [hi_lt t (Finset.mem_range.mp ht), hup_lt t (Finset.mem_range.mp ht)]

/-- `sylvesterHadamardCircuit K k` computes `x ↦ (Matrix.sylvesterHadamard K k) *ᵥ x` over every
commutative ring `K`. -/
theorem computes_sylvesterHadamardCircuit (K : Type*) [CommRing K] (k : ℕ) :
    (sylvesterHadamardCircuit K k).Computes (affineInterpretation K)
      ((Matrix.sylvesterHadamard K k) *ᵥ ·) := by
  induction k with
  | zero =>
    intro x
    ext i
    obtain rfl : i = 0 := Fin.ext (by omega)
    simp [sylvesterHadamardCircuit, Matrix.sylvesterHadamard_zero]
  | succ k ih =>
    intro x
    ext i
    have heq_pow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    let xTop : Fin (2 ^ k) → K := fun u => x ⟨u.val, by omega⟩
    let xBot : Fin (2 ^ k) → K := fun u => x ⟨2 ^ k + u.val, by omega⟩
    have hpar : (((sylvesterHadamardCircuit K k).parallel (sylvesterHadamardCircuit K k)).comp
        (Circuit.wiring (affineSignature K) (finCongr heq_pow))).eval (affineInterpretation K) x =
        Fin.append ((Matrix.sylvesterHadamard K k) *ᵥ xTop)
          ((Matrix.sylvesterHadamard K k) *ᵥ xBot) := by
      rw [Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_parallel, ih, ih]
      rfl
    have hrhs_split : ((Matrix.sylvesterHadamard K (k + 1)) *ᵥ x) i =
        (∑ u : Fin (2 ^ k), Matrix.sylvesterHadamard K (k + 1) i ⟨u.val, by omega⟩ * xTop u) +
          ∑ u : Fin (2 ^ k),
            Matrix.sylvesterHadamard K (k + 1) i ⟨2 ^ k + u.val, by omega⟩ * xBot u := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp (finCongr heq_pow)
        (fun j => Matrix.sylvesterHadamard K (k + 1) i j * x j), Fin.sum_univ_add]
      rfl
    simp only [sylvesterHadamardCircuit, Circuit.eval_comp, hpar, fwhtTopStage, fwhtTopGate,
      Circuit.eval_pi, Circuit.eval_oneGate, affineInterpretation_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, add_zero, Fin.append_left,
      Fin.append_right]
    rw [hrhs_split]
    congr 1
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun u _ => by rw [(sylvesterHadamard_succ_blocks K k i u).1]
    · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [(sylvesterHadamard_succ_blocks K k i u).2, mul_assoc]

/-- **Walsh–Hadamard Morgenstern vs. Valiant-Rigidity Dichotomy:**
1. *Arbitrary-depth bounded-coefficient lower bound (Morgenstern):* over `ℝ` or `ℂ` (`[RCLike K]`),
   every fan-in-2 affine circuit with unit-bounded gate weights `‖a_i‖ ≤ 1` computing
   `(sylvesterHadamard K k) *ᵥ ·` uses at least `k * 2 ^ (k - 1)` multiary gates
   (`k * 2 ^ k ≤ 2 * c.multiarySize`), regardless of depth.
2. *Matching log-depth synthesis (FWHT):* `sylvesterHadamardCircuit K k` computes
   `(sylvesterHadamard K k) *ᵥ ·` in depth `≤ k` and exact size `k * 2 ^ k` using `{1, -1}` binary
   gates.
3. *All-field failure of Valiant's rigidity barrier (Alman–Williams):* over every field `F`
   (any characteristic) and for all `0 < k₀, e₀`, eventually for all `k`, `sylvesterHadamard F k`
   violates Valiant's log-depth rigidity premise
   `2 ^ k * 2 ^ (Nat.log 2 (2 ^ k) / k₀) < (sylvesterHadamard F k).rigidity (2 ^ k / e₀)`. -/
theorem sylvesterHadamard_morgenstern_vs_valiant_rigidity
    (K : Type*) [RCLike K] (F : Type*) [Field F] {k₀ e₀ : ℕ} (hk₀ : 0 < k₀) (he₀ : 0 < e₀) :
    (∀ (k : ℕ) (c : Circuit (affineSignature K) (2 ^ k) (2 ^ k)),
      c.Computes (affineInterpretation K) ((Matrix.sylvesterHadamard K k) *ᵥ ·) →
      c.FanInAtMost 2 →
      (∀ gIdx a, ‖(c.program.lines gIdx).op.coeffs a‖ ≤ 1) →
      k * 2 ^ k ≤ 2 * c.multiarySize) ∧
    (∀ k : ℕ, ∃ c : Circuit (affineSignature K) (2 ^ k) (2 ^ k),
      c.Computes (affineInterpretation K) ((Matrix.sylvesterHadamard K k) *ᵥ ·) ∧
      c.FanInAtMost 2 ∧ c.depth ≤ k ∧ c.size = k * 2 ^ k ∧
      ∀ gIdx a, ‖(c.program.lines gIdx).op.coeffs a‖ ≤ 1) ∧
    (∀ᶠ k : ℕ in atTop,
      (Matrix.sylvesterHadamard F k).rigidity (2 ^ k / e₀) <
        2 ^ k * 2 ^ (Nat.log 2 (2 ^ k) / k₀)) := by
  refine ⟨fun k c hc hfan hw =>
      hc.mul_two_pow_le_multiarySize_sylvesterHadamard_of_norm_le_one hfan hw,
    fun k => ⟨sylvesterHadamardCircuit K k, computes_sylvesterHadamardCircuit K k,
      fanInAtMost_sylvesterHadamardCircuit K k, depth_sylvesterHadamardCircuit_le K k,
      size_sylvesterHadamardCircuit K k, fun gIdx a => ?_⟩,
    ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_div_lt F hk₀ he₀⟩
  rcases (arity_and_weights_sylvesterHadamardCircuit K k gIdx).2 a with h | h <;> simp [h]

end Cslib.Circuits.Linear
