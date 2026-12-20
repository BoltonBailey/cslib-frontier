/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.CircuitLowerBound -- shake: keep
public import CslibFrontier.Computability.Circuit.Arithmetic.IMMProjections
public import CslibFrontier.Computability.Circuit.Arithmetic.SemanticSetMultilinear
public import CslibFrontier.Computability.Circuit.Arithmetic.SqrtDepthLowerBound
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# All-field constant-depth and growing-depth arithmetic lower bounds

This module extends the constant-depth lower bounds of
`CslibFrontier.Computability.Circuit.Arithmetic.CircuitLowerBound` (which prove the
Limaye–Srinivasan–Tavenas / Forbes lower bound [LimayeSrinivasanTavenas2021], [Forbes2024] for
simple circuits at fixed product-depth `Δ` and at the single degree `d = ⌊log₂ ⌊log₂ n⌋⌋`) to
arbitrary fields `K` of every characteristic `p ≥ 0` (including `p = 2` and odd primes):

1. **Unrestricted multigraph circuits (`SPCircuit.wireCount`)**: measuring circuit size by total
   wire count `C.wireCount = ∑ k, (C.program.lines k).op.arity` removes the `SPCircuit.IsSimple`
   hypothesis from unfolding (`SPCircuit.nodeCount_toSPFormula_le_wireCount`) and yields
   explicit, sharp `√d`, semantic set-multilinear, and superpolynomial lower bounds for arbitrary
   unbounded fan-in circuits with parallel wires.
2. **Quantitative growing-depth lower bounds**: explicit `n ^ (d ^ (1 / (4 ^ Δ - 1)) / O(Δ))`
   bounds (`SPFormula.rpow_le_nodeCount_of_imm_growing_depth`,
   `SPCircuit.rpow_le_of_imm_growing_depth`, `SPCircuit.rpow_le_wireCount_of_imm_growing_depth`)
   and sharp `n ^ (√d / O(1))` bounds at `Δ = 1`
   (`SPFormula.rpow_sqrt_le_nodeCount_of_imm`, `SPCircuit.rpow_sqrt_le_of_imm`,
   `SPCircuit.rpow_sqrt_le_wireCount_of_imm`) over every field `K`.
3. **Field-uniform superpolynomial lower bounds across the full degree range and unbounded growing
   product-depth (`growingDepth`)**: thresholds `n₀` independent of the field `K` and its
   characteristic, for:
   * arbitrary `ω(1) ≤ d(n) ≤ poly(n)` (`IMM_{n, d(n)}`), via `0/1` identity-matrix truncation
     (`isProjection_imm_of_le`);
   * canonical square iterated matrix multiplication `IMM_{n, n}`, at both fixed `Δ` and unbounded
     growing depth `growingDepth n → ∞`;
   * canonical determinant family `detFamily K` (`DET_m`, which lies in `VP K` over every field by
     `detFamily_mem_VP`, thus separating constant-depth and `growingDepth`-depth `SPCircuit` from
     `VP` over every field of every characteristic `p ≥ 0`);
   * canonical permanent family `permFamily K` (`PERM_m`) over every field of every characteristic
     (including `p = 2`).
4. **Non-vacuity**: every generic `m × m` determinant and permanent is computed by a simple
   `SPCircuit` of product-depth at most `1` (`SPCircuit.exists_isSimple_det`,
   `SPCircuit.exists_isSimple_perm`).

## Main definitions

* `Cslib.Circuits.Arithmetic.growingDepth`: explicit unbounded product-depth schedule
  `⌊log₄ ⌊log₂ ⌊log₂ ⌊log₂ ⌊log₂ n⌋⌋⌋⌋⌋` tending to infinity.

## Main results

* `Cslib.Circuits.Arithmetic.SPCircuit.nodeCount_toSPFormula_le_wireCount`: unrestricted unfolding
  bound without `SPCircuit.IsSimple`.
* `Cslib.Circuits.Arithmetic.SPFormula.rpow_le_nodeCount_of_imm_growing_depth`,
  `Cslib.Circuits.Arithmetic.SPCircuit.rpow_le_of_imm_growing_depth`,
  `Cslib.Circuits.Arithmetic.SPCircuit.rpow_le_wireCount_of_imm_growing_depth`: quantitative
  `n ^ (d ^ (1 / (4 ^ Δ - 1)) / O(Δ))` lower bounds over any field.
* `Cslib.Circuits.Arithmetic.SPFormula.exists_forall_pow_lt_nodeCount_of_imm_of_tendsto`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_size_of_imm_of_tendsto`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_wireCount_of_imm_of_tendsto`:
  field-uniform superpolynomial lower bounds for `ω(1) ≤ d(n) ≤ poly(n)`.
* `Cslib.Circuits.Arithmetic.SPFormula.exists_forall_pow_lt_nodeCount_of_imm_square_growing_depth`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_size_of_imm_square_growing_depth`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_wireCount_of_imm_square_growing_depth`:
  field-uniform unbounded growing-depth lower bounds for canonical square `IMM_{n,n}`.
* `Cslib.Circuits.Arithmetic.SPFormula.exists_forall_pow_lt_nodeCount_of_detFamily`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_size_of_detFamily`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_wireCount_of_detFamily`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_size_of_detFamily_growing_depth`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_wireCount_of_detFamily_growing_depth`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_size_of_permFamily`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_wireCount_of_permFamily`,
  `Cslib.Circuits.Arithmetic.SPCircuit.exists_forall_pow_lt_wireCount_of_permFamily_growing_depth`:
  field-uniform superpolynomial lower bounds for canonical determinant and permanent families
  across all characteristics `p ≥ 0`.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021]
* [M. A. Forbes, *Low-depth algebraic circuit lower bounds over any field*][Forbes2024]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Filter

universe u

/-! ### Unrestricted multigraph circuits (`SPCircuit.wireCount`) -/

namespace SPCircuit

variable {K : Type u} {N : ℕ}

/-- **Unrestricted unfolding bound without `SPCircuit.IsSimple`**: any circuit with `C.wireCount`
total wires, `C.size` gates, `N` inputs, and product-depth `Δ` unfolds into a formula of at most
`(C.wireCount + C.size + N + 1) ^ (2 * Δ + 1)` nodes. -/
theorem nodeCount_toSPFormula_le_wireCount [Semiring K] (C : SPCircuit K N) :
    C.toSPFormula.nodeCount ≤ (C.wireCount + C.size + N + 1) ^ (2 * C.productDepth + 1) := by
  classical
  set p := C.program
  set S : Finset (SPFormula K N) := Finset.univ.image p.wireFormula
  have hS : ∀ op args, Formula.gate op args ∈ S → ∀ j, args j ∈ S := by
    intro op args h j
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h
    obtain ⟨w', hw'⟩ := p.exists_wireFormula_eq_of_eq_gate hw j
    exact Finset.mem_image.mpr ⟨w', Finset.mem_univ _, hw'⟩
  have hB : S.card ≤ C.wireCount + C.size + N := by
    have hcard : S.card ≤ N + C.size := by
      simpa only [Finset.card_univ, Wire.card] using
        Finset.card_image_le (s := Finset.univ) (f := p.wireFormula)
    omega
  have hmul : ∀ m args, Formula.gate (SigmaPiOp.mul m) args ∈ S →
      m ≤ C.wireCount + C.size + N := by
    intro m args h
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h
    cases w with
    | input i => cases hw
    | gate k =>
      rw [Program.wireFormula_gate, p.gateFormula_eq_gate] at hw
      have hle : (p.lines k).op.arity ≤ C.wireCount :=
        Finset.single_le_sum (f := fun j : Fin C.size => (p.lines j).op.arity)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      rw [(Formula.gate.inj hw).1] at hle
      exact hle.trans (by omega)
  have hF : C.toFormula 0 ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine (SPFormula.nodeCount_flatten_le hS hB hmul hF).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)
  have := C.depthWith_toFormula_le 0 SigmaPiOp.mulCost
  unfold SPFormula.productDepth productDepth
  omega

private theorem nodeCount_toSPFormula_le_wireCount_pow [Semiring K] {Δ : ℕ}
    {C : SPCircuit K N} (hCΔ : C.productDepth ≤ Δ) :
    C.toSPFormula.nodeCount ≤ (C.wireCount + C.size + N + 1) ^ (2 * Δ + 1) :=
  (nodeCount_toSPFormula_le_wireCount C).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

/-- **Unrestricted multigraph explicit lower bound for `IMM_{n,d}` over any field** (no
`SPCircuit.IsSimple` hypothesis; [LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem two_rpow_le_of_imm_wireCount [Field K] {n d : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ} (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n)
    (hΔ : 1 ≤ Δ) {C : SPCircuit K N} (hCΔ : C.productDepth ≤ Δ)
    (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (SPFormula.two_rpow_le_of_imm e hk hn hΔ
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    (nodeCount_toSPFormula_le_wireCount_pow hCΔ)

/-- **Unrestricted multigraph sharp `√d` lower bound at product-depth `1` (`ΣΠΣ`) over any field**
(no `SPCircuit.IsSimple` hypothesis; [LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem two_rpow_sqrt_le_of_imm_wireCount [Field K] {n d : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ} (hk : 4 * Nat.sqrt d ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K N} (hCΔ : C.productDepth ≤ 1)
    (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤
      SPFormula.smCost d * (C.wireCount + C.size + N + 1 : ℕ) ^ 3 := by
  refine (SPFormula.two_rpow_sqrt_le_of_imm e hk hn
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d)
    (nodeCount_toSPFormula_le_wireCount_pow hCΔ)

/-- **Unrestricted multigraph lower bound for semantically set-multilinear circuits over any
field** (no `SPCircuit.IsSimple` hypothesis; [LimayeSrinivasanTavenas2021]). -/
theorem IsSemSetMultilinear.two_rpow_le_of_imm_wireCount [Field K] {n d : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) {k Δ : ℕ} (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n)
    (hΔ : 1 ≤ Δ) {C : SPCircuit K N} (hCsm : C.IsSemSetMultilinear (fun v => (e v).1))
    (hCΔ : C.productDepth ≤ Δ) (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (2 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (hCsm.toSPFormula.two_rpow_le_nodeCount_of_imm e hk hn hΔ
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP])).trans ?_
  exact_mod_cast nodeCount_toSPFormula_le_wireCount_pow hCΔ

/-- **Unrestricted multigraph sharp `√d` lower bound for semantically set-multilinear circuits of
product-depth at most `2` over any field** (no `SPCircuit.IsSimple` hypothesis;
[LimayeSrinivasanTavenas2021]). -/
theorem IsSemSetMultilinear.two_rpow_sqrt_le_of_imm_wireCount [Field K] {n d : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ} (hk : 4 * Nat.sqrt d ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K N} (hCsm : C.IsSemSetMultilinear (fun v => (e v).1))
    (hCΔ : C.productDepth ≤ 2) (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤
      (C.wireCount + C.size + N + 1 : ℕ) ^ 5 := by
  refine (hCsm.toSPFormula.two_rpow_sqrt_le_nodeCount_of_imm e hk hn
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP])).trans ?_
  exact_mod_cast nodeCount_toSPFormula_le_wireCount_pow hCΔ

end SPCircuit

/-! ### Quantitative growing-depth and sharp `√d` bounds in `n ^ (·)` form -/

section Quantitative

/-- Extract `(n : ℝ) ^ a ≤ B` from `n < 2 ^ (k + 1)` and
`2 ^ (k * (2 * a + b)) ≤ 2 ^ (k * b) * B` for `0 ≤ a`. -/
theorem rpow_le_of_two_rpow_mul {n k : ℕ} {a b B : ℝ}
    (hnk : n < 2 ^ (k + 1)) (ha : 0 ≤ a)
    (hB : (2 : ℝ) ^ ((k : ℝ) * (2 * a + b)) ≤ (2 : ℝ) ^ ((k : ℝ) * b) * B) :
    (n : ℝ) ^ a ≤ B := by
  have hnat : n ≤ 2 ^ (2 * k) := by
    cases k with
    | zero => omega
    | succ k => exact hnk.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have h1 : (n : ℝ) ^ a ≤ (2 : ℝ) ^ ((k : ℝ) * (2 * a)) := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((2 * k : ℕ) : ℝ) :=
      (Real.rpow_natCast 2 _).symm ▸ (by exact_mod_cast hnat)
    refine (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le ha).trans_eq ?_
    rw [← Real.rpow_mul zero_le_two, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  refine h1.trans (le_of_mul_le_mul_left (le_trans ?_ hB) (by positivity))
  rw [← Real.rpow_add two_pos]
  exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by ring))

/-- Extract `(n : ℝ) ^ (a / e) ≤ B` from `(n : ℝ) ^ a ≤ B ^ e` for `e ≠ 0` and `0 ≤ B`. -/
private theorem rpow_div_le_of_rpow_le_pow {n e : ℕ} {a B : ℝ}
    (he : e ≠ 0) (hB0 : 0 ≤ B) (h : (n : ℝ) ^ a ≤ B ^ e) :
    (n : ℝ) ^ (a / (e : ℝ)) ≤ B := by
  refine le_of_pow_le_pow_left₀ he hB0 ?_
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    div_mul_cancel₀ a (Nat.cast_ne_zero.mpr he)]

/-- Combine a formula lower bound `n ^ (a / c) ≤ node` with an unfolding bound
`node ≤ B ^ (2 * Δ + 1)` to get `n ^ (a / (c * (2 * Δ + 1))) ≤ B`. -/
theorem rpow_div_mul_le_of_unfold {n B Δ c node : ℕ} {a : ℝ}
    (hF : (n : ℝ) ^ (a / (c : ℝ)) ≤ node) (hnode : node ≤ B ^ (2 * Δ + 1)) :
    (n : ℝ) ^ (a / ((c : ℝ) * (2 * Δ + 1 : ℕ))) ≤ (B : ℝ) := by
  simpa only [div_div] using rpow_div_le_of_rpow_le_pow (Nat.succ_ne_zero _)
    (Nat.cast_nonneg _) (hF.trans (by exact_mod_cast hnode))

/-- **Quantitative growing-depth lower bound for formulas computing `IMM_{n,d}` over any field**
(`n ^ (d ^ (1 / (4 ^ Δ - 1)) / 80)`; [LimayeSrinivasanTavenas2021], [Forbes2024]): valid over every
field `K` of every characteristic `p ≥ 0`. -/
theorem SPFormula.rpow_le_nodeCount_of_imm_growing_depth {K : Type*} [Field K] {n d N k Δ : ℕ}
    [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ) (hk : 10 * d ≤ k)
    (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hR40 : (40 : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)))
    (hsm : (SPFormula.smCost d ^ Δ : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80)))
    {F : SPFormula K N} (hFΔ : F.productDepth ≤ Δ) (hFP : rename e F.polynomial = imm K n d) :
    (n : ℝ) ^ ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80) ≤ F.nodeCount := by
  set R : ℝ := (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ))
  have h1 := SPFormula.two_rpow_le_of_imm e hk h2k hΔ hFΔ hFP
  have h2 : (2 : ℝ) ^ ((k : ℝ) * (2 * (R / 80) + R / 80)) ≤
      (2 : ℝ) ^ ((k : ℝ) * (R / 20 - 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  exact rpow_le_of_two_rpow_mul hnk (by linarith)
    (h2.trans (h1.trans (mul_le_mul_of_nonneg_right hsm (by positivity))))

/-- **Quantitative growing-depth lower bound for simple circuits computing `IMM_{n,d}` over any
field** (`n ^ (d ^ (1 / (4 ^ Δ - 1)) / (80 * (2 * Δ + 1)))`; [LimayeSrinivasanTavenas2021],
[Forbes2024]). -/
theorem SPCircuit.rpow_le_of_imm_growing_depth {K : Type u} [Field K] {n d N k Δ : ℕ}
    [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ) (hk : 10 * d ≤ k)
    (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hR40 : (40 : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)))
    (hsm : (SPFormula.smCost d ^ Δ : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80)))
    {C : SPCircuit K N} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ)
    (hCP : rename e C.polynomial = imm K n d) :
    (n : ℝ) ^ ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (80 * (2 * Δ + 1 : ℕ))) ≤
      (C.size + N + 1 : ℕ) :=
  rpow_div_mul_le_of_unfold (c := 80)
    (SPFormula.rpow_le_nodeCount_of_imm_growing_depth e hΔ hk h2k hnk hR40 hsm
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP]))
    ((nodeCount_toSPFormula_le hC).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **Quantitative growing-depth lower bound for unrestricted multigraph circuits computing
`IMM_{n,d}` over any field** (no `SPCircuit.IsSimple` hypothesis; [LimayeSrinivasanTavenas2021],
[Forbes2024]). -/
theorem SPCircuit.rpow_le_wireCount_of_imm_growing_depth {K : Type u} [Field K] {n d N k Δ : ℕ}
    [NeZero n] (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ) (hk : 10 * d ≤ k)
    (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hR40 : (40 : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)))
    (hsm : (SPFormula.smCost d ^ Δ : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80)))
    {C : SPCircuit K N} (hCΔ : C.productDepth ≤ Δ) (hCP : rename e C.polynomial = imm K n d) :
    (n : ℝ) ^ ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (80 * (2 * Δ + 1 : ℕ))) ≤
      (C.wireCount + C.size + N + 1 : ℕ) :=
  rpow_div_mul_le_of_unfold (c := 80)
    (SPFormula.rpow_le_nodeCount_of_imm_growing_depth e hΔ hk h2k hnk hR40 hsm
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP]))
    (nodeCount_toSPFormula_le_wireCount_pow hCΔ)

/-- **Sharp `n ^ (√d / 96)` lower bound for product-depth-one (`ΣΠΣ`) formulas over any field**
([LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPFormula.rpow_sqrt_le_nodeCount_of_imm {K : Type*} [Field K] {n d N k : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hk : 4 * Nat.sqrt d ≤ k)
    (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1)) (hsq : (48 : ℝ) ≤ √(d : ℝ))
    (hsm : (SPFormula.smCost d : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 96)))
    {F : SPFormula K N} (hFΔ : F.productDepth ≤ 1) (hFP : rename e F.polynomial = imm K n d) :
    (n : ℝ) ^ (√(d : ℝ) / 96) ≤ F.nodeCount := by
  have h1 := SPFormula.two_rpow_sqrt_le_of_imm e hk h2k hFΔ hFP
  have h2 : (2 : ℝ) ^ ((k : ℝ) * (2 * (√(d : ℝ) / 96) + √(d : ℝ) / 96)) ≤
      (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  exact rpow_le_of_two_rpow_mul hnk (by linarith)
    (h2.trans (h1.trans (mul_le_mul_of_nonneg_right hsm (by positivity))))

/-- **Sharp `n ^ (√d / 288)` lower bound for product-depth-one (`ΣΠΣ`) simple circuits over any
field** ([LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.rpow_sqrt_le_of_imm {K : Type u} [Field K] {n d N k : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hk : 4 * Nat.sqrt d ≤ k)
    (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1)) (hsq : (48 : ℝ) ≤ √(d : ℝ))
    (hsm : (SPFormula.smCost d : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 96)))
    {C : SPCircuit K N} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ 1)
    (hCP : rename e C.polynomial = imm K n d) :
    (n : ℝ) ^ (√(d : ℝ) / 288) ≤ (C.size + N + 1 : ℕ) := by
  have h := rpow_div_mul_le_of_unfold (c := 96) (Δ := 1)
    (SPFormula.rpow_sqrt_le_nodeCount_of_imm e hk h2k hnk hsq hsm
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP]))
    ((nodeCount_toSPFormula_le hC).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  convert h using 2
  norm_num

/-- **Sharp `n ^ (√d / 288)` lower bound for unrestricted product-depth-one (`ΣΠΣ`) circuits over
any field** (no `SPCircuit.IsSimple` hypothesis; [LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.rpow_sqrt_le_wireCount_of_imm {K : Type u} [Field K] {n d N k : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hk : 4 * Nat.sqrt d ≤ k)
    (h2k : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1)) (hsq : (48 : ℝ) ≤ √(d : ℝ))
    (hsm : (SPFormula.smCost d : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 96)))
    {C : SPCircuit K N} (hCΔ : C.productDepth ≤ 1) (hCP : rename e C.polynomial = imm K n d) :
    (n : ℝ) ^ (√(d : ℝ) / 288) ≤ (C.wireCount + C.size + N + 1 : ℕ) := by
  have h := rpow_div_mul_le_of_unfold (c := 96) (Δ := 1)
    (SPFormula.rpow_sqrt_le_nodeCount_of_imm e hk h2k hnk hsq hsm
      ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP]))
    (nodeCount_toSPFormula_le_wireCount_pow hCΔ)
  convert h using 2
  norm_num

end Quantitative

/-! ### Field-uniform arithmetic helpers and unbounded growing depth -/

section GrowingDepth

/-- An explicit unbounded product-depth schedule growing to infinity, slow enough that all-field
arithmetic lower bounds remain superpolynomial at product-depth `growingDepth n`. -/
@[expose] def growingDepth (n : ℕ) : ℕ :=
  Nat.log 4 (Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 n))))

/-- `growingDepth n → ∞` as `n → ∞`. -/
theorem tendsto_growingDepth : Tendsto growingDepth atTop atTop :=
  (Nat.tendsto_log_atTop (by norm_num)).comp
    ((Nat.tendsto_log_atTop one_lt_two).comp
      ((Nat.tendsto_log_atTop one_lt_two).comp
        ((Nat.tendsto_log_atTop one_lt_two).comp (Nat.tendsto_log_atTop one_lt_two))))

/-- Shared unfolding step: `n ^ ((c + k + 2) * (2 * Δ + 1)) < node` and
`node ≤ (B + N + 1) ^ (2 * δ + 1)` with `2 ≤ n`, `N ≤ n ^ k`, and `δ ≤ Δ` yield `n ^ c < B`. -/
theorem pow_lt_of_unfold_le {B N n c k δ Δ node : ℕ} (hn2 : 2 ≤ n) (hN : N ≤ n ^ k)
    (hδ : δ ≤ Δ) (hnode : node ≤ (B + N + 1) ^ (2 * δ + 1))
    (hlt : n ^ ((c + k + 2) * (2 * Δ + 1)) < node) : n ^ c < B := by
  by_contra! hB
  have hbase : B + N + 1 ≤ n ^ (c + k + 2) := by
    have : 1 ≤ n ^ (c + k) := Nat.one_le_pow _ _ (by omega)
    have : n ^ c ≤ n ^ (c + k) := Nat.pow_le_pow_right (by omega) (by omega)
    have : n ^ k ≤ n ^ (c + k) := Nat.pow_le_pow_right (by omega) (by omega)
    calc B + N + 1 ≤ 3 * n ^ (c + k) := by omega
      _ ≤ n ^ 2 * n ^ (c + k) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = n ^ (c + k + 2) := by rw [← pow_add, Nat.add_comm]
  have hmono : (B + N + 1) ^ (2 * δ + 1) ≤ n ^ ((c + k + 2) * (2 * Δ + 1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega))
  exact absurd (hnode.trans hmono) (not_le_of_gt hlt)

/-- Pure arithmetic step turning a quantitative `rpow` lower bound
`n ^ (d ^ (1 / (4 ^ Δ - 1)) / 80) ≤ node` into the strict polynomial lower bound
`n ^ c < node`. -/
theorem pow_lt_of_rpow_imm_growing_depth {n d Δ c L node : ℕ}
    (hΔ : 1 ≤ Δ) (h2L : 2 ^ L ≤ n)
    (hdq : (80 * (c + 1)) ^ (4 ^ Δ - 1) ≤ d) (hdpow : (4 * Δ + 10) * (d + 1) ^ 2 ≤ L)
    (hnode : 10 * d ≤ L → (40 : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) →
      (SPFormula.smCost d ^ Δ : ℝ) ≤
        (2 : ℝ) ^ ((L : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80)) →
      (n : ℝ) ^ ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 80) ≤ node) :
    n ^ c < node := by
  have hn2 : 2 ≤ n :=
    ((by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by nlinarith))).trans h2L
  have hdL : 10 * d ≤ L := by nlinarith
  have hsm_nat : SPFormula.smCost d ^ Δ ≤ 2 ^ L := by
    refine (Nat.pow_le_pow_left (SPFormula.smCost_le_two_pow Nat.lt_two_pow_self) Δ).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    have h4 : (2 * d + 1) * (d + 1) + 2 ≤ 4 * (d + 1) ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_right Δ h4).trans ((by nlinarith : 4 * (d + 1) ^ 2 * Δ ≤ _).trans hdpow)
  set q := 4 ^ Δ - 1 with hqdef
  have hq : q ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by decide))
  have hqR : (4 ^ Δ - 1 : ℝ) = (q : ℝ) := by
    rw [hqdef, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast
    ring
  set R : ℝ := (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ))
  have hR_ge : (80 * (c + 1 : ℕ) : ℝ) ≤ R := by
    change (80 * (c + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ))
    rw [hqR, one_div,
      ← Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 80 * (c + 1 : ℕ)) hq]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdq) (by positivity)
  have hc1_le : ((c + 1 : ℕ) : ℝ) ≤ R / 80 := by
    have : (80 : ℝ) * ((c + 1 : ℕ) : ℝ) ≤ R := by simpa only [Nat.cast_mul] using hR_ge
    linarith
  have hc1 : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos c
  have hsmR : (SPFormula.smCost d ^ Δ : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * (R / 80)) := by
    have h1 : (SPFormula.smCost d ^ Δ : ℝ) ≤ (2 : ℝ) ^ (L : ℝ) :=
      (Real.rpow_natCast 2 L).symm ▸ (by exact_mod_cast hsm_nat)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by nlinarith [Nat.cast_nonneg (α := ℝ) L]))
  have hbound := hnode hdL (by linarith) hsmR
  have hpow_le : ((n ^ (c + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (R / 80) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hc1_le
  exact Nat.cast_lt.mp ((Nat.cast_lt.mpr
    (Nat.pow_lt_pow_right (by omega : 1 < n) (Nat.lt_succ_self c))).trans_le
      (hpow_le.trans hbound))

/-- Tower threshold for `growingDepth`: for every linear depth multiplier `a : ℕ`, there exists
`m₀ : ℕ` such that for all `m ≥ m₀`, setting `L = Nat.log 2 m`, `d = Nat.log 2 L`,
`n = m / d`, and `Δ = growingDepth m`, all arithmetic side conditions for the growing-depth
`IMM`, `det`, and `perm` lower bounds hold simultaneously. -/
theorem exists_growingDepth_tower_bounds (a : ℕ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      let L := Nat.log 2 m
      let d := Nat.log 2 L
      let n := m / d
      let Δ := growingDepth m
      2 ≤ m ∧ 1 ≤ Δ ∧ 1 ≤ d ∧ 1 ≤ n ∧ (d - 1) * n + 1 ≤ m ∧
        2 ^ (L / 2) ≤ n ∧ m < n ^ 3 ∧ 2 * ((4 * Δ + 10) * (d + 1) ^ 2) ≤ L ∧
        (80 * (a * (2 * Δ + 1) + 1)) ^ (4 ^ Δ - 1) ≤ d := by
  set K₀ := max 4 (160 * a + 81)
  refine ⟨2 ^ 2 ^ 2 ^ 2 ^ K₀, fun m hm => ?_⟩
  have hL : 2 ^ 2 ^ 2 ^ K₀ ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two hm
  have hd : 2 ^ 2 ^ K₀ ≤ Nat.log 2 (Nat.log 2 m) := Nat.le_log_of_pow_le one_lt_two hL
  have hM : 2 ^ K₀ ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 m)) := Nat.le_log_of_pow_le one_lt_two hd
  have hK : K₀ ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 m))) :=
    Nat.le_log_of_pow_le one_lt_two hM
  set L := Nat.log 2 m
  set d := Nat.log 2 L
  set M := Nat.log 2 d
  set Kv := Nat.log 2 M
  set Δ := growingDepth m
  have hK4 : 4 ≤ Kv := (le_max_left 4 _).trans hK
  have hΔ1 : 1 ≤ Δ := Nat.le_log_of_pow_le (by decide) (by simpa only [pow_one] using hK4)
  have h4Δ : 4 ^ Δ ≤ Kv := Nat.pow_log_le_self 4 (Nat.ne_of_gt (by omega : 0 < Kv))
  have h2K : 2 ^ Kv ≤ M := Nat.pow_log_le_self 2 ((Nat.two_pow_pos _).trans_le hM).ne'
  have h2M : 2 ^ M ≤ d := Nat.pow_log_le_self 2 ((Nat.two_pow_pos _).trans_le hd).ne'
  have h2d : 2 ^ d ≤ L := Nat.pow_log_le_self 2 ((Nat.two_pow_pos _).trans_le hL).ne'
  have hd64 : 64 ≤ d := by
    have h16 : 16 ≤ 2 ^ K₀ :=
      (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (le_max_left 4 _))
    exact ((by decide : 64 ≤ 2 ^ 16).trans (Nat.pow_le_pow_right two_pos h16)).trans hd
  have hL4 : 4 ≤ L := ((by decide : 4 ≤ 2 ^ 64).trans (Nat.pow_le_pow_right two_pos hd64)).trans h2d
  have hm2 : 2 ≤ m :=
    ((by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos Nat.one_le_two_pow)).trans hm
  have h2half : 2 ^ (L / 2) ≤ m / d := by
    have hd_le : d ≤ 2 ^ (L / 2) :=
      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega)
        ((by omega : L ≤ 2 * (L / 2 + 1)).trans_lt (Nat.two_mul_lt_two_pow (by omega))))).trans
        Nat.lt_two_pow_self.le
    exact (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_le_mul_left _ hd_le).trans
      (((pow_add 2 _ _).symm.trans_le (Nat.pow_le_pow_right two_pos (by omega))).trans
        (Nat.pow_log_le_self 2 (by omega))))
  have hn1 : 1 ≤ m / d := Nat.one_le_two_pow.trans h2half
  have hsz : (d - 1) * (m / d) + 1 ≤ m := by
    have hmul : d * (m / d) ≤ m := Nat.mul_div_le m d
    have hsub : (d - 1 + 1) * (m / d) = d * (m / d) := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith
  have hm_lt : m < (m / d) ^ 3 :=
    (Nat.lt_pow_succ_log_self one_lt_two m).trans_le
      (((Nat.pow_le_pow_right two_pos (by omega : L + 1 ≤ 3 * (L / 2))).trans_eq
        (pow_mul' 2 3 (L / 2))).trans (Nat.pow_le_pow_left h2half 3))
  have hquad : 2 * ((4 * Δ + 10) * (d + 1) ^ 2) ≤ L := by
    have hΔd : Δ ≤ d :=
      (Nat.log_le_self 4 _).trans ((Nat.log_le_self 2 _).trans (Nat.log_le_self 2 _))
    have h1 : 2 * (4 * Δ + 10) * (d + 1) ^ 2 ≤ (9 * d) * (2 * d ^ 2) :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    have h2 : 18 * d ^ 3 ≤ d ^ 4 := (Nat.mul_le_mul_right _ (by omega : 18 ≤ d)).trans_eq
      (pow_succ' d 3).symm
    exact (by linarith : 2 * ((4 * Δ + 10) * (d + 1) ^ 2) ≤ d ^ 4).trans
      ((Nat.pow_le_two_pow (D := 4) (by decide) (by omega)).trans h2d)
  have hA : 80 * (a * (2 * Δ + 1) + 1) ≤ 2 ^ Kv := by
    have hK_ge : 160 * a + 81 ≤ Kv := (le_max_right 4 _).trans hK
    have hΔK : Δ ≤ Kv := Nat.log_le_self 4 Kv
    exact (by nlinarith : 80 * (a * (2 * Δ + 1) + 1) ≤ Kv ^ 2).trans (Nat.sq_le_two_pow hK4)
  exact ⟨hm2, hΔ1, by omega, hn1, hsz, h2half, hm_lt, hquad,
    ((Nat.pow_le_pow_left hA _).trans
      ((Nat.pow_le_pow_right Nat.one_le_two_pow (by omega : 4 ^ Δ - 1 ≤ Kv)).trans_eq
        (by rw [← pow_mul, sq]))).trans
      ((Nat.pow_le_pow_right two_pos ((Nat.sq_le_two_pow hK4).trans h2K)).trans h2M)⟩

end GrowingDepth

/-! ### Field-uniform superpolynomial bounds for `IMM`: full degree range & growing depth -/

section IMMUniform

/-- **Field-uniform superpolynomial lower bound for constant-depth formulas computing
`IMM_{n, d(n)}`** for any `d(n) → ∞` (via `0/1` truncation `isProjection_imm_of_le`;
[LimayeSrinivasanTavenas2021], [Forbes2024]): the threshold `n₀` depends only on `(d, Δ, c)`,
independent of the field `K` and its characteristic `p ≥ 0`. -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N → Fin (d n) × Fin n × Fin n) (F : SPFormula K N),
      F.productDepth ≤ Δ → rename e F.polynomial = imm K n (d n) → n ^ c < F.nodeCount := by
  set Δ' := max Δ 1
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    ((eventually_ge_atTop ((80 * (c + 1)) ^ (4 ^ Δ' - 1))).and
      (eventually_mul_sq_le_two_pow (4 * Δ' + 10)))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hd.eventually_ge_atTop D)
  refine ⟨max n₁ (2 ^ 2 ^ D), fun K _ n hn _ N e F hFΔ hFP => ?_⟩
  have hLD : 2 ^ D ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le one_lt_two ((le_max_right _ _).trans hn)
  have hL_ne : Nat.log 2 n ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos D).trans_le hLD)
  set d' := min (d n) (Nat.log 2 (Nat.log 2 n))
  obtain ⟨hdq, hdpow_two⟩ := hD d' (le_min (hn₁ n ((le_max_left _ _).trans hn))
    (Nat.le_log_of_pow_le one_lt_two hLD))
  have h2d' : 2 ^ d' ≤ Nat.log 2 n :=
    (Nat.pow_le_pow_right two_pos (min_le_right _ _)).trans (Nat.pow_log_le_self 2 hL_ne)
  obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
    SPFormula.exists_of_isProjection e (immVarEquiv n d')
      (hFP.symm ▸ isProjection_imm_of_le (min_le_left _ _))
  exact (pow_lt_of_rpow_imm_growing_depth (le_max_right Δ 1) (Nat.pow_log_le_self 2 (NeZero.ne n))
    hdq (hdpow_two.trans h2d') fun hk hR40 hsm =>
      SPFormula.rpow_le_nodeCount_of_imm_growing_depth (immVarEquiv n d') (le_max_right Δ 1) hk
        (Nat.pow_log_le_self 2 (NeZero.ne n)) (Nat.lt_pow_succ_log_self one_lt_two n) hR40 hsm
        (hGΔ.trans (hFΔ.trans (le_max_left Δ 1))) hGP).trans_le hGnode

/-- Polynomial upper bound `N ≤ n ^ (2 * b + 3)` on the number of variables of `IMM_{n, d(n)}`
when `d n ≤ a * (n + 1) ^ b`, `2 ≤ n`, and `a ≤ n`. -/
theorem card_imm_vars_le {n N a b : ℕ} {d : ℕ → ℕ} (hn2 : 2 ≤ n) (hna : a ≤ n)
    (hab : d n ≤ a * (n + 1) ^ b) (e : Fin N ≃ Fin (d n) × Fin n × Fin n) :
    N ≤ n ^ (2 * b + 3) := by
  have hcard : N = d n * (n * n) := by simpa using Fintype.card_congr e
  have hd : d n ≤ n ^ (2 * b + 1) :=
    hab.trans ((Nat.mul_le_mul hna
      (Nat.pow_le_pow_left (show n + 1 ≤ n ^ 2 by nlinarith) b)).trans_eq
      (by rw [← pow_mul, ← pow_succ']))
  exact hcard.le.trans ((Nat.mul_le_mul_right _ hd).trans_eq (by rw [← sq, ← pow_add]))

private theorem SPCircuit.exists_forall_of_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hd_poly : PolynomiallyBounded d) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin (d n) × Fin n × Fin n) (C : SPCircuit K N),
      C.productDepth ≤ Δ → rename e C.polynomial = imm K n (d n) →
      (C.IsSimple → n ^ c < C.size) ∧ n ^ c < C.wireCount + C.size := by
  obtain ⟨a, b, hab⟩ := Cslib.polynomiallyBounded_iff_le.mp hd_poly
  obtain ⟨n₁, hn₁⟩ := SPFormula.exists_forall_pow_lt_nodeCount_of_imm_of_tendsto hd Δ
    ((c + (2 * b + 3) + 2) * (2 * Δ + 1))
  refine ⟨max n₁ (max 2 a), fun K _ n hn _ N e C hCΔ hCP => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 a).trans ((le_max_right n₁ _).trans hn)
  have hna : a ≤ n := (le_max_right 2 a).trans ((le_max_right n₁ _).trans hn)
  have hN := card_imm_vars_le hn2 hna (hab n) e
  have hF := hn₁ K ((le_max_left n₁ _).trans hn) (fun v => e v) C.toSPFormula
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula]; exact hCP)
  exact ⟨fun hC => pow_lt_of_unfold_le hn2 hN hCΔ (nodeCount_toSPFormula_le hC) hF,
    pow_lt_of_unfold_le hn2 hN hCΔ (nodeCount_toSPFormula_le_wireCount C) hF⟩

/-- **Field-uniform superpolynomial lower bound for constant-depth simple circuits computing
`IMM_{n, d(n)}`** for any `ω(1) ≤ d(n) ≤ poly(n)` ([LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hd_poly : PolynomiallyBounded d) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin (d n) × Fin n × Fin n) (C : SPCircuit K N),
      C.IsSimple → C.productDepth ≤ Δ → rename e C.polynomial = imm K n (d n) →
      n ^ c < C.size := by
  obtain ⟨n₀, hn₀⟩ := SPCircuit.exists_forall_of_imm_of_tendsto.{u} hd hd_poly Δ c
  exact ⟨n₀, fun K _ _ hn _ _ e C hC hCΔ hCP => (hn₀ K hn e C hCΔ hCP).1 hC⟩

/-- **Field-uniform superpolynomial lower bound for unrestricted multigraph circuits computing
`IMM_{n, d(n)}`** for any `ω(1) ≤ d(n) ≤ poly(n)` (no `SPCircuit.IsSimple` hypothesis;
[LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_imm_of_tendsto {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hd_poly : PolynomiallyBounded d) (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin (d n) × Fin n × Fin n) (C : SPCircuit K N),
      C.productDepth ≤ Δ → rename e C.polynomial = imm K n (d n) →
      n ^ c < C.wireCount + C.size := by
  obtain ⟨n₀, hn₀⟩ := SPCircuit.exists_forall_of_imm_of_tendsto.{u} hd hd_poly Δ c
  exact ⟨n₀, fun K _ _ hn _ _ e C hCΔ hCP => (hn₀ K hn e C hCΔ hCP).2⟩

/-- Auxiliary growing-depth formula bound with exponent `(c + 5) * (2 * growingDepth n + 1)` for any
`IMM_{n, d}` with `Nat.log 2 (Nat.log 2 n) ≤ d`. -/
private theorem SPFormula.exists_forall_pow_mul_lt_nodeCount_of_imm_growing_depth (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n d : ℕ}, n₀ ≤ n → Nat.log 2 (Nat.log 2 n) ≤ d →
      ∀ [NeZero n] {N : ℕ} (e : Fin N → Fin d × Fin n × Fin n) (F : SPFormula K N),
      F.productDepth ≤ growingDepth n → rename e F.polynomial = imm K n d →
      n ^ ((c + 5) * (2 * growingDepth n + 1)) < F.nodeCount := by
  obtain ⟨n₀, hn₀⟩ := exists_growingDepth_tower_bounds (c + 5)
  refine ⟨n₀, fun K _ n d hn hd _ N e F hFΔ hFP => ?_⟩
  obtain ⟨_, hΔ1, _, _, _, _, _, hquad, hdq⟩ := hn₀ n hn
  set d' := Nat.log 2 (Nat.log 2 n)
  obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
    SPFormula.exists_of_isProjection e (immVarEquiv n d') (hFP.symm ▸ isProjection_imm_of_le hd)
  exact (pow_lt_of_rpow_imm_growing_depth hΔ1 (Nat.pow_log_le_self 2 (NeZero.ne n))
    hdq ((Nat.le_mul_of_pos_left _ two_pos).trans hquad) fun hk hR40 hsm =>
      SPFormula.rpow_le_nodeCount_of_imm_growing_depth (immVarEquiv n d') hΔ1 hk
        (Nat.pow_log_le_self 2 (NeZero.ne n)) (Nat.lt_pow_succ_log_self one_lt_two n) hR40 hsm
        (hGΔ.trans hFΔ) hGP).trans_le hGnode

/-- **Field-uniform unbounded growing-depth superpolynomial lower bound for formulas computing
canonical square `IMM_{n,n}`**: valid simultaneously over every field `K` of every characteristic
`p ≥ 0` up to product-depth `growingDepth n → ∞` ([LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_imm_square_growing_depth (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N → Fin n × Fin n × Fin n) (F : SPFormula K N),
      F.productDepth ≤ growingDepth n → rename e F.polynomial = imm K n n →
      n ^ c < F.nodeCount := by
  obtain ⟨n₁, hn₁⟩ := SPFormula.exists_forall_pow_mul_lt_nodeCount_of_imm_growing_depth.{u} c
  refine ⟨max n₁ 2, fun K _ n hn _ N e F hFΔ hFP => ?_⟩
  have hd : Nat.log 2 (Nat.log 2 n) ≤ n := (Nat.log_le_self 2 _).trans (Nat.log_le_self 2 n)
  have hlt := hn₁ K ((le_max_left n₁ 2).trans hn) hd e F hFΔ hFP
  have hle : n ^ c ≤ n ^ ((c + 5) * (2 * growingDepth n + 1)) :=
    Nat.pow_le_pow_right (NeZero.pos n) (by nlinarith)
  exact hle.trans_lt hlt

private theorem SPCircuit.exists_forall_of_imm_square_growing_depth (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K N),
      C.productDepth ≤ growingDepth n → rename e C.polynomial = imm K n n →
      (C.IsSimple → n ^ c < C.size) ∧ n ^ c < C.wireCount + C.size := by
  obtain ⟨n₁, hn₁⟩ := SPFormula.exists_forall_pow_mul_lt_nodeCount_of_imm_growing_depth.{u} c
  refine ⟨max n₁ 2, fun K _ n hn _ N e C hCΔ hCP => ?_⟩
  have hN : N ≤ n ^ 3 := by
    have hcard : N = n * (n * n) := by simpa using Fintype.card_congr e
    exact hcard.le.trans_eq (by ring)
  have hF := hn₁ K ((le_max_left n₁ 2).trans hn)
    ((Nat.log_le_self 2 _).trans (Nat.log_le_self 2 n))
    (fun v => e v) C.toSPFormula ((productDepth_toSPFormula_le C).trans hCΔ)
    (by rw [polynomial_toSPFormula]; exact hCP)
  have hn2 := (le_max_right n₁ 2).trans hn
  exact ⟨fun hC => pow_lt_of_unfold_le hn2 hN hCΔ (nodeCount_toSPFormula_le hC) hF,
    pow_lt_of_unfold_le hn2 hN hCΔ (nodeCount_toSPFormula_le_wireCount C) hF⟩

/-- **Field-uniform unbounded growing-depth superpolynomial lower bound for simple circuits
computing canonical square `IMM_{n,n}`** ([LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_imm_square_growing_depth (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K N),
      C.IsSimple → C.productDepth ≤ growingDepth n → rename e C.polynomial = imm K n n →
      n ^ c < C.size := by
  obtain ⟨n₀, hn₀⟩ := SPCircuit.exists_forall_of_imm_square_growing_depth.{u} c
  exact ⟨n₀, fun K _ _ hn _ _ e C hC hCΔ hCP => (hn₀ K hn e C hCΔ hCP).1 hC⟩

/-- **Field-uniform unbounded growing-depth superpolynomial lower bound for unrestricted multigraph
circuits computing canonical square `IMM_{n,n}`** (no `SPCircuit.IsSimple` hypothesis;
[LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_imm_square_growing_depth (c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K N),
      C.productDepth ≤ growingDepth n → rename e C.polynomial = imm K n n →
      n ^ c < C.wireCount + C.size := by
  obtain ⟨n₀, hn₀⟩ := SPCircuit.exists_forall_of_imm_square_growing_depth.{u} c
  exact ⟨n₀, fun K _ _ hn _ _ e C hCΔ hCP => (hn₀ K hn e C hCΔ hCP).2⟩

/-- **Field-uniform constant-depth superpolynomial lower bound for formulas computing canonical
square `IMM_{n,n}`** ([LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_imm_square (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N → Fin n × Fin n × Fin n) (F : SPFormula K N),
      F.productDepth ≤ Δ → rename e F.polynomial = imm K n n → n ^ c < F.nodeCount :=
  SPFormula.exists_forall_pow_lt_nodeCount_of_imm_of_tendsto tendsto_id Δ c

/-- **Field-uniform constant-depth superpolynomial lower bound for simple circuits computing
canonical square `IMM_{n,n}`** ([LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_imm_square (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K N),
      C.IsSimple → C.productDepth ≤ Δ → rename e C.polynomial = imm K n n → n ^ c < C.size :=
  SPCircuit.exists_forall_pow_lt_size_of_imm_of_tendsto tendsto_id PolynomiallyBounded.id Δ c

/-- **Field-uniform constant-depth superpolynomial lower bound for unrestricted multigraph circuits
computing canonical square `IMM_{n,n}`** (no `SPCircuit.IsSimple` hypothesis;
[LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_imm_square (Δ c : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : Type u) [Field K] {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
      (e : Fin N ≃ Fin n × Fin n × Fin n) (C : SPCircuit K N),
      C.productDepth ≤ Δ → rename e C.polynomial = imm K n n → n ^ c < C.wireCount + C.size :=
  SPCircuit.exists_forall_pow_lt_wireCount_of_imm_of_tendsto tendsto_id PolynomiallyBounded.id Δ c

end IMMUniform

/-! ### Field-uniform superpolynomial lower bounds for `detFamily` and `permFamily` -/

section DetPermUniform

/-- Unified growing-depth lower-bound package (formulas, simple circuits, and unrestricted
wire-count circuits) for any `m × m` matrix polynomial family `P` that projects onto
`IMM_{n, d'}` whenever `1 ≤ d'` and `(d' - 1) * n + 1 ≤ m`. -/
private theorem exists_forall_growing_depth_of_matrix_family
    (P : ∀ (K : Type u) [Field K] (m : ℕ), MvPolynomial (Fin (m * m)) K)
    (hP : ∀ (K : Type u) [Field K] {m d' n : ℕ} [NeZero n],
      1 ≤ d' → (d' - 1) * n + 1 ≤ m → IsProjection (imm K n d') (P K m)) (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      (∀ F : SPFormula K (m * m), F.productDepth ≤ growingDepth m → F.polynomial = P K m →
        m ^ c < F.nodeCount) ∧
      (∀ C : SPCircuit K (m * m), C.IsSimple → C.productDepth ≤ growingDepth m →
        C.polynomial = P K m → m ^ c < C.size) ∧
      (∀ C : SPCircuit K (m * m), C.productDepth ≤ growingDepth m →
        C.polynomial = P K m → m ^ c < C.wireCount + C.size) := by
  obtain ⟨m₀, hm₀⟩ := exists_growingDepth_tower_bounds (3 * (c + 4))
  refine ⟨m₀, fun K _ m hm => ?_⟩
  obtain ⟨hm2, hΔ1, hd1, hn1, hsz, h2half, hm_lt, hquad, hdq⟩ := hm₀ m hm
  set d' := Nat.log 2 (Nat.log 2 m)
  set n := m / d'
  set Δ := growingDepth m
  have : NeZero n := ⟨by omega⟩
  have hLn_ge : Nat.log 2 m / 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two h2half
  have hF_mul : ∀ F : SPFormula K (m * m), F.productDepth ≤ Δ →
      F.polynomial = P K m → m ^ ((c + 4) * (2 * Δ + 1)) < F.nodeCount := by
    intro F hFΔ hFP
    have hproj_id : IsProjection (imm K n d')
        (rename (id : Fin (m * m) → Fin (m * m)) F.polynomial) := by
      simpa only [rename_id, AlgHom.id_apply, hFP] using hP K hd1 hsz
    obtain ⟨G, hGP, hGnode, hGΔ⟩ := SPFormula.exists_of_isProjection id (immVarEquiv n d') hproj_id
    have hlt := pow_lt_of_rpow_imm_growing_depth hΔ1 (Nat.pow_log_le_self 2 (NeZero.ne n))
      hdq (by omega) fun hk hR40 hsm =>
        SPFormula.rpow_le_nodeCount_of_imm_growing_depth (immVarEquiv n d') hΔ1 hk
          (Nat.pow_log_le_self 2 (NeZero.ne n)) (Nat.lt_pow_succ_log_self one_lt_two n) hR40 hsm
          (hGΔ.trans hFΔ) hGP
    have hmpow : m ^ ((c + 4) * (2 * Δ + 1)) ≤ n ^ (3 * (c + 4) * (2 * Δ + 1)) :=
      (Nat.pow_le_pow_left hm_lt.le _).trans_eq (by rw [← pow_mul, ← mul_assoc])
    exact (hmpow.trans_lt hlt).trans_le hGnode
  refine ⟨fun F hFΔ hFP =>
      (Nat.pow_le_pow_right (by omega) (by nlinarith)).trans_lt (hF_mul F hFΔ hFP),
    fun C hC hCΔ hCP =>
      pow_lt_of_unfold_le hm2 (le_of_eq (sq m).symm) hCΔ (SPCircuit.nodeCount_toSPFormula_le hC)
        (hF_mul C.toSPFormula ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
          (by rw [SPCircuit.polynomial_toSPFormula, hCP])),
    fun C hCΔ hCP =>
      pow_lt_of_unfold_le hm2 (le_of_eq (sq m).symm) hCΔ
        (SPCircuit.nodeCount_toSPFormula_le_wireCount C)
        (hF_mul C.toSPFormula ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
          (by rw [SPCircuit.polynomial_toSPFormula, hCP]))⟩

private theorem exists_forall_const_depth_of_matrix_family
    (P : ∀ (K : Type u) [Field K] (m : ℕ), MvPolynomial (Fin (m * m)) K)
    (hP : ∀ (K : Type u) [Field K] {m d' n : ℕ} [NeZero n],
      1 ≤ d' → (d' - 1) * n + 1 ≤ m → IsProjection (imm K n d') (P K m)) (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      (∀ F : SPFormula K (m * m), F.productDepth ≤ Δ → F.polynomial = P K m →
        m ^ c < F.nodeCount) ∧
      (∀ C : SPCircuit K (m * m), C.IsSimple → C.productDepth ≤ Δ →
        C.polynomial = P K m → m ^ c < C.size) ∧
      (∀ C : SPCircuit K (m * m), C.productDepth ≤ Δ →
        C.polynomial = P K m → m ^ c < C.wireCount + C.size) := by
  obtain ⟨m₁, hm₁⟩ := exists_forall_growing_depth_of_matrix_family.{u} P hP c
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (tendsto_growingDepth.eventually_ge_atTop Δ)
  refine ⟨max m₁ m₂, fun K _ m hm => ?_⟩
  have h1 := hm₁ K ((le_max_left _ _).trans hm)
  have hΔ := hm₂ m ((le_max_right _ _).trans hm)
  exact ⟨fun F hFΔ => h1.1 F (hFΔ.trans hΔ),
    fun C hC hCΔ => h1.2.1 C hC (hCΔ.trans hΔ),
    fun C hCΔ => h1.2.2 C (hCΔ.trans hΔ)⟩

/-- `imm K n d'` is a projection of `(detFamily K).poly m` whenever `(d' - 1) * n + 1 ≤ m`. -/
theorem isProjection_imm_detFamily (K : Type u) [Field K] {m d' n : ℕ} [NeZero n]
    (hd1 : 1 ≤ d') (hsz : (d' - 1) * n + 1 ≤ m) :
    IsProjection (imm K n d') ((detFamily K).poly m) :=
  isProjection_det_mono hsz (isProjection_imm_det (K := K) hd1)

/-- `imm K n d'` is a projection of `(permFamily K).poly m` whenever `(d' - 1) * n + 1 ≤ m`. -/
theorem isProjection_imm_permFamily (K : Type u) [Field K] {m d' n : ℕ} [NeZero n]
    (hd1 : 1 ≤ d') (hsz : (d' - 1) * n + 1 ≤ m) :
    IsProjection (imm K n d') ((permFamily K).poly m) :=
  isProjection_permanent_mono hsz (isProjection_imm_permanent (K := K) hd1)

/-- **Field-uniform unbounded growing-depth superpolynomial lower bound for formulas computing
`detFamily K`** (`DET_m`, all characteristics `p ≥ 0`; [LimayeSrinivasanTavenas2021],
[Forbes2024]). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_detFamily_growing_depth (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K ((detFamily K).vars m),
        F.productDepth ≤ growingDepth m → F.polynomial = (detFamily K).poly m →
        m ^ c < F.nodeCount := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_growing_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).1⟩

/-- **Field-uniform unbounded growing-depth superpolynomial lower bound for simple circuits
computing `detFamily K`** (`DET_m`, separating constant-depth and `growingDepth`-depth `SPCircuit`
from `VP` over every field `K` of every characteristic `p ≥ 0`; [LimayeSrinivasanTavenas2021],
[Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_detFamily_growing_depth (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K ((detFamily K).vars m),
        C.IsSimple → C.productDepth ≤ growingDepth m → C.polynomial = (detFamily K).poly m →
        m ^ c < C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_growing_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.1⟩

/-- **Field-uniform unbounded growing-depth superpolynomial lower bound for unrestricted multigraph
circuits computing `detFamily K`** (no `SPCircuit.IsSimple` hypothesis;
[LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_detFamily_growing_depth (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K ((detFamily K).vars m),
        C.productDepth ≤ growingDepth m → C.polynomial = (detFamily K).poly m →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_growing_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.2⟩

/-- **Field-uniform unbounded growing-depth superpolynomial lower bound for formulas computing
`permFamily K`** (`PERM_m`, all characteristics `p ≥ 0`, including `p = 2`;
[LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_permFamily_growing_depth (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K ((permFamily K).vars m),
        F.productDepth ≤ growingDepth m → F.polynomial = (permFamily K).poly m →
        m ^ c < F.nodeCount := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_growing_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).1⟩

/-- **Field-uniform unbounded growing-depth superpolynomial lower bound for simple circuits
computing `permFamily K`** (`PERM_m`, all characteristics `p ≥ 0`, including `p = 2`;
[LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_permFamily_growing_depth (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K ((permFamily K).vars m),
        C.IsSimple → C.productDepth ≤ growingDepth m → C.polynomial = (permFamily K).poly m →
        m ^ c < C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_growing_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.1⟩

/-- **Field-uniform unbounded growing-depth superpolynomial lower bound for unrestricted multigraph
circuits computing `permFamily K`** (no `SPCircuit.IsSimple` hypothesis, all characteristics
`p ≥ 0` including `p = 2`; [LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_permFamily_growing_depth (c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K ((permFamily K).vars m),
        C.productDepth ≤ growingDepth m → C.polynomial = (permFamily K).poly m →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_growing_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.2⟩

/-- **Field-uniform constant-depth superpolynomial lower bound for formulas computing
`detFamily K`** across all fields and characteristics `p ≥ 0` ([LimayeSrinivasanTavenas2021],
[Forbes2024]). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_detFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K ((detFamily K).vars m),
        F.productDepth ≤ Δ → F.polynomial = (detFamily K).poly m → m ^ c < F.nodeCount := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_const_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).1⟩

/-- **Field-uniform constant-depth superpolynomial lower bound for simple circuits computing
`detFamily K`** across all fields and characteristics `p ≥ 0` (separating constant-depth
`SPCircuit` from `VP` over every field via `detFamily_mem_VP`; [LimayeSrinivasanTavenas2021],
[Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_detFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K ((detFamily K).vars m),
        C.IsSimple → C.productDepth ≤ Δ → C.polynomial = (detFamily K).poly m → m ^ c < C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_const_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.1⟩

/-- **Field-uniform constant-depth superpolynomial lower bound for unrestricted multigraph circuits
computing `detFamily K`** (no `SPCircuit.IsSimple` hypothesis, all characteristics `p ≥ 0`;
[LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_detFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K ((detFamily K).vars m),
        C.productDepth ≤ Δ → C.polynomial = (detFamily K).poly m →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_const_depth_of_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m) isProjection_imm_detFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.2⟩

/-- **Field-uniform constant-depth superpolynomial lower bound for formulas computing
`permFamily K`** across all fields and characteristics `p ≥ 0` (including `p = 2`;
[LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPFormula.exists_forall_pow_lt_nodeCount_of_permFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ F : SPFormula K ((permFamily K).vars m),
        F.productDepth ≤ Δ → F.polynomial = (permFamily K).poly m → m ^ c < F.nodeCount := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_const_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).1⟩

/-- **Field-uniform constant-depth superpolynomial lower bound for simple circuits computing
`permFamily K`** across all fields and characteristics `p ≥ 0` (including `p = 2`;
[LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_size_of_permFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K ((permFamily K).vars m),
        C.IsSimple → C.productDepth ≤ Δ → C.polynomial = (permFamily K).poly m →
        m ^ c < C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_const_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.1⟩

/-- **Field-uniform constant-depth superpolynomial lower bound for unrestricted multigraph circuits
computing `permFamily K`** (no `SPCircuit.IsSimple` hypothesis, all characteristics `p ≥ 0`
including `p = 2`; [LimayeSrinivasanTavenas2021], [Forbes2024]). -/
theorem SPCircuit.exists_forall_pow_lt_wireCount_of_permFamily (Δ c : ℕ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K ((permFamily K).vars m),
        C.productDepth ≤ Δ → C.polynomial = (permFamily K).poly m →
        m ^ c < C.wireCount + C.size := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_const_depth_of_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m) isProjection_imm_permFamily Δ c
  exact ⟨m₀, fun K _ _ hm => (hm₀ K hm).2.2⟩

end DetPermUniform

/-! ### Non-vacuity: simple depth-1 circuits for `detFamily` and `permFamily` -/

section NonVacuity

private theorem SPCircuit.exists_isSimple_permSum (K : Type u) [CommSemiring K] (m : ℕ)
    (w : Equiv.Perm (Fin m) → K) :
    ∃ circ : SPCircuit K (m * m), circ.IsSimple ∧ circ.productDepth ≤ 1 ∧
      circ.polynomial = ∑ σ : Equiv.Perm (Fin m),
        C (w σ) * ∏ i : Fin m, (genericMatrix K m) (σ i) i := by
  classical
  let e := Fintype.equivFin (Equiv.Perm (Fin m))
  let F : SPFormula K (m * m) :=
    SPFormula.add (fun j => w (e.symm j))
      (fun j => SPFormula.mul fun i : Fin m => .input (finProdFinEquiv (e.symm j i, i)))
  have hF_simple : F.IsSimple := by
    refine .gate _ _ (fun _ h => by cases h) fun j =>
      .gate _ _ (fun _ _ a b h => ?_) fun _ => .input _
    injection h with h
    exact (Prod.mk.inj (finProdFinEquiv.injective h)).2
  have hF_depth : F.productDepth ≤ 1 := by
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun j _ => ?_
    rw [SPFormula.productDepth_mul]
    simp [SPFormula.productDepth_input]
  have hF_poly : F.polynomial = ∑ σ : Equiv.Perm (Fin m),
      C (w σ) * ∏ i : Fin m, (genericMatrix K m) (σ i) i := by
    rw [SPFormula.polynomial_add]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (e.symm.sum_comp fun σ : Equiv.Perm (Fin m) =>
        C (w σ) * ∏ i : Fin m, (genericMatrix K m) (σ i) i)
    rw [SPFormula.polynomial_mul]
    simp [genericMatrix]
  exact ⟨F.toCircuit, isSimple_toCircuit hF_simple,
    (productDepth_toCircuit_le F).trans hF_depth, (polynomial_toCircuit F).trans hF_poly⟩

/-- **Simple circuits computing `detFamily` exist at every dimension**: the Leibniz expansion is a
simple `ΣΠ` circuit of product-depth at most `1` computing `(detFamily K).poly m` over every
commutative ring `K`. -/
theorem SPCircuit.exists_isSimple_det (K : Type u) [CommRing K] (m : ℕ) :
    ∃ C : SPCircuit K ((detFamily K).vars m),
      C.IsSimple ∧ C.productDepth ≤ 1 ∧ C.polynomial = (detFamily K).poly m := by
  obtain ⟨C, hsimple, hdepth, hpoly⟩ :=
    SPCircuit.exists_isSimple_permSum K m fun σ => ((Equiv.Perm.sign σ : ℤ) : K)
  refine ⟨C, hsimple, hdepth, hpoly.trans ?_⟩
  change _ = (genericMatrix K m).det
  rw [Matrix.det_apply']
  exact Finset.sum_congr rfl fun σ _ => by rw [map_intCast]

/-- **Simple circuits computing `permFamily` exist at every dimension**: the permanent expansion is
a simple `ΣΠ` circuit of product-depth at most `1` computing `(permFamily K).poly m` over every
commutative semiring `K`. -/
theorem SPCircuit.exists_isSimple_perm (K : Type u) [CommSemiring K] (m : ℕ) :
    ∃ C : SPCircuit K ((permFamily K).vars m),
      C.IsSimple ∧ C.productDepth ≤ 1 ∧ C.polynomial = (permFamily K).poly m := by
  obtain ⟨C, hsimple, hdepth, hpoly⟩ := SPCircuit.exists_isSimple_permSum K m fun _ => 1
  refine ⟨C, hsimple, hdepth, hpoly.trans ?_⟩
  change _ = (genericMatrix K m).permanent
  rw [Matrix.permanent]
  exact Finset.sum_congr rfl fun σ _ => by simp

end NonVacuity

end Cslib.Circuits.Arithmetic
