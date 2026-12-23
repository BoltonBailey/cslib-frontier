/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Protocols.Labrador.GenericRing
public import CslibFrontier.Foundations.Data.Int.Radix.Balanced
public import CslibFrontier.Foundations.Data.Nat.Radix
public import CslibFrontier.Probability.JohnsonLindenstrauss.ModularCore
import CslibFrontier.Probability.JohnsonLindenstrauss.ModularUpperTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LaBRADOR Principal Relation, 1-Round Folding Definitions, and Completeness

Formalizes the LaBRADOR Principal Relation, two-tier Ajtai commitments, unsigned and balanced
base-`b` limb decomposition, modular Johnson–Lindenstrauss (JL) projection, `ℓψ`-fold random
linear combination `ψ`-aggregation and vector `ω`-aggregation, the honest 1-round folding prover,
and 1-round completeness (algebraic, per-limb and total `ℓ₂` norm, centeredness, and Markov
upper-tail JL pass probability) over any `spec : SplittingRingSpec`, following
[BeullensSeiler2023] (locator not verified).

## Scope

* **Fixed ring degree:** inherits `d = 64` and the pure-`ℓ₁` (`T = 59`) challenge set
  `challengeC193114` from `GenericRing` and `RingChallenge`.
* **Non-ZK folding step:** the 1-round folding messages `u₁, p, bpp, u₂` are deterministic and
  unblinded, matching the non-ZK Argument of Knowledge folding step of [BeullensSeiler2023].
* **Completeness only:** this module defines the Principal Relation, folding parameters, verifier
  predicates, and honest 1-round completeness; soundness, relaxed-opening extraction, and
  recursive composition are left to downstream modules.
* **Centered representatives:** modular centering uses Mathlib's `ZMod.valMinAbs` (matching
  `CslibFrontier.Probability.JohnsonLindenstrauss.ModularCore`), unsigned base-`b` digits reuse
  `Cslib.Radix.digit`, and balanced base-`b` limbs reuse `Cslib.Radix.intDecomp`. The `σ_{-1}`
  conjugation in `jlRowPhi` reuses `Cslib.Crypto.RLWE.galoisAutomorph (2 * 64 - 1)`.
* **JL completeness bound:** `honest_jlCheckOk_prob_ge` derives the unconditional Markov
  upper-tail bound `1 - (mJl / 2) * β² / bpSq` directly from `modular_jl_upper_tail_markov`.
* **Ceiling square root:** for `r ≥ 1`, `Nat.sqrt (r - 1) + 1` equals `⌈√r⌉` (and equals `1` at
  `r = 0`), matching the repository convention in `BabyStepGiantStep` and `JoinSizeLowerBound`.
* **Full-matrix garbage packing:** `packGH` stores `(g, h)` as full `r × r` matrices
  (`r * r + r * r` elements, without symmetrizing `h` via `/ 2` or restricting `a`/`a'` to
  symmetric matrices) rather than the upper-triangular `r(r + 1) / 2` packing of
  [BeullensSeiler2023].

## Main definitions

* `Cslib.Crypto.Protocols.Labrador.LabChallenge`,
  `Cslib.Crypto.Protocols.Labrador.SplittingRingSpec.minPrime`: folding and scalar `ψ`-aggregation
  challenge spaces.
* `Cslib.Crypto.Protocols.Labrador.liftIntVec`, `ringMulVec`, `polyVecEll2Sq`, `flattenWit`,
  `JLSeed`, `jlMatOfSeed`: integer-vector lifting, negacyclic scaling, squared `ℓ₂` norm, and
  `CBD_1` JL seeds.
* `Cslib.Crypto.Protocols.Labrador.evalQuad`, `evalLin`, `evalConstraint`,
  `PrincipalRelationStmt`, `PrincipalRelationWit`, `principalRelation`: the LaBRADOR Principal
  Relation over `spec.Ring`.
* `Cslib.Crypto.Protocols.Labrador.LabradorFoldParams`, `LabradorFoldCRS`, `FoldedOpening`,
  `decompRingVec`, `recompRingVec`, `decompZ`, `recompZInt`, `jlProject`, `jlRowPhi`, `PsiRow`,
  `PsiChal`, `OmegaChal`, `honestOpening`, `jlCheckOk`, `psiCheckOk`, `FoldedOpening.AlgValid`.

## Main results

* `Cslib.Crypto.Protocols.Labrador.constCoeff_jlRowPhi_eq`: constant-term JL inner-product
  identity via `Cslib.Crypto.RLWE.coeffs_zero_galoisAutomorph_conj_mul`.
* `Cslib.Crypto.Protocols.Labrador.evalConstraint_psiAgg`, `evalConstraint_omegaAgg`: linearity of
  `evalConstraint` under `ψ`- and `ω`-aggregation.
* `Cslib.Crypto.Protocols.Labrador.honest_psiCheckOk`, `honest_opening_algValid`,
  `honest_opening_norm_and_center`, `honest_opening_total_ell2Sq_le`,
  `honest_jlCheckOk_prob_ge`: 1-round algebraic, norm, centeredness, and JL completeness.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib Cslib.Crypto.RLWE Cslib.Probability.ModularJL
open scoped BigOperators Matrix

/-! ### 1. Challenge Spaces, Vector Lifting, Norms, and Balanced Decomposition -/

/-- The finite pure-`ℓ₁` (`T = 59`) LaBRADOR challenge type `C(19, 31, 14)`. -/
abbrev LabChallenge : Type := { c : Fin 64 → ℤ // c ∈ challengeC193114 }

/-- `LabChallenge` is nonempty since `|C(19, 31, 14)| > 2^135`. -/
instance instNonemptyLabChallenge : Nonempty LabChallenge := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp
    (lt_trans (by positivity : 0 < 2 ^ 135) challengeC193114_card.2)
  exact ⟨⟨c, hc⟩⟩

/-- Embed a `LabChallenge` into `spec.Ring`. -/
@[expose] def LabChallenge.toRing (spec : SplittingRingSpec) (c : LabChallenge) : spec.Ring :=
  spec.ofIntPoly c.val

namespace SplittingRingSpec

/-- Smallest prime CRT factor of `spec`, bounding the scalar `ψ`-aggregation challenge space. -/
@[expose] def minPrime (spec : SplittingRingSpec) : ℕ :=
  Finset.univ.inf' ⟨⟨0, spec.hPos⟩, Finset.mem_univ _⟩ spec.primes

/-- `spec.minPrime` strictly exceeds `4096`. -/
theorem minPrime_gt_4096 (spec : SplittingRingSpec) : 4096 < spec.minPrime :=
  (Finset.lt_inf'_iff _).mpr fun i _ => spec.hLs18 i

/-- `NeZero` instance for `spec.minPrime` (gives `Nonempty (Fin spec.minPrime)`). -/
instance instNeZeroMinPrime (spec : SplittingRingSpec) : NeZero spec.minPrime :=
  ⟨(lt_trans (by decide : 0 < 4096) spec.minPrime_gt_4096).ne'⟩

end SplittingRingSpec

/-- Reduce a flattened integer polynomial vector `Fin n × Fin 64 → ℤ` into `Fin n → spec.Ring`. -/
@[expose] def liftIntVec (spec : SplittingRingSpec) {n : ℕ} (v : Fin n × Fin 64 → ℤ) :
    Fin n → spec.Ring :=
  fun col => spec.ofIntPoly fun k => v (col, k)

/-- Negacyclic scalar multiplication of `Fin n × Fin 64 → ℤ` by `c : Fin 64 → ℤ`. -/
@[expose] def ringMulVec {n : ℕ} (c : Fin 64 → ℤ) (v : Fin n × Fin 64 → ℤ) :
    Fin n × Fin 64 → ℤ :=
  fun p => negacyclicMul c (fun k => v (p.1, k)) p.2

/-- `liftIntVec` preserves addition. -/
theorem liftIntVec_add (spec : SplittingRingSpec) {n : ℕ} (u v : Fin n × Fin 64 → ℤ) :
    liftIntVec spec (u + v) = liftIntVec spec u + liftIntVec spec v :=
  funext fun _ => spec.ofIntPoly_add _ _

/-- `liftIntVec` distributes over finite sums. -/
theorem liftIntVec_sum (spec : SplittingRingSpec) {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin n × Fin 64 → ℤ) :
    liftIntVec spec (∑ i ∈ s, f i) = ∑ i ∈ s, liftIntVec spec (f i) := by
  funext col; ext k
  simp only [liftIntVec, SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly,
    Int.coe_castRingHom, Finset.sum_apply, Negacyclic.coeffs_sum, Int.cast_sum]

/-- `liftIntVec` maps `ringMulVec c v` to `spec.ofIntPoly c • liftIntVec spec v`. -/
theorem liftIntVec_ringMulVec (spec : SplittingRingSpec) {n : ℕ} (c : Fin 64 → ℤ)
    (v : Fin n × Fin 64 → ℤ) :
    liftIntVec spec (ringMulVec c v) = spec.ofIntPoly c • liftIntVec spec v := by
  funext col
  simp only [liftIntVec, ringMulVec, Pi.smul_apply, smul_eq_mul]
  exact spec.ofIntPoly_mul c (fun k => v (col, k))

/-- Squared Euclidean norm of a flattened integer polynomial vector `Fin n × Fin 64 → ℤ`. -/
@[expose] def polyVecEll2Sq {n : ℕ} (v : Fin n × Fin 64 → ℤ) : ℤ :=
  ∑ p : Fin n × Fin 64, v p ^ 2

/-- `polyVecEll2Sq` is nonnegative. -/
theorem polyVecEll2Sq_nonneg {n : ℕ} (v : Fin n × Fin 64 → ℤ) : 0 ≤ polyVecEll2Sq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Pointwise `ℓ_∞` bound implied by `polyVecEll2Sq v ≤ B²`. -/
theorem abs_le_of_polyVecEll2Sq_le {n B : ℕ} {v : Fin n × Fin 64 → ℤ}
    (hv : polyVecEll2Sq v ≤ (B : ℤ) ^ 2) (p : Fin n × Fin 64) : |v p| ≤ (B : ℤ) := by
  have hsq : v p ^ 2 ≤ (B : ℤ) ^ 2 :=
    (Finset.single_le_sum (fun q _ => sq_nonneg (v q)) (Finset.mem_univ p)).trans hv
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Int.natCast_nonneg B))

/-- Coordinatewise `ℓ_∞` bound `|v p| ≤ B` implies `polyVecEll2Sq v ≤ n * 64 * B²`. -/
theorem polyVecEll2Sq_le_of_abs_le {n B : ℕ} {v : Fin n × Fin 64 → ℤ}
    (hv : ∀ p, |v p| ≤ (B : ℤ)) :
    polyVecEll2Sq v ≤ ((n * 64 * B ^ 2 : ℕ) : ℤ) := by
  calc polyVecEll2Sq v
      ≤ ∑ _p : Fin n × Fin 64, (B : ℤ) ^ 2 :=
        Finset.sum_le_sum fun p _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv p) 2
    _ = ((n * 64 * B ^ 2 : ℕ) : ℤ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

/-- Cauchy–Schwarz bound for a sum of `r` integer vectors:
`‖∑ i : Fin r, v i‖₂² ≤ r * ∑ i, ‖v i‖₂²`. -/
theorem polyVecEll2Sq_sum_le {r n : ℕ} (v : Fin r → Fin n × Fin 64 → ℤ) :
    polyVecEll2Sq (∑ i : Fin r, v i) ≤ (r : ℤ) * ∑ i : Fin r, polyVecEll2Sq (v i) := by
  simp only [polyVecEll2Sq, Finset.sum_apply]
  calc ∑ p : Fin n × Fin 64, (∑ i : Fin r, v i p) ^ 2
      ≤ ∑ p : Fin n × Fin 64, ((r : ℤ) * ∑ i : Fin r, v i p ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
          (fun _ => (1 : ℤ)) (fun i => v i p)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] using hcs
    _ = (r : ℤ) * ∑ i : Fin r, ∑ p : Fin n × Fin 64, v i p ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- `ℓ₁` operator-norm bound on `ringMulVec`: `‖c • v‖₂² ≤ ‖c‖₁² * ‖v‖₂²`. -/
theorem ringMulVec_ell2Sq_le {n : ℕ} (c : Fin 64 → ℤ) (v : Fin n × Fin 64 → ℤ) :
    polyVecEll2Sq (ringMulVec c v) ≤ (∑ k : Fin 64, |c k|) ^ 2 * polyVecEll2Sq v := by
  simp only [polyVecEll2Sq, ringMulVec, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun col _ => Cslib.sum_sq_negacyclicMul_le c (fun k => v (col, k))

/-- Canonical index bijection `Fin r × (Fin n × Fin 64) ≃ Fin (r * (n * 64))`. -/
@[expose] def witIndexEquiv (r n : ℕ) : Fin r × (Fin n × Fin 64) ≃ Fin (r * (n * 64)) :=
  (Equiv.prodCongr (Equiv.refl (Fin r)) finProdFinEquiv).trans finProdFinEquiv

/-- Flatten `r` witness vectors `Fin n × Fin 64 → ℤ` into a single `Fin (r * (n * 64)) → ℤ` vector
for Johnson–Lindenstrauss projection. -/
@[expose] def flattenWit {r n : ℕ} (sInt : Fin r → Fin n × Fin 64 → ℤ) :
    Fin (r * (n * 64)) → ℤ :=
  fun idx => let ip := (witIndexEquiv r n).symm idx; sInt ip.1 ip.2

/-- Flattening preserves total squared Euclidean norm. -/
theorem flattenWit_ell2Sq {r n : ℕ} (sInt : Fin r → Fin n × Fin 64 → ℤ) :
    (∑ j : Fin (r * (n * 64)), flattenWit sInt j ^ 2) = ∑ i : Fin r, polyVecEll2Sq (sInt i) := by
  simp only [flattenWit, polyVecEll2Sq]
  rw [← (witIndexEquiv r n).sum_comp]
  simp only [Equiv.symm_apply_apply]
  exact Fintype.sum_prod_type _

/-- Every centered representative `a.valMinAbs` satisfies `2 * |a.valMinAbs| ≤ q` for `q ≠ 0`. -/
theorem two_mul_abs_valMinAbs_le {q : ℕ} [NeZero q] (a : ZMod q) :
    2 * |a.valMinAbs| ≤ (q : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Nat.mul_le_mul_left 2 (ZMod.natAbs_valMinAbs_le a)).trans (Nat.mul_div_le q 2)

/-- Finite uniform challenge space generating an `m × N` `CBD_1` JL matrix. -/
abbrev JLSeed (m N : ℕ) : Type := Fin m → Fin N → Bool × Bool

/-- Decode a `JLSeed` into the `m × N` integer matrix with entries in `{-1, 0, 1}`. -/
@[expose] def jlMatOfSeed {m N : ℕ} (Ω : JLSeed m N) : Fin m → Fin N → ℤ :=
  fun i j => cbd1OfBoolPair (Ω i j)

/-! ### 2. The LaBRADOR Principal Relation -/

/-- Bilinear quadratic form `∑ i, ∑ j, a i j * (u i ⬝ᵥ v j)` over a commutative semiring. -/
@[expose] def evalQuad {R : Type*} [CommSemiring R] {r n : ℕ}
    (a : Fin r → Fin r → R) (u v : Fin r → Fin n → R) : R :=
  ∑ i : Fin r, ∑ j : Fin r, a i j * (u i ⬝ᵥ v j)

/-- Linear form `∑ i, φ i ⬝ᵥ u i` over a commutative semiring. -/
@[expose] def evalLin {R : Type*} [CommSemiring R] {r n : ℕ}
    (φ u : Fin r → Fin n → R) : R :=
  ∑ i : Fin r, φ i ⬝ᵥ u i

/-- Combined quadratic-plus-linear LaBRADOR constraint evaluation. -/
@[expose] def evalConstraint {R : Type*} [CommSemiring R] {r n : ℕ}
    (a : Fin r → Fin r → R) (φ s : Fin r → Fin n → R) : R :=
  evalQuad a s s + evalLin φ s

/-- Statement of the LaBRADOR Principal Relation over `spec.Ring` with `r` witness vectors of
length `n`, `L` full-ring constraints, and `K` constant-coefficient constraints. -/
structure PrincipalRelationStmt (spec : SplittingRingSpec) (r n L K : ℕ) where
  /-- Quadratic coefficients of the `L` full-ring constraints. -/
  a : Fin L → Fin r → Fin r → spec.Ring
  /-- Linear coefficients of the `L` full-ring constraints. -/
  φ : Fin L → Fin r → Fin n → spec.Ring
  /-- Right-hand targets of the `L` full-ring constraints. -/
  b : Fin L → spec.Ring
  /-- Quadratic coefficients of the `K` constant-coefficient constraints. -/
  a' : Fin K → Fin r → Fin r → spec.Ring
  /-- Linear coefficients of the `K` constant-coefficient constraints. -/
  φ' : Fin K → Fin r → Fin n → spec.Ring
  /-- Right-hand targets of the `K` constant-coefficient constraints in `ZMod spec.modulus`. -/
  b' : Fin K → ZMod spec.modulus
  /-- Total Euclidean (`ℓ₂`) norm bound `β` (`∑ i, ‖sInt i‖₂² ≤ β²`). -/
  β : ℕ

/-- Witness for the LaBRADOR Principal Relation: `r` integer vectors in `ℤ^{n × 64}`. -/
structure PrincipalRelationWit (r n : ℕ) where
  /-- Integer-lifted witness vectors `sInt : Fin r → Fin n × Fin 64 → ℤ`. -/
  sInt : Fin r → Fin n × Fin 64 → ℤ

/-- Reduce a `PrincipalRelationWit` into `r` ring vectors `Fin n → spec.Ring`. -/
@[expose] def PrincipalRelationWit.toRing {r n : ℕ} (spec : SplittingRingSpec)
    (wit : PrincipalRelationWit r n) : Fin r → Fin n → spec.Ring :=
  fun i => liftIntVec spec (wit.sInt i)

/-- Total squared Euclidean norm `∑ i, ‖sInt i‖₂²` of a `PrincipalRelationWit`. -/
@[expose] def PrincipalRelationWit.totalEll2Sq {r n : ℕ} (wit : PrincipalRelationWit r n) : ℤ :=
  ∑ i : Fin r, polyVecEll2Sq (wit.sInt i)

/-- LaBRADOR principal relation (after [BeullensSeiler2023], locator not verified): full-ring
constraints, constant-coefficient constraints, total `ℓ₂` norm bound `≤ β²`, and coordinatewise
centeredness `2 * |s| ≤ Q`. -/
@[expose] def principalRelation (spec : SplittingRingSpec) {r n L K : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (wit : PrincipalRelationWit r n) : Prop :=
  (∀ f : Fin L, evalConstraint (stmt.a f) (stmt.φ f) (wit.toRing spec) = stmt.b f) ∧
  (∀ k : Fin K,
    (evalConstraint (stmt.a' k) (stmt.φ' k) (wit.toRing spec)).coeffs 0 = stmt.b' k) ∧
  wit.totalEll2Sq ≤ (stmt.β : ℤ) ^ 2 ∧
  (∀ i p, 2 * |wit.sInt i p| ≤ (spec.modulus : ℤ))

/-! ### 3. Base-`b` Ring-Vector Decomposition and 1-Round Folding Parameters -/

/-- Unsigned base-`b` decomposition of `Fin M → spec.Ring` into `M * d` integer polynomials via
`Cslib.Radix.digit`. -/
@[expose] def decompRingVec (spec : SplittingRingSpec) {M : ℕ} (b d : ℕ)
    (v : Fin M → spec.Ring) : Fin (M * d) × Fin 64 → ℤ := fun p =>
  let md := finProdFinEquiv.symm p.1
  (Cslib.Radix.digit b ((v md.1).coeffs p.2).val md.2.val : ℕ)

/-- Recompose `M * d` ring limbs in base `b` back into `Fin M → spec.Ring`. -/
@[expose] def recompRingVec (spec : SplittingRingSpec) {M : ℕ} (b d : ℕ)
    (limbs : Fin (M * d) → spec.Ring) : Fin M → spec.Ring := fun m =>
  ∑ ℓ : Fin d, ((b ^ ℓ.val : ℕ) : spec.Ring) * limbs (finProdFinEquiv (m, ℓ))

/-- Scalar multiplication of a ring polynomial by a natural cast acts coefficientwise. -/
theorem natCast_mul_coeffs {spec : SplittingRingSpec} (c : ℕ) (a : spec.Ring)
    (k : Fin 64) : ((c : spec.Ring) * a).coeffs k = (c : ZMod spec.modulus) * a.coeffs k := by
  have h : (c : spec.Ring) * a = (c : ZMod spec.modulus) • a := by
    rw [Algebra.smul_def, map_natCast]
  rw [h, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]

/-- `recompRingVec` inverts `decompRingVec` whenever `spec.modulus ≤ b ^ d`. -/
theorem recompRingVec_decompRingVec (spec : SplittingRingSpec) {M b d : ℕ}
    (hQ : spec.modulus ≤ b ^ d) (v : Fin M → spec.Ring) :
    recompRingVec spec b d (liftIntVec spec (decompRingVec spec b d v)) = v := by
  funext m; ext k
  simp only [recompRingVec, Negacyclic.coeffs_sum, Finset.sum_apply, natCast_mul_coeffs,
    liftIntVec, SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
    decompRingVec, Equiv.symm_apply_apply, Int.cast_natCast,
    Cslib.Radix.digit_eq_div_pow_mod]
  have hlt : ((v m).coeffs k).val < b ^ d :=
    lt_of_lt_of_le (ZMod.val_lt ((v m).coeffs k)) hQ
  obtain ⟨x, hx, hval⟩ := Nat.exists_ofDigits_ofFn hlt
  have hnat : (∑ ℓ : Fin d, b ^ ℓ.val * (((v m).coeffs k).val / b ^ ℓ.val % b)) =
      ((v m).coeffs k).val := by
    rw [← hval]
    conv_rhs => rw [Nat.ofDigits_ofFn_eq_sum]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [Nat.ofDigits_ofFn_div_mod x hx ℓ, mul_comm]
  have hcast := congrArg (Nat.cast : ℕ → ZMod spec.modulus) hnat
  simpa only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast

/-- Every coefficient of `decompRingVec` has absolute value at most `b - 1` when `1 ≤ b`. -/
theorem decompRingVec_abs_le (spec : SplittingRingSpec) {M b d : ℕ} (hb : 1 ≤ b)
    (v : Fin M → spec.Ring) (p : Fin (M * d) × Fin 64) :
    |decompRingVec spec b d v p| ≤ ((b - 1 : ℕ) : ℤ) := by
  simp only [decompRingVec, Int.abs_natCast, Cslib.Radix.digit_eq_div_pow_mod]
  exact_mod_cast Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))

/-- Squared `ℓ₂` bound for `decompRingVec`: `≤ M * d * 64 * (b - 1)²`. -/
theorem decompRingVec_ell2Sq_le (spec : SplittingRingSpec) {M b d : ℕ} (hb : 1 ≤ b)
    (v : Fin M → spec.Ring) :
    polyVecEll2Sq (decompRingVec spec b d v) ≤ ((M * d * 64 * (b - 1) ^ 2 : ℕ) : ℤ) :=
  polyVecEll2Sq_le_of_abs_le (decompRingVec_abs_le spec hb v)

/-- Balanced base-`b` decomposition of a folded integer vector `z` into `d` limbs. -/
@[expose] def decompZ (b d : ℕ) {n : ℕ} (z : Fin n × Fin 64 → ℤ) :
    Fin d → Fin n × Fin 64 → ℤ := fun ℓ p => Radix.intDecomp b d (z p) ℓ

/-- Integer recomposition `∑ ℓ, b^ℓ * z^{(ℓ)}` of `d` folded-witness limbs. -/
@[expose] def recompZInt (b : ℕ) {d n : ℕ} (zLimbs : Fin d → Fin n × Fin 64 → ℤ) :
    Fin n × Fin 64 → ℤ := fun p => ∑ ℓ : Fin d, (b : ℤ) ^ ℓ.val * zLimbs ℓ p

/-- `recompZInt` unconditionally inverts `decompZ` for `1 ≤ d`. -/
theorem recompZInt_decompZ (b : ℕ) {d n : ℕ} (hd : 1 ≤ d) (z : Fin n × Fin 64 → ℤ) :
    recompZInt b (decompZ b d z) = z :=
  funext fun p => Radix.intDecomp_recomp b d hd (z p)

/-- Pack two `r × r` ring matrices `(g, h)` into a vector of length `r * r + r * r`. -/
@[expose] def packGH {R : Type*} {r : ℕ} (g h : Fin r → Fin r → R) : Fin (r * r + r * r) → R :=
  fun idx => match finSumFinEquiv.symm idx with
    | .inl ij => let p := finProdFinEquiv.symm ij; g p.1 p.2
    | .inr ij => let p := finProdFinEquiv.symm ij; h p.1 p.2

/-- Unpack the `g` matrix from a packed `(g, h)` vector. -/
@[expose] def unpackG {R : Type*} {r : ℕ} (gh : Fin (r * r + r * r) → R) : Fin r → Fin r → R :=
  fun i j => gh (finSumFinEquiv (.inl (finProdFinEquiv (i, j))))

/-- Unpack the `h` matrix from a packed `(g, h)` vector. -/
@[expose] def unpackH {R : Type*} {r : ℕ} (gh : Fin (r * r + r * r) → R) : Fin r → Fin r → R :=
  fun i j => gh (finSumFinEquiv (.inr (finProdFinEquiv (i, j))))

/-- `unpackG` recovers `g` from `packGH g h`. -/
@[simp] theorem unpackG_packGH {R : Type*} {r : ℕ} (g h : Fin r → Fin r → R) :
    unpackG (packGH g h) = g := by
  funext i j; simp only [unpackG, packGH, Equiv.symm_apply_apply]

/-- `unpackH` recovers `h` from `packGH g h`. -/
@[simp] theorem unpackH_packGH {R : Type*} {r : ℕ} (g h : Fin r → Fin r → R) :
    unpackH (packGH g h) = h := by
  funext i j; simp only [unpackH, packGH, Equiv.symm_apply_apply]

/-- Pack `r` inner commitments `Fin κ → R` into `Fin (r * κ) → R`. -/
@[expose] def packT {R : Type*} {r κ : ℕ} (t : Fin r → Fin κ → R) : Fin (r * κ) → R :=
  fun idx => let p := finProdFinEquiv.symm idx; t p.1 p.2

/-- Unpack `Fin (r * κ) → R` into `r` inner commitments `Fin κ → R`. -/
@[expose] def unpackT {R : Type*} {r κ : ℕ} (tv : Fin (r * κ) → R) : Fin r → Fin κ → R :=
  fun i row => tv (finProdFinEquiv (i, row))

/-- `unpackT` recovers `t` from `packT t`. -/
@[simp] theorem unpackT_packT {R : Type*} {r κ : ℕ} (t : Fin r → Fin κ → R) :
    unpackT (packT t) = t := by
  funext i row; simp only [unpackT, packT, Equiv.symm_apply_apply]

private theorem two_le_of_one_lt_pow {b d Q : ℕ} (hQ1 : 1 < Q) (hQ : Q ≤ b ^ d) : 2 ≤ b := by
  by_contra h
  have hb : b ≤ 1 := by omega
  have hp : b ^ d ≤ 1 ^ d := Nat.pow_le_pow_left hb d
  rw [one_pow] at hp
  omega

/-- Parameters for one LaBRADOR `r → 1` folding reduction over `spec`. Note that `2 ≤ b₁`,
`1 ≤ d₁`, `2 ≤ b₂`, and `1 ≤ d₂` follow automatically from `hQ₁`, `hQ₂`, and
`spec.one_lt_modulus`. -/
structure LabradorFoldParams (spec : SplittingRingSpec) (r : ℕ) where
  /-- Inner Ajtai commitment rank `κ`. -/
  κ : ℕ
  /-- First outer commitment rank `κ₁` (for `decomp_{b₁}(t)`). -/
  κ₁ : ℕ
  /-- Second outer commitment rank `κ₂` (for `decomp_{b₂}(g, h)`). -/
  κ₂ : ℕ
  /-- Base for decomposing inner commitments `t`. -/
  b₁ : ℕ
  /-- Digit count for decomposing inner commitments `t`. -/
  d₁ : ℕ
  /-- Base for decomposing garbage polynomials `(g, h)`. -/
  b₂ : ℕ
  /-- Digit count for decomposing garbage polynomials `(g, h)`. -/
  d₂ : ℕ
  /-- Base for decomposing folded witness `z`. -/
  bz : ℕ
  /-- Limb count for decomposing folded witness `z`. -/
  dz : ℕ
  /-- Number of JL projection rows. -/
  mJl : ℕ
  /-- Number of independent `ψ` random linear combination repetitions. -/
  ℓψ : ℕ
  /-- Honest input witness `ℓ₂` bound. -/
  βHon : ℕ
  /-- `b₁^{d₁}` covers `spec.modulus`. -/
  hQ₁ : spec.modulus ≤ b₁ ^ d₁
  /-- Digits in `[0, b₁ - 1]` are centered modulo `spec.modulus`. -/
  hc₁ : 2 * (b₁ - 1) ≤ spec.modulus
  /-- `b₂^{d₂}` covers `spec.modulus`. -/
  hQ₂ : spec.modulus ≤ b₂ ^ d₂
  /-- Digits in `[0, b₂ - 1]` are centered modulo `spec.modulus`. -/
  hc₂ : 2 * (b₂ - 1) ≤ spec.modulus
  /-- Positive base `bz ≥ 1` for balanced `z`-limb decomposition. -/
  hbz : 1 ≤ bz
  /-- Positive limb count `dz ≥ 1`. -/
  hdz : 1 ≤ dz
  /-- Honest folded `z` limbs are centered modulo `spec.modulus`. -/
  hcz : 2 * Radix.intDecompLimbBound bz dz (59 * (Nat.sqrt (r - 1) + 1) * βHon) ≤ spec.modulus

/-- Two-tier Ajtai commitment matrices `(A, B, C)` for one LaBRADOR folding level. -/
structure LabradorFoldCRS (spec : SplittingRingSpec) {r : ℕ} (n : ℕ)
    (fp : LabradorFoldParams spec r) where
  /-- Inner commitment matrix `A ∈ R_Q^{κ × n}`. -/
  matA : Matrix (Fin fp.κ) (Fin n) spec.Ring
  /-- Outer commitment matrix `B` for decomposed `t`. -/
  matB : Matrix (Fin fp.κ₁) (Fin (r * fp.κ * fp.d₁)) spec.Ring
  /-- Outer commitment matrix `C` for decomposed `(g, h)`. -/
  matC : Matrix (Fin fp.κ₂) (Fin ((r * r + r * r) * fp.d₂)) spec.Ring

/-- Decomposed folded opening `(zLimbs, tLimbs, ghLimbs)` produced by one folding round. -/
structure FoldedOpening {spec : SplittingRingSpec} {r : ℕ} (n : ℕ)
    (fp : LabradorFoldParams spec r) where
  /-- Base-`bz` limbs of the folded vector `z = ∑ ℓ, bz^ℓ z^{(ℓ)}`. -/
  zLimbs : Fin fp.dz → Fin n × Fin 64 → ℤ
  /-- Base-`b₁` limbs of the inner commitments `t`. -/
  tLimbs : Fin (r * fp.κ * fp.d₁) × Fin 64 → ℤ
  /-- Base-`b₂` limbs of the garbage matrices `(g, h)`. -/
  ghLimbs : Fin ((r * r + r * r) * fp.d₂) × Fin 64 → ℤ

/-- Recomposed `t : Fin r → Fin κ → spec.Ring` from a `tLimbs` integer vector. -/
@[expose] def tOfLimbs (spec : SplittingRingSpec) {r κ : ℕ} (b₁ d₁ : ℕ)
    (tLimbs : Fin (r * κ * d₁) × Fin 64 → ℤ) : Fin r → Fin κ → spec.Ring :=
  unpackT (recompRingVec spec b₁ d₁ (liftIntVec spec tLimbs))

/-- Recomposed `g : Fin r → Fin r → spec.Ring` from a `ghLimbs` integer vector. -/
@[expose] def gOfLimbs (spec : SplittingRingSpec) {r : ℕ} (b₂ d₂ : ℕ)
    (ghLimbs : Fin ((r * r + r * r) * d₂) × Fin 64 → ℤ) : Fin r → Fin r → spec.Ring :=
  unpackG (recompRingVec spec b₂ d₂ (liftIntVec spec ghLimbs))

/-- Recomposed `h : Fin r → Fin r → spec.Ring` from a `ghLimbs` integer vector. -/
@[expose] def hOfLimbs (spec : SplittingRingSpec) {r : ℕ} (b₂ d₂ : ℕ)
    (ghLimbs : Fin ((r * r + r * r) * d₂) × Fin 64 → ℤ) : Fin r → Fin r → spec.Ring :=
  unpackH (recompRingVec spec b₂ d₂ (liftIntVec spec ghLimbs))

/-! ### 4. JL Projection, `ψ`/`ω` Aggregation, Honest Prover, and Verification -/

private theorem sum_rotate3 {α β γ M : Type*} [AddCommMonoid M]
    [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- Centered modular JL projection `p_row = (⟨Π_row, flattenWit sInt⟩ : ZMod Q).valMinAbs`. -/
@[expose] def jlProject (spec : SplittingRingSpec) {r n mJl : ℕ}
    (Ω : JLSeed mJl (r * (n * 64))) (sInt : Fin r → Fin n × Fin 64 → ℤ) : Fin mJl → ℤ :=
  fun row => ((∑ j, jlMatOfSeed Ω row j * flattenWit sInt j : ℤ) : ZMod spec.modulus).valMinAbs

/-- Ring-vector linear form encoding JL row `row` via the `σ_{-1}` conjugation automorphism
`galoisAutomorph (2 * 64 - 1)`. -/
@[expose] def jlRowPhi (spec : SplittingRingSpec) {r n mJl : ℕ}
    (Ω : JLSeed mJl (r * (n * 64))) (row : Fin mJl) : Fin r → Fin n → spec.Ring :=
  fun i col => galoisAutomorph (2 * 64 - 1) (by decide)
    (spec.ofIntPoly fun k => jlMatOfSeed Ω row (witIndexEquiv r n (i, (col, k))))

/-- Constant coefficient of `evalLin (jlRowPhi Ω row) s` equals the `row`-th JL dot product. -/
theorem constCoeff_jlRowPhi_eq (spec : SplittingRingSpec) {r n mJl : ℕ}
    (Ω : JLSeed mJl (r * (n * 64))) (row : Fin mJl) (sInt : Fin r → Fin n × Fin 64 → ℤ) :
    (evalLin (jlRowPhi spec Ω row) (fun i => liftIntVec spec (sInt i))).coeffs 0 =
      ((∑ j, jlMatOfSeed Ω row j * flattenWit sInt j : ℤ) : ZMod spec.modulus) := by
  simp only [evalLin, dotProduct, jlRowPhi, liftIntVec, Negacyclic.coeffs_sum, Finset.sum_apply,
    coeffs_zero_galoisAutomorph_conj_mul, SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly,
    Int.coe_castRingHom]
  rw [← (witIndexEquiv r n).sum_comp]
  simp only [flattenWit, Equiv.symm_apply_apply, Fintype.sum_prod_type, Int.cast_sum, Int.cast_mul]

/-- One random-linear-combination row for `ψ`-aggregation over `Fin spec.minPrime`. -/
abbrev PsiRow (spec : SplittingRingSpec) (K mJl : ℕ) : Type :=
  Fin (K + mJl) → Fin spec.minPrime

/-- `ℓψ`-fold `ψ`-aggregation challenge matrix. -/
abbrev PsiChal (spec : SplittingRingSpec) (ℓψ K mJl : ℕ) : Type :=
  Fin ℓψ → PsiRow spec K mJl

/-- Full-ring `ω`-aggregation random-linear-combination vector over `LabChallenge`. -/
abbrev OmegaChal (L ℓψ : ℕ) : Type :=
  Fin (L + ℓψ) → LabChallenge

/-- Single-row `ψ`-aggregated quadratic coefficients batching the `K` constant-term constraints. -/
@[expose] def psiAggA {spec : SplittingRingSpec} {r n L K mJl : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (v : PsiRow spec K mJl) :
    Fin r → Fin r → spec.Ring := fun i j =>
  ∑ k : Fin K, ((v (Fin.castAdd mJl k)).val : ZMod spec.modulus) • stmt.a' k i j

/-- Single-row `ψ`-aggregated linear coefficients batching the `K` constant-term and `mJl` JL
constraints via a random linear combination over `Fin spec.minPrime`. -/
@[expose] def psiAggPhi {spec : SplittingRingSpec} {r n L K mJl : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (v : PsiRow spec K mJl) : Fin r → Fin n → spec.Ring := fun i col =>
  (∑ k : Fin K, ((v (Fin.castAdd mJl k)).val : ZMod spec.modulus) • stmt.φ' k i col) +
  (∑ row : Fin mJl, ((v (Fin.natAdd K row)).val : ZMod spec.modulus) •
    jlRowPhi spec Ω row i col)

/-- Expected constant coefficient of one `ψ`-aggregated polynomial `b''_t`. -/
@[expose] def psiAggTarget {spec : SplittingRingSpec} {r n L K mJl : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (p : Fin mJl → ℤ) (v : PsiRow spec K mJl) :
    ZMod spec.modulus :=
  (∑ k : Fin K, ((v (Fin.castAdd mJl k)).val : ZMod spec.modulus) * stmt.b' k) +
  (∑ row : Fin mJl, ((v (Fin.natAdd K row)).val : ZMod spec.modulus) *
    (p row : ZMod spec.modulus))

/-- Linearity of `evalConstraint` under a single row of `ψ`-aggregation. -/
theorem evalConstraint_psiAgg {spec : SplittingRingSpec} {r n L K mJl : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (v : PsiRow spec K mJl) (s : Fin r → Fin n → spec.Ring) :
    evalConstraint (psiAggA stmt v) (psiAggPhi stmt Ω v) s =
      (∑ k : Fin K, ((v (Fin.castAdd mJl k)).val : ZMod spec.modulus) •
        evalConstraint (stmt.a' k) (stmt.φ' k) s) +
      (∑ row : Fin mJl, ((v (Fin.natAdd K row)).val : ZMod spec.modulus) •
        evalLin (jlRowPhi spec Ω row) s) := by
  have hQ : evalQuad (psiAggA stmt v) s s =
      ∑ k : Fin K, ((v (Fin.castAdd mJl k)).val : ZMod spec.modulus) •
        evalQuad (stmt.a' k) s s := by
    simp only [evalQuad, psiAggA, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
    exact sum_rotate3 _
  have hL : evalLin (psiAggPhi stmt Ω v) s =
      (∑ k : Fin K, ((v (Fin.castAdd mJl k)).val : ZMod spec.modulus) • evalLin (stmt.φ' k) s) +
      (∑ row : Fin mJl, ((v (Fin.natAdd K row)).val : ZMod spec.modulus) •
        evalLin (jlRowPhi spec Ω row) s) := by
    simp only [evalLin, dotProduct, psiAggPhi, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      smul_mul_assoc, Finset.smul_sum]
    exact congrArg₂ (· + ·) (sum_rotate3 _) (sum_rotate3 _)
  simp only [evalConstraint, hQ, hL, smul_add, Finset.sum_add_distrib, add_assoc]

/-- `ω`-aggregated quadratic coefficients batching `L` full-ring constraints and `ℓψ` `ψ`-rows. -/
@[expose] def omegaAggA {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (ψ : PsiChal spec ℓψ K mJl)
    (ω : OmegaChal L ℓψ) : Fin r → Fin r → spec.Ring := fun i j =>
  (∑ f : Fin L, (ω (Fin.castAdd ℓψ f)).toRing spec * stmt.a f i j) +
  (∑ t : Fin ℓψ, (ω (Fin.natAdd L t)).toRing spec * psiAggA stmt (ψ t) i j)

/-- `ω`-aggregated linear coefficients batching `L` full-ring constraints and `ℓψ` `ψ`-rows. -/
@[expose] def omegaAggPhi {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (ψ : PsiChal spec ℓψ K mJl) (ω : OmegaChal L ℓψ) : Fin r → Fin n → spec.Ring := fun i col =>
  (∑ f : Fin L, (ω (Fin.castAdd ℓψ f)).toRing spec * stmt.φ f i col) +
  (∑ t : Fin ℓψ, (ω (Fin.natAdd L t)).toRing spec * psiAggPhi stmt Ω (ψ t) i col)

/-- `ω`-aggregated full-ring target `b_agg`. -/
@[expose] def omegaAggB {spec : SplittingRingSpec} {r n L K ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (bpp : Fin ℓψ → spec.Ring)
    (ω : OmegaChal L ℓψ) : spec.Ring :=
  (∑ f : Fin L, (ω (Fin.castAdd ℓψ f)).toRing spec * stmt.b f) +
  (∑ t : Fin ℓψ, (ω (Fin.natAdd L t)).toRing spec * bpp t)

/-- Linearity of `evalConstraint` under vector `ω`-aggregation. -/
theorem evalConstraint_omegaAgg {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (Ω : JLSeed mJl (r * (n * 64)))
    (ψ : PsiChal spec ℓψ K mJl) (ω : OmegaChal L ℓψ) (s : Fin r → Fin n → spec.Ring) :
    evalConstraint (omegaAggA stmt ψ ω) (omegaAggPhi stmt Ω ψ ω) s =
      (∑ f : Fin L, (ω (Fin.castAdd ℓψ f)).toRing spec *
        evalConstraint (stmt.a f) (stmt.φ f) s) +
      (∑ t : Fin ℓψ, (ω (Fin.natAdd L t)).toRing spec *
        evalConstraint (psiAggA stmt (ψ t)) (psiAggPhi stmt Ω (ψ t)) s) := by
  have hQ : evalQuad (omegaAggA stmt ψ ω) s s =
      (∑ f : Fin L, (ω (Fin.castAdd ℓψ f)).toRing spec * evalQuad (stmt.a f) s s) +
      (∑ t : Fin ℓψ, (ω (Fin.natAdd L t)).toRing spec *
        evalQuad (psiAggA stmt (ψ t)) s s) := by
    simp only [evalQuad, omegaAggA, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact congrArg₂ (· + ·) (sum_rotate3 _) (sum_rotate3 _)
  have hL : evalLin (omegaAggPhi stmt Ω ψ ω) s =
      (∑ f : Fin L, (ω (Fin.castAdd ℓψ f)).toRing spec * evalLin (stmt.φ f) s) +
      (∑ t : Fin ℓψ, (ω (Fin.natAdd L t)).toRing spec *
        evalLin (psiAggPhi stmt Ω (ψ t)) s) := by
    simp only [evalLin, dotProduct, omegaAggPhi, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact congrArg₂ (· + ·) (sum_rotate3 _) (sum_rotate3 _)
  simp only [evalConstraint, hQ, hL, mul_add, Finset.sum_add_distrib]
  ring

/-- Honest inner commitments `t_i = A *ᵥ s_i`. -/
@[expose] def honestT {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (wit : PrincipalRelationWit r n) : Fin r → Fin fp.κ → spec.Ring :=
  fun i => crs.matA *ᵥ wit.toRing spec i

/-- Honest base-`b₁` decomposition of `t`. -/
@[expose] def honestTLimbs {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (wit : PrincipalRelationWit r n) : Fin (r * fp.κ * fp.d₁) × Fin 64 → ℤ :=
  decompRingVec spec fp.b₁ fp.d₁ (packT (honestT crs wit))

/-- Honest first outer commitment `u₁ = B *ᵥ decomp_{b₁}(t)`. -/
@[expose] def honestU1 {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (wit : PrincipalRelationWit r n) : Fin fp.κ₁ → spec.Ring :=
  crs.matB *ᵥ liftIntVec spec (honestTLimbs crs wit)

/-- Honest `ℓψ`-tuple of `ψ`-aggregated full-ring polynomials `b''` (sent unmasked). -/
@[expose] def honestBpp {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (wit : PrincipalRelationWit r n)
    (Ω : JLSeed mJl (r * (n * 64))) (ψ : PsiChal spec ℓψ K mJl) : Fin ℓψ → spec.Ring := fun t =>
  evalConstraint (psiAggA stmt (ψ t)) (psiAggPhi stmt Ω (ψ t)) (wit.toRing spec)

/-- Honest cross-inner-product garbage matrix `g_{i,j} = ⟨s_i, s_j⟩`. -/
@[expose] def honestG (spec : SplittingRingSpec) {r n : ℕ}
    (wit : PrincipalRelationWit r n) : Fin r → Fin r → spec.Ring :=
  fun i j => wit.toRing spec i ⬝ᵥ wit.toRing spec j

/-- Honest linear garbage matrix `h_{i,j} = ⟨φ_agg i, s_j⟩`. -/
@[expose] def honestH {spec : SplittingRingSpec} {r n : ℕ}
    (φAgg : Fin r → Fin n → spec.Ring) (wit : PrincipalRelationWit r n) :
    Fin r → Fin r → spec.Ring :=
  fun i j => φAgg i ⬝ᵥ wit.toRing spec j

/-- Honest base-`b₂` decomposition of `(g, h)`. -/
@[expose] def honestGHLimbs {spec : SplittingRingSpec} {r n : ℕ}
    (fp : LabradorFoldParams spec r) (φAgg : Fin r → Fin n → spec.Ring)
    (wit : PrincipalRelationWit r n) : Fin ((r * r + r * r) * fp.d₂) × Fin 64 → ℤ :=
  decompRingVec spec fp.b₂ fp.d₂ (packGH (honestG spec wit) (honestH φAgg wit))

/-- Honest second outer commitment `u₂ = C *ᵥ decomp_{b₂}(g, h)`. -/
@[expose] def honestU2 {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (φAgg : Fin r → Fin n → spec.Ring) (wit : PrincipalRelationWit r n) :
    Fin fp.κ₂ → spec.Ring :=
  crs.matC *ᵥ liftIntVec spec (honestGHLimbs fp φAgg wit)

/-- Honest folded integer witness `z = ∑ i, c_i • s_i`. -/
@[expose] def honestZInt {r n : ℕ} (c : Fin r → LabChallenge)
    (sInt : Fin r → Fin n × Fin 64 → ℤ) : Fin n × Fin 64 → ℤ :=
  ∑ i : Fin r, ringMulVec (c i).val (sInt i)

/-- Honest decomposed folded opening `(decompZ z, decomp t, decomp (g, h))`. -/
@[expose] def honestOpening {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (φAgg : Fin r → Fin n → spec.Ring) (wit : PrincipalRelationWit r n)
    (c : Fin r → LabChallenge) : FoldedOpening n fp where
  zLimbs := decompZ fp.bz fp.dz (honestZInt c wit.sInt)
  tLimbs := honestTLimbs crs wit
  ghLimbs := honestGHLimbs fp φAgg wit

/-- Verifier check on the JL projection vector `p`: squared norm `≤ bpSq` and centered mod `Q`. -/
@[expose] def jlCheckOk (spec : SplittingRingSpec) {mJl : ℕ} (bpSq : ℕ) (p : Fin mJl → ℤ) : Prop :=
  (∑ row : Fin mJl, p row ^ 2) ≤ (bpSq : ℤ) ∧ ∀ row, 2 * |p row| ≤ (spec.modulus : ℤ)

/-- Verifier check on all `ℓψ` `ψ`-aggregated polynomials `b''_t`. -/
@[expose] def psiCheckOk {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    (stmt : PrincipalRelationStmt spec r n L K) (p : Fin mJl → ℤ)
    (ψ : PsiChal spec ℓψ K mJl) (bpp : Fin ℓψ → spec.Ring) : Prop :=
  ∀ t : Fin ℓψ, (bpp t).coeffs 0 = psiAggTarget stmt p (ψ t)

/-- The 7 algebraic ring-level verification equations of a 1-round LaBRADOR folded opening. -/
@[expose] def FoldedOpening.AlgValid {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (u₁ : Fin fp.κ₁ → spec.Ring) (u₂ : Fin fp.κ₂ → spec.Ring)
    (α : Fin r → Fin r → spec.Ring) (φAgg : Fin r → Fin n → spec.Ring) (bAgg : spec.Ring)
    (c : Fin r → LabChallenge) (op : FoldedOpening n fp) : Prop :=
  let z := liftIntVec spec (recompZInt fp.bz op.zLimbs)
  let t := tOfLimbs spec fp.b₁ fp.d₁ op.tLimbs
  let g := gOfLimbs spec fp.b₂ fp.d₂ op.ghLimbs
  let h := hOfLimbs spec fp.b₂ fp.d₂ op.ghLimbs
  crs.matB *ᵥ liftIntVec spec op.tLimbs = u₁ ∧
  crs.matC *ᵥ liftIntVec spec op.ghLimbs = u₂ ∧
  crs.matA *ᵥ z = ∑ i : Fin r, (c i).toRing spec • t i ∧
  (∀ i j : Fin r, g i j = g j i) ∧
  (∑ i : Fin r, ∑ j : Fin r, α i j * g i j) + (∑ i : Fin r, h i i) = bAgg ∧
  (∑ i : Fin r, (c i).toRing spec • φAgg i) ⬝ᵥ z =
    ∑ i : Fin r, ∑ j : Fin r, (c i).toRing spec * (c j).toRing spec * h i j ∧
  z ⬝ᵥ z = ∑ i : Fin r, ∑ j : Fin r, (c i).toRing spec * (c j).toRing spec * g i j

/-! ### 5. 1-Round Completeness (Algebraic, Norm, and JL Markov Upper Tail) -/

/-- Honest `jlProject` is always coordinatewise centered modulo `spec.modulus`. -/
theorem jlProject_centered (spec : SplittingRingSpec) {r n mJl : ℕ}
    (Ω : JLSeed mJl (r * (n * 64))) (sInt : Fin r → Fin n × Fin 64 → ℤ) (row : Fin mJl) :
    2 * |jlProject spec Ω sInt row| ≤ (spec.modulus : ℤ) :=
  two_mul_abs_valMinAbs_le _

/-- Honest `b''` always passes `psiCheckOk` for any valid Principal Relation witness. -/
theorem honest_psiCheckOk {spec : SplittingRingSpec} {r n L K mJl ℓψ : ℕ}
    {stmt : PrincipalRelationStmt spec r n L K} {wit : PrincipalRelationWit r n}
    (hrel : principalRelation spec stmt wit)
    (Ω : JLSeed mJl (r * (n * 64))) (ψ : PsiChal spec ℓψ K mJl) :
    psiCheckOk stmt (jlProject spec Ω wit.sInt) ψ (honestBpp stmt wit Ω ψ) := fun t => by
  rcases hrel with ⟨_, hct, _, _⟩
  simp only [honestBpp, evalConstraint_psiAgg, Negacyclic.coeffs_add, Negacyclic.coeffs_sum,
    Negacyclic.coeffs_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    psiAggTarget]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [hct k]
  · refine Finset.sum_congr rfl fun row _ => congrArg _ ?_
    exact (constCoeff_jlRowPhi_eq spec Ω row wit.sInt).trans (ZMod.coe_valMinAbs _).symm

/-- One-round algebraic completeness: for every valid witness and every challenge tuple
`(Ω, ψ, ω, c)`, `honestOpening` satisfies all 7 algebraic folding checks. -/
theorem honest_opening_algValid {spec : SplittingRingSpec} {r n L K : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    {stmt : PrincipalRelationStmt spec r n L K} {wit : PrincipalRelationWit r n}
    (hrel : principalRelation spec stmt wit)
    (Ω : JLSeed fp.mJl (r * (n * 64))) (ψ : PsiChal spec fp.ℓψ K fp.mJl)
    (ω : OmegaChal L fp.ℓψ) (c : Fin r → LabChallenge) :
    (honestOpening crs (omegaAggPhi stmt Ω ψ ω) wit c).AlgValid crs
      (honestU1 crs wit) (honestU2 crs (omegaAggPhi stmt Ω ψ ω) wit)
      (omegaAggA stmt ψ ω) (omegaAggPhi stmt Ω ψ ω)
      (omegaAggB stmt (honestBpp stmt wit Ω ψ) ω) c := by
  rcases hrel with ⟨hfull, _, _, _⟩
  have hz : liftIntVec spec (recompZInt fp.bz (decompZ fp.bz fp.dz (honestZInt c wit.sInt))) =
      ∑ i : Fin r, (c i).toRing spec • wit.toRing spec i := by
    rw [recompZInt_decompZ fp.bz fp.hdz, honestZInt, liftIntVec_sum]
    exact Finset.sum_congr rfl fun i _ => liftIntVec_ringMulVec spec (c i).val (wit.sInt i)
  have ht : tOfLimbs spec fp.b₁ fp.d₁ (honestTLimbs crs wit) = honestT crs wit := by
    simp only [tOfLimbs, honestTLimbs, recompRingVec_decompRingVec spec fp.hQ₁, unpackT_packT]
  have hg : gOfLimbs spec fp.b₂ fp.d₂ (honestGHLimbs fp (omegaAggPhi stmt Ω ψ ω) wit) =
      honestG spec wit := by
    simp only [gOfLimbs, honestGHLimbs, recompRingVec_decompRingVec spec fp.hQ₂, unpackG_packGH]
  have hh : hOfLimbs spec fp.b₂ fp.d₂ (honestGHLimbs fp (omegaAggPhi stmt Ω ψ ω) wit) =
      honestH (omegaAggPhi stmt Ω ψ ω) wit := by
    simp only [hOfLimbs, honestGHLimbs, recompRingVec_decompRingVec spec fp.hQ₂, unpackH_packGH]
  dsimp only [FoldedOpening.AlgValid, honestOpening]
  rw [hz, ht, hg, hh]
  refine ⟨rfl, rfl, ?_, fun i j => dotProduct_comm _ _, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => Matrix.mulVec_smul crs.matA _ _
  · change evalConstraint (omegaAggA stmt ψ ω) (omegaAggPhi stmt Ω ψ ω) (wit.toRing spec) = _
    rw [evalConstraint_omegaAgg, omegaAggB]
    dsimp only [honestBpp]
    congr 1
    exact Finset.sum_congr rfl fun f _ => by rw [hfull f]
  · simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_assoc, honestH, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_assoc, honestG, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Honest folded witness `z = ∑ i, c_i • s_i` satisfies `‖z‖₂² ≤ r * 59² * β²` and
`∀ p, |z p| ≤ 59 * (Nat.sqrt (r - 1) + 1) * β` for every `c : Fin r → LabChallenge`. -/
theorem honest_zInt_bounds {r n β : ℕ} (c : Fin r → LabChallenge)
    {wit : PrincipalRelationWit r n} (hβ : wit.totalEll2Sq ≤ (β : ℤ) ^ 2) :
    polyVecEll2Sq (honestZInt c wit.sInt) ≤ (r : ℤ) * 59 ^ 2 * (β : ℤ) ^ 2 ∧
    ∀ p : Fin n × Fin 64,
      |honestZInt c wit.sInt p| ≤ ((59 * (Nat.sqrt (r - 1) + 1) * β : ℕ) : ℤ) := by
  have hsq : polyVecEll2Sq (honestZInt c wit.sInt) ≤ (r : ℤ) * 59 ^ 2 * (β : ℤ) ^ 2 := by
    calc polyVecEll2Sq (honestZInt c wit.sInt)
        ≤ (r : ℤ) * ∑ i : Fin r, polyVecEll2Sq (ringMulVec (c i).val (wit.sInt i)) :=
          polyVecEll2Sq_sum_le _
      _ ≤ (r : ℤ) * ∑ i : Fin r, (59 : ℤ) ^ 2 * polyVecEll2Sq (wit.sInt i) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Int.natCast_nonneg r)
          have h1 := ringMulVec_ell2Sq_le (c i).val (wit.sInt i)
          rwa [(challengeC193114_norms (c i).property).1] at h1
      _ = (r : ℤ) * 59 ^ 2 * wit.totalEll2Sq := by
          rw [← Finset.mul_sum, PrincipalRelationWit.totalEll2Sq, mul_assoc]
      _ ≤ (r : ℤ) * 59 ^ 2 * (β : ℤ) ^ 2 := mul_le_mul_of_nonneg_left hβ (by positivity)
  refine ⟨hsq, fun p => abs_le_of_polyVecEll2Sq_le (hsq.trans ?_) p⟩
  have hr : (r : ℤ) ≤ ((Nat.sqrt (r - 1) + 1 : ℕ) : ℤ) ^ 2 := by
    have hsq : r ≤ (Nat.sqrt (r - 1) + 1) ^ 2 := by
      have hlt : r - 1 < (Nat.sqrt (r - 1) + 1) ^ 2 := by
        simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (r - 1)
      omega
    exact_mod_cast hsq
  calc (r : ℤ) * 59 ^ 2 * (β : ℤ) ^ 2
      ≤ ((Nat.sqrt (r - 1) + 1 : ℕ) : ℤ) ^ 2 * 59 ^ 2 * (β : ℤ) ^ 2 := by gcongr
    _ = ((59 * (Nat.sqrt (r - 1) + 1) * β : ℕ) : ℤ) ^ 2 := by push_cast; ring

/-- Explicit honest per-limb `ℓ_∞` bound for `zLimbs` (using `Nat.sqrt (r - 1) + 1 = ⌈√r⌉` for
`r ≥ 1`). -/
@[expose] def LabradorFoldParams.zLimbInfBound {spec : SplittingRingSpec} {r : ℕ}
    (fp : LabradorFoldParams spec r) : ℕ :=
  Radix.intDecompLimbBound fp.bz fp.dz (59 * (Nat.sqrt (r - 1) + 1) * fp.βHon)

/-- Explicit honest total squared-`ℓ₂` bound for `(zLimbs, tLimbs, ghLimbs)`. -/
@[expose] def LabradorFoldParams.honestNextEll2Sq {spec : SplittingRingSpec} {r : ℕ}
    (fp : LabradorFoldParams spec r) (n : ℕ) : ℕ :=
  fp.dz * (n * 64 * fp.zLimbInfBound ^ 2) +
  r * fp.κ * fp.d₁ * 64 * (fp.b₁ - 1) ^ 2 +
  (r * r + r * r) * fp.d₂ * 64 * (fp.b₂ - 1) ^ 2

/-- Honest `zLimbs`, `tLimbs`, `ghLimbs` satisfy explicit `ℓ₂²` bounds and are centered mod `Q`. -/
theorem honest_opening_norm_and_center {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (φAgg : Fin r → Fin n → spec.Ring) {wit : PrincipalRelationWit r n}
    (hβ : wit.totalEll2Sq ≤ (fp.βHon : ℤ) ^ 2) (c : Fin r → LabChallenge) :
    let op := honestOpening crs φAgg wit c
    (∀ ℓ, polyVecEll2Sq (op.zLimbs ℓ) ≤ ((n * 64 * fp.zLimbInfBound ^ 2 : ℕ) : ℤ)) ∧
    polyVecEll2Sq op.tLimbs ≤ ((r * fp.κ * fp.d₁ * 64 * (fp.b₁ - 1) ^ 2 : ℕ) : ℤ) ∧
    polyVecEll2Sq op.ghLimbs ≤
      (((r * r + r * r) * fp.d₂ * 64 * (fp.b₂ - 1) ^ 2 : ℕ) : ℤ) ∧
    (∀ ℓ p, 2 * |op.zLimbs ℓ p| ≤ (spec.modulus : ℤ)) ∧
    (∀ p, 2 * |op.tLimbs p| ≤ (spec.modulus : ℤ)) ∧
    (∀ p, 2 * |op.ghLimbs p| ≤ (spec.modulus : ℤ)) := by
  have hb₁ : 1 ≤ fp.b₁ := le_trans (by decide) (two_le_of_one_lt_pow spec.one_lt_modulus fp.hQ₁)
  have hb₂ : 1 ≤ fp.b₂ := le_trans (by decide) (two_le_of_one_lt_pow spec.one_lt_modulus fp.hQ₂)
  have hzInf := (honest_zInt_bounds c hβ).2
  have hzl : ∀ ℓ p, |decompZ fp.bz fp.dz (honestZInt c wit.sInt) ℓ p| ≤
      (fp.zLimbInfBound : ℤ) := fun ℓ p =>
    Radix.intDecomp_abs_le fp.hbz fp.dz (59 * (Nat.sqrt (r - 1) + 1) * fp.βHon) (hzInf p) ℓ
  exact ⟨fun ℓ => polyVecEll2Sq_le_of_abs_le (hzl ℓ),
    decompRingVec_ell2Sq_le spec hb₁ _,
    decompRingVec_ell2Sq_le spec hb₂ _,
    fun ℓ p => (mul_le_mul_of_nonneg_left (hzl ℓ p) (by norm_num)).trans (by exact_mod_cast fp.hcz),
    fun p => (mul_le_mul_of_nonneg_left
      (decompRingVec_abs_le spec hb₁ _ p) (by norm_num)).trans (by exact_mod_cast fp.hc₁),
    fun p => (mul_le_mul_of_nonneg_left
      (decompRingVec_abs_le spec hb₂ _ p) (by norm_num)).trans (by exact_mod_cast fp.hc₂)⟩

/-- Total squared `ℓ₂` norm of the honest folded opening is at most `fp.honestNextEll2Sq n`. -/
theorem honest_opening_total_ell2Sq_le {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (φAgg : Fin r → Fin n → spec.Ring) {wit : PrincipalRelationWit r n}
    (hβ : wit.totalEll2Sq ≤ (fp.βHon : ℤ) ^ 2) (c : Fin r → LabChallenge) :
    let op := honestOpening crs φAgg wit c
    (∑ ℓ : Fin fp.dz, polyVecEll2Sq (op.zLimbs ℓ)) +
        polyVecEll2Sq op.tLimbs + polyVecEll2Sq op.ghLimbs ≤
      (fp.honestNextEll2Sq n : ℤ) := by
  obtain ⟨hZ, hT, hGH, _, _, _⟩ := honest_opening_norm_and_center crs φAgg hβ c
  have hsumZ : (∑ ℓ : Fin fp.dz, polyVecEll2Sq ((honestOpening crs φAgg wit c).zLimbs ℓ)) ≤
      ((fp.dz * (n * 64 * fp.zLimbInfBound ^ 2) : ℕ) : ℤ) := by
    refine (Finset.sum_le_sum fun ℓ _ => hZ ℓ).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  dsimp only [LabradorFoldParams.honestNextEll2Sq]
  push_cast at hsumZ hT hGH ⊢
  linarith

/-- One-round JL completeness (Markov upper tail): for any witness `sInt` with total squared
`ℓ₂` norm at most `β²` and any `0 < bpSq`, a uniform `Ω : JLSeed mJl (r * (n * 64))` passes
`jlCheckOk spec bpSq (jlProject spec Ω sInt)` with probability at least
`1 - (mJl / 2) * β² / bpSq` (derived directly from `modular_jl_upper_tail_markov`). -/
theorem honest_jlCheckOk_prob_ge (spec : SplittingRingSpec) {r n mJl bpSq β : ℕ}
    (hbp : 0 < bpSq) (sInt : Fin r → Fin n × Fin 64 → ℤ)
    (hs : (∑ i : Fin r, polyVecEll2Sq (sInt i)) ≤ (β : ℤ) ^ 2) :
    1 - ((mJl : ℝ) / 2) * (β : ℝ) ^ 2 / (bpSq : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (JLSeed mJl (r * (n * 64)))).toOuterMeasure
        {Ω | jlCheckOk spec bpSq (jlProject spec Ω sInt)}).toReal := by
  classical
  let N := r * (n * 64)
  let s := flattenWit sInt
  let passP : JLSeed mJl N → Prop := fun Ω => jlCheckOk spec bpSq (jlProject spec Ω sInt)
  let tailP : JLSeed mJl N → Prop := fun Ω =>
    (bpSq : ℝ) ≤ ∑ i : Fin mJl,
      (((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod spec.modulus).valMinAbs : ℝ) ^ 2
  have hC : (0 : ℝ) < Fintype.card (JLSeed mJl N) := Nat.cast_pos.mpr Fintype.card_pos
  have hbpR : (0 : ℝ) < (bpSq : ℝ) := Nat.cast_pos.mpr hbp
  have hsR : (∑ j : Fin N, (s j : ℝ) ^ 2) ≤ (β : ℝ) ^ 2 := by
    have hflat : (∑ j : Fin N, s j ^ 2) ≤ (β : ℤ) ^ 2 := by rwa [flattenWit_ell2Sq]
    have hcast : ((∑ j : Fin N, s j ^ 2 : ℤ) : ℝ) ≤ ((β : ℤ) ^ 2 : ℤ) := by exact_mod_cast hflat
    simpa only [Int.cast_sum, Int.cast_pow, Int.cast_natCast] using hcast
  have hmk := modular_jl_upper_tail_markov spec.modulus mJl N (bpSq : ℝ) s
  rw [jlMatrixPMF, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hmk
  have hsub : Finset.univ.filter (fun Ω => ¬ passP Ω) ⊆ Finset.univ.filter tailP := fun Ω hΩ => by
    have hΩ' : ¬ passP Ω := (Finset.mem_filter.mp hΩ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [passP, jlCheckOk, tailP] at hΩ' ⊢
    have hgt : (bpSq : ℤ) < ∑ row : Fin mJl, jlProject spec Ω sInt row ^ 2 :=
      lt_of_not_ge fun hle => hΩ' ⟨hle, jlProject_centered spec Ω sInt⟩
    have hleR : (bpSq : ℝ) ≤ ((∑ row : Fin mJl, jlProject spec Ω sInt row ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hgt.le
    simpa only [jlProject, jlMatOfSeed, s, Int.cast_sum, Int.cast_pow] using hleR
  have hfail_card : ((Finset.univ.filter fun Ω => ¬ passP Ω).card : ℝ) ≤
      ((Finset.univ.filter tailP).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hfail_le : ((Finset.univ.filter fun Ω => ¬ passP Ω).card : ℝ) /
      (Fintype.card (JLSeed mJl N) : ℝ) ≤ ((mJl : ℝ) / 2) * (β : ℝ) ^ 2 / (bpSq : ℝ) := by
    rw [le_div_iff₀ hbpR, mul_comm]
    have h1 : (bpSq : ℝ) * (((Finset.univ.filter fun Ω => ¬ passP Ω).card : ℝ) /
        (Fintype.card (JLSeed mJl N) : ℝ)) ≤
        (bpSq : ℝ) * (((Finset.univ.filter tailP).card : ℝ) /
          (Fintype.card (JLSeed mJl N) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfail_card hC.le) hbpR.le
    exact (h1.trans hmk).trans (mul_le_mul_of_nonneg_left hsR (by positivity))
  have hadd : ((Finset.univ.filter passP).card : ℝ) +
      ((Finset.univ.filter fun Ω => ¬ passP Ω).card : ℝ) =
      (Fintype.card (JLSeed mJl N) : ℝ) := by
    exact_mod_cast (by
      simpa only [Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) passP)
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hdiv : ((Finset.univ.filter passP).card : ℝ) / (Fintype.card (JLSeed mJl N) : ℝ) +
      ((Finset.univ.filter fun Ω => ¬ passP Ω).card : ℝ) /
        (Fintype.card (JLSeed mJl N) : ℝ) = 1 := by
    rw [← add_div, hadd, div_self hC.ne']
  change 1 - _ ≤ ((Finset.univ.filter passP).card : ℝ) / (Fintype.card (JLSeed mJl N) : ℝ)
  linarith

/-! ### 6. Non-Vacuity Witness over `lab62SplittingSpec` -/

-- Concrete 1-round folding witness over `lab62SplittingSpec` (`r = 1, n = 1, L = 1, K = 1`,
-- `mJl = 2, bpSq = 4, βHon = 1`) with nonzero unit witness `s = 1`, exercising
-- `honest_psiCheckOk`, `honest_opening_algValid`, `honest_opening_total_ell2Sq_le`, and
-- `honest_jlCheckOk_prob_ge` with strict `0 < 3 / 4 ≤ Pr[jlCheckOk]`.
private example (Ω : JLSeed 2 (1 * (1 * 64))) (ψ : PsiChal lab62SplittingSpec 1 1 2)
    (ω : OmegaChal 1 1) (c : Fin 1 → LabChallenge) :
    let spec := lab62SplittingSpec
    let fp : LabradorFoldParams spec 1 :=
      { κ := 1, κ₁ := 1, κ₂ := 1, b₁ := 2 ^ 16, d₁ := 4, b₂ := 2 ^ 16, d₂ := 4
        bz := 16, dz := 2, mJl := 2, ℓψ := 1, βHon := 1
        hQ₁ := by rw [lab62SplittingSpec_modulus]; decide
        hc₁ := by rw [lab62SplittingSpec_modulus]; decide
        hQ₂ := by rw [lab62SplittingSpec_modulus]; decide
        hc₂ := by rw [lab62SplittingSpec_modulus]; decide
        hbz := by decide, hdz := by decide
        hcz := by rw [lab62SplittingSpec_modulus]; decide }
    let crs : LabradorFoldCRS spec 1 fp :=
      { matA := 1, matB := fun _ _ => 1, matC := fun _ _ => 1 }
    let wit : PrincipalRelationWit 1 1 :=
      { sInt := fun _ p => if p.2 = 0 then 1 else 0 }
    let stmt : PrincipalRelationStmt spec 1 1 1 1 :=
      { a := fun _ _ _ => 1, φ := fun _ _ _ => 1, b := fun _ => 2
        a' := fun _ _ _ => 1, φ' := fun _ _ _ => 1, b' := fun _ => 2, β := 1 }
    let φAgg := omegaAggPhi stmt Ω ψ ω
    let op := honestOpening crs φAgg wit c
    psiCheckOk stmt (jlProject spec Ω wit.sInt) ψ (honestBpp stmt wit Ω ψ) ∧
    op.AlgValid crs (honestU1 crs wit) (honestU2 crs φAgg wit)
      (omegaAggA stmt ψ ω) φAgg (omegaAggB stmt (honestBpp stmt wit Ω ψ) ω) c ∧
    (∑ ℓ, polyVecEll2Sq (op.zLimbs ℓ)) + polyVecEll2Sq op.tLimbs + polyVecEll2Sq op.ghLimbs ≤
      (fp.honestNextEll2Sq 1 : ℤ) ∧
    (3 / 4 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (JLSeed 2 (1 * (1 * 64)))).toOuterMeasure
        {Ω' | jlCheckOk spec 4 (jlProject spec Ω' wit.sInt)}).toReal := by
  intro spec fp crs wit stmt φAgg op
  have hw1 : wit.toRing spec 0 0 = 1 := by
    ext k
    simp only [PrincipalRelationWit.toRing, liftIntVec, SplittingRingSpec.ofIntPoly,
      Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
      Negacyclic.coeffs_one, wit, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> simp
  have hnorm : wit.totalEll2Sq = 1 := by
    simp only [PrincipalRelationWit.totalEll2Sq, polyVecEll2Sq, wit, Fintype.sum_prod_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp
  have hrel : principalRelation spec stmt wit := by
    refine ⟨fun _ => ?_, fun _ => ?_, by rw [hnorm]; norm_num, fun _ p => ?_⟩
    · simp [evalConstraint, evalQuad, evalLin, dotProduct, stmt, hw1, one_add_one_eq_two]
    · simp [evalConstraint, evalQuad, evalLin, dotProduct, stmt, hw1, one_add_one_eq_two]
    · have hQ : (4096 : ℤ) < spec.modulus := by exact_mod_cast spec.modulus_gt_4096
      dsimp only [wit]
      split_ifs
      · norm_num; omega
      · simp
  refine ⟨honest_psiCheckOk hrel Ω ψ, honest_opening_algValid crs hrel Ω ψ ω c,
    honest_opening_total_ell2Sq_le crs φAgg hrel.2.2.1 c, ?_⟩
  have hjl := honest_jlCheckOk_prob_ge spec (mJl := 2) (bpSq := 4) (β := 1) (by decide)
    wit.sInt hrel.2.2.1
  exact (show (3 / 4 : ℝ) ≤ 1 - ((2 : ℕ) : ℝ) / 2 * ((1 : ℕ) : ℝ) ^ 2 / ((4 : ℕ) : ℝ) by
    norm_num).trans hjl

end Cslib.Crypto.Protocols.Labrador
