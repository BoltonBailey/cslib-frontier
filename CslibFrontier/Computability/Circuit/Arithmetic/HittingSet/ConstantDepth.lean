/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.HittingSet
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWGenerator
public import CslibFrontier.Computability.Circuit.Arithmetic.RootFormula
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearLowerBound
import CslibFrontier.Computability.Circuit.Arithmetic.CircuitLowerBound
import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import Mathlib.NumberTheory.Bertrand

/-!
# Finite hitting sets for constant-depth formulas and simple circuits

This module proves a finite hitting-set step toward deterministic polynomial identity testing for
constant-depth algebraic formulas and simple circuits over a field of characteristic zero:

1. **Hardness-to-hitting-set (`isHittingSet_generatorHittingSet_of_hard`):** if a multilinear
   polynomial `f` of degree at most `d` in `m` variables has no formula of product-depth `Δ + 2`
   with at most `SPFormula.rootCost (s * (2 ^ a * (a + 1) + 2)) d` nodes, and the blocks `S i ⊆ L`
   pairwise meet in at most `a` points, then `generatorHittingSet f S (s * d)` hits every
   `n`-variate polynomial computed by a formula of product-depth at most `Δ` with at most `s`
   nodes. This combines the hybrid argument (`exists_root_formula_of_generator_vanishing`, after
   [KabanetsImpagliazzo2004] and [ChouKumarSolomon2019, Lemma 7.1]) with formula root extraction
   (`SPFormula.exists_formula_of_root`, after [BhattacharjeeEtAl2025, Theorem 4.1]).
2. **Unconditional constant-depth hitting sets (`constantDepthHittingSet`):** instantiating `f`
   with iterated matrix multiplication `IMM_{ν,δ}` (`immFormula`) and `S` with a Reed–Solomon
   design (`ConstantDepthHittingSet.block`), and applying the lower bound
   `SPFormula.eventually_pow_lt_nodeCount_of_imm` of [LimayeSrinivasanTavenas2021], gives for
   every product-depth `Δ`, exponent `c`, and `t ≥ 1` (or real `ε > 0`), for all sufficiently
   large `n`, a noncomputably defined set of at most `2 ^ (n ^ (1 / t))` (or `2 ^ (n ^ ε)`) points
   hitting every nonzero polynomial computed by a formula of product-depth at most `Δ` with at
   most `n ^ c` nodes (`eventually_isHittingSet_constantDepthHittingSet`,
   `eventually_card_constantDepthHittingSet_le`,
   `eventually_isHittingSet_constantDepthHittingSet_rpow`), and at exponent `(c + 2)(2Δ + 1)` every
   simple circuit of product-depth at most `Δ` with at most `n ^ c` gates
   (`eventually_isHittingSet_constantDepthHittingSet_circuit`,
   `eventually_isHittingSet_constantDepthHittingSet_circuit_rpow`).

## Scope

The theorems here give hitting-set correctness and cardinality above an existential threshold in
`n`, with product-depth and size exponent fixed, using the explicit computable prime
`ConstantDepthHittingSet.prime` (matching `Cslib.bertrandPrime`) and base-`q` polynomial design
`ConstantDepthHittingSet.block`. The uniform native multi-tape subexponential-time hitting-set
generator and deterministic `SUBEXP` PIT theorems over `ℚ` for encoded constant-depth formulas and
simple circuits live in
`CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepthGenerator` and
`CslibFrontier.Computability.Circuit.Arithmetic.PIT.ConstantDepth`. Primary-source locator
verification and results-inventory registration remain tracked under #891.

## Main definitions

* `Cslib.Circuits.Arithmetic.constantDepthHittingSet`: the hitting set.
* `Cslib.Circuits.Arithmetic.ConstantDepthHittingSet.block`: the blocks of its generator.

## Main results

* `Cslib.Circuits.Arithmetic.isHittingSet_generatorHittingSet_of_hard`: hardness gives a hitting
  set for constant-depth formulas.
* `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet`: it hits
  constant-depth formulas of polynomial size.
* `Cslib.Circuits.Arithmetic.eventually_card_constantDepthHittingSet_le`: it has at most
  `2 ^ (n ^ (1 / t))` points.
* `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet_circuit`: it hits
  simple constant-depth circuits of polynomial size.
* `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet_rpow`,
  `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet_circuit_rpow`: both
  properties together, for every real `ε > 0`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], ECCC TR21-081 revision 1, Corollary 6 (printed p. 5)
  and §6, Lemma 18 (printed p. 13)
* [C.-N. Chou, M. Kumar, N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019], Theorem 2.3 and proof of Lemma 7.1 (arXiv:1803.05933v1,
  printed p. 3)
* [S. Bhattacharjee, M. Kumar, S. Rai, V. Ramanathan, R. Saptharishi, S. Saraf, *Closure under
  factorization from a result of Furstenberg*][BhattacharjeeEtAl2025], Theorems 4.1 and 6.1
  (arXiv:2506.23214v1, printed pp. 19–20; unrefereed preprint)
-/

/-! ## Hardness-to-hitting-set for constant-depth formulas -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

variable {K L : Type*} [Field K] [CharZero K] [Fintype L] [DecidableEq L] {m n : ℕ}

/-- `rootCost` is monotone in both arguments. -/
theorem SPFormula.rootCost_mono {s s' D D' : ℕ} (hs : s ≤ s') (hD : D ≤ D') :
    SPFormula.rootCost s D ≤ SPFormula.rootCost s' D' := by
  unfold SPFormula.rootCost
  gcongr

/-- **Hardness gives hitting sets for constant-depth formulas.** If the multilinear polynomial
`f`, of degree at most `d`, has no formula of product-depth at most `Δ + 2` with at most
`rootCost (s (2 ^ a (a + 1) + 2)) d` nodes, and the blocks `S i` pairwise meet in at most `a`
points, then `generatorHittingSet f S (s d)` hits every polynomial in `n` variables computed by
a formula of product-depth at most `Δ` with at most `s` nodes. -/
theorem isHittingSet_generatorHittingSet_of_hard {f : MvPolynomial (Fin m) K}
    (hmul : ∀ i, f.degreeOf i ≤ 1) {d : ℕ} (hd : f.totalDegree ≤ d)
    {S : Fin n → (Fin m ↪ L)} {a : ℕ}
    (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a) {Δ s : ℕ}
    (hhard : ∀ G : SPFormula K m, G.polynomial = f → G.productDepth ≤ Δ + 2 →
      SPFormula.rootCost (s * (2 ^ a * (a + 1) + 2)) d < G.nodeCount) :
    IsHittingSet (generatorHittingSet f S (s * d))
      {p | ∃ C : SPFormula K n, C.polynomial = p ∧ C.productDepth ≤ Δ ∧ C.nodeCount ≤ s} := by
  classical
  rintro _ ⟨C, rfl, hΔ, hs⟩ hC0
  by_cases hvan : aeval (nwGenerator f S) C.polynomial = 0
  · have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    obtain ⟨F, hFΔ, hFsize, hF0, hFroot⟩ :=
      exists_root_formula_of_generator_vanishing hmul hS hΔ hC0 hvan
    obtain ⟨G, hGf, hGΔ, hGsize⟩ := SPFormula.exists_formula_of_root hFΔ hF0 hFroot
    exact absurd (hGsize.trans (SPFormula.rootCost_mono
      (hFsize.trans (Nat.mul_le_mul_right _ hs)) hd)) (hhard G hGf hGΔ).not_ge
  · obtain ⟨x, hx, hne⟩ := exists_mem_generatorHittingSet_eval_ne_zero hd hvan
    refine ⟨x, image_subset_image (Fintype.piFinset_subset _ _ fun _ =>
      image_subset_image ?_) hx, hne⟩
    exact Finset.range_mono (Nat.succ_le_succ (Nat.mul_le_mul_right _ hs))

end Cslib.Circuits.Arithmetic

end

/-! ## Finite hitting sets for constant-depth formulas and simple circuits -/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

namespace ConstantDepthHittingSet

/-- The size `ν = 2 ^ ⌊⌊log₂ n⌋ / 8t⌋` of the matrices of the hard polynomial. -/
def dim (t n : ℕ) : ℕ :=
  2 ^ (Nat.log 2 n / (8 * t))

/-- `ν` is positive. -/
instance (t n : ℕ) : NeZero (dim t n) :=
  ⟨pow_ne_zero _ two_ne_zero⟩

/-- The number `δ = ⌊log₂ ⌊log₂ ν⌋⌋` of matrices of the hard polynomial. -/
def depth (t n : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 (dim t n))

/-- The number `m = δ ν²` of variables of the hard polynomial. -/
abbrev numVars (t n : ℕ) : ℕ :=
  depth t n * (dim t n * dim t n)

/-- The greatest prime at most `2 * max m 2`, matching `Cslib.bertrandPrime (max m 2)`:
the blocks lie in `Fin m × ZMod q` with `max m 2 < q ≤ 2 * max m 2`. -/
def prime (t n : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (2 * max (numVars t n) 2)

/-- `prime t n` is prime and lies in `(max m 2, 2 * max m 2]`, by Bertrand's postulate. -/
theorem prime_spec (t n : ℕ) :
    (prime t n).Prime ∧ max (numVars t n) 2 < prime t n ∧
      prime t n ≤ 2 * max (numVars t n) 2 := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (max (numVars t n) 2) (by omega)
  exact ⟨Nat.findGreatest_spec hle hp, hlt.trans_le (Nat.le_findGreatest hle hp),
    Nat.findGreatest_le _⟩

/-- `q` is prime. -/
instance (t n : ℕ) : Fact (prime t n).Prime :=
  ⟨(prime_spec t n).1⟩

/-- The `j`-th base-`q` digit of `i`, used as the degree-`j` coefficient of block `i`. -/
def coeffNat (t n i j : ℕ) : ℕ :=
  (i / prime t n ^ j) % prime t n

/-- The coefficients of the polynomial of degree less than `8t + 2` over `ZMod q` of block `i`:
the base-`q` digits of `i` in positions `0, …, 8t + 1`. -/
def coeffs (t n : ℕ) (i : Fin n) : Fin (8 * t + 2) → ZMod (prime t n) :=
  fun j => (coeffNat t n i j : ZMod (prime t n))

/-- The natural-number residue in `{0, …, q - 1}` of block `i`'s polynomial evaluated at `x`. -/
def blockY (t n i x : ℕ) : ℕ :=
  ((List.range (8 * t + 2)).map fun j => coeffNat t n i j * x ^ j).sum % prime t n

/-- The block `i` of the generator: the graph `x ↦ (x, p_i(x))` on the first `m` points of the
polynomial `p_i` with coefficients `coeffs t n i`, a set of the Reed–Solomon design
`rsDesign`. -/
def block (t n : ℕ) (i : Fin n) :
    Fin (numVars t n) ↪ Fin (numVars t n) × ZMod (prime t n) :=
  ⟨fun x => (x, ∑ j, coeffs t n i j * ((x : ℕ) : ZMod (prime t n)) ^ (j : ℕ)),
    fun _ _ h => (Prod.ext_iff.1 h).1⟩

/-- The `ZMod (prime t n)` coordinate of `block t n i x` has canonical residue `blockY t n i x`. -/
theorem block_snd_val (t n : ℕ) (i : Fin n) (x : Fin (numVars t n)) :
    (block t n i x).2.val = blockY t n i x := by
  have hsum : ∑ j : Fin (8 * t + 2), coeffNat t n i j * (x : ℕ) ^ (j : ℕ) =
      ((List.range (8 * t + 2)).map fun j => coeffNat t n i j * (x : ℕ) ^ j).sum := by
    rw [← Finset.sum_range (fun j => coeffNat t n i j * (x : ℕ) ^ j),
      ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  have hcast : (block t n i x).2 =
      ((((List.range (8 * t + 2)).map fun j => coeffNat t n i j * (x : ℕ) ^ j).sum : ℕ) :
        ZMod (prime t n)) := by
    rw [← hsum, Nat.cast_sum]
    change (∑ j : Fin (8 * t + 2), coeffs t n i j * ((x : ℕ) : ZMod (prime t n)) ^ (j : ℕ)) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [coeffs]
  rw [hcast, ZMod.val_natCast, blockY]

end ConstantDepthHittingSet

open ConstantDepthHittingSet in
/-- The finite set used in the constant-depth hitting theorems, formed from the values of the
Nisan–Wigderson generator of `IMM_{ν,δ}` on the Reed–Solomon blocks
`ConstantDepthHittingSet.block`, at the points of the grid
`{0, …, n ^ c δ} ^ (m q)`, with `ν = 2 ^ ⌊⌊log₂ n⌋ / 8t⌋`, `δ = ⌊log₂ ⌊log₂ ν⌋⌋`, `m = δ ν²` and
`q = ConstantDepthHittingSet.prime t n` (the greatest prime at most `2 * max m 2`). -/
noncomputable def constantDepthHittingSet (K : Type*) [Field K] (c t n : ℕ) :
    Finset (Fin n → K) :=
  generatorHittingSet (immFormula K (dim t n) (depth t n)).polynomial (block t n)
    (n ^ c * depth t n)

end Cslib.Circuits.Arithmetic

end

public section

namespace Cslib.Circuits.Arithmetic

open Filter Finset MvPolynomial ConstantDepthHittingSet

variable {t n : ℕ}

/-! ### Parameters -/

/-- `n < (2 ν) ^ 8t`. -/
private theorem lt_two_mul_dim_pow (ht : 1 ≤ t) (n : ℕ) : n < (2 * dim t n) ^ (8 * t) := by
  have hL := Nat.lt_mul_div_succ (Nat.log 2 n) (by omega : 0 < 8 * t)
  calc n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    _ ≤ 2 ^ ((Nat.log 2 n / (8 * t) + 1) * (8 * t)) :=
        Nat.pow_le_pow_right two_pos (by rw [mul_comm]; omega)
    _ = (2 * dim t n) ^ (8 * t) := by rw [pow_mul, dim, pow_succ, mul_comm]

/-- `δ + 1 ≤ ν`. -/
private theorem depth_succ_le_dim (t n : ℕ) : depth t n + 1 ≤ dim t n :=
  Nat.succ_le_of_lt ((Nat.log_le_self 2 _).trans_lt (Nat.log_lt_self 2 (NeZero.ne _)))

/-- `⌊log₂ n⌋ / 8t` grows without bound. -/
theorem ConstantDepthHittingSet.tendsto_log_div (ht : 1 ≤ t) :
    Tendsto (fun n => Nat.log 2 n / (8 * t)) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨2 ^ (8 * t * b), fun n hn => ?_⟩
  have hL : 8 * t * b ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hL)

/-- `ν` grows without bound. -/
private theorem tendsto_dim (ht : 1 ≤ t) : Tendsto (dim t) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) (tendsto_log_div ht)

/-- `max m 2 ≤ q`. -/
theorem ConstantDepthHittingSet.le_prime (t n : ℕ) : max (numVars t n) 2 ≤ prime t n :=
  (prime_spec t n).2.1.le

/-- `q ≤ 2 max m 2`, by Bertrand's postulate. -/
private theorem prime_le (t n : ℕ) : prime t n ≤ 2 * max (numVars t n) 2 :=
  (prime_spec t n).2.2

/-! ### The hard polynomial -/

/-- The hard polynomial is multilinear. -/
private theorem degreeOf_immFormula_le (K : Type*) [Field K] (t n : ℕ)
    (v : Fin (numVars t n)) :
    (immFormula K (dim t n) (depth t n)).polynomial.degreeOf v ≤ 1 :=
  (isSetMultilinear_immFormula (K := K) (dim t n)).isSetMultilinear_polynomial.degreeOf_le_one v

/-- The hard polynomial has total degree at most `δ`. -/
private theorem totalDegree_immFormula_le (K : Type*) [Field K] (t n : ℕ) :
    (immFormula K (dim t n) (depth t n)).polynomial.totalDegree ≤ depth t n := by
  have := (isSetMultilinear_immFormula (K := K) (d := depth t n)
    (dim t n)).isSetMultilinear_polynomial.totalDegree_le
  simpa using this

/-! ### Hardness -/

/-- The size bound of the hardness hypothesis is at most `ν ^ (64 t c + 7)` once `ν` is large. -/
private theorem rootCost_le_dim_pow {c B : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hν : 2 ^ 36 * (B + 1) ^ 8 * 2 ^ (64 * t * c) ≤ dim t n) :
    SPFormula.rootCost (n ^ c * B) (depth t n) ≤ dim t n ^ (64 * t * c + 7) := by
  set ν := dim t n
  have hnc : n ^ c ≤ 2 ^ (8 * t * c) * ν ^ (8 * t * c) := by
    rw [← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (lt_two_mul_dim_pow ht n).le c
  have h1 : 1 ≤ n ^ c := Nat.one_le_pow _ _ hn
  have hs : n ^ c * B + 1 ≤ (B + 1) * (2 ^ (8 * t * c) * ν ^ (8 * t * c)) := by nlinarith
  calc SPFormula.rootCost (n ^ c * B) (depth t n)
      = 2 ^ 36 * (n ^ c * B + 1) ^ 8 * (depth t n + 1) ^ 6 := rfl
    _ ≤ 2 ^ 36 * ((B + 1) * (2 ^ (8 * t * c) * ν ^ (8 * t * c))) ^ 8 * ν ^ 6 := by
        gcongr
        exact depth_succ_le_dim t n
    _ = 2 ^ 36 * (B + 1) ^ 8 * 2 ^ (64 * t * c) * ν ^ (64 * t * c + 6) := by ring
    _ ≤ ν * ν ^ (64 * t * c + 6) := by gcongr
    _ = ν ^ (64 * t * c + 7) := by ring

/-- For large `n`, the hard polynomial has no formula of product-depth `Δ + 2` within the size
bound of the hardness hypothesis. -/
private theorem eventually_rootCost_lt_nodeCount (K : Type*) [Field K] (Δ c B : ℕ)
    (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, ∀ G : SPFormula K (numVars t n),
      G.polynomial = (immFormula K (dim t n) (depth t n)).polynomial →
      G.productDepth ≤ Δ + 2 → SPFormula.rootCost (n ^ c * B) (depth t n) < G.nodeCount := by
  filter_upwards [(tendsto_dim ht).eventually
      (SPFormula.eventually_pow_lt_nodeCount_of_imm K (Δ + 2) (64 * t * c + 7)),
    (tendsto_dim ht).eventually (eventually_ge_atTop (2 ^ 36 * (B + 1) ^ 8 * 2 ^ (64 * t * c))),
    eventually_ge_atTop 1] with n hlb hν hn G hG hGΔ
  refine (rootCost_le_dim_pow ht hn hν).trans_lt ?_
  exact hlb (immVarEquiv (dim t n) (depth t n)) G hGΔ
    (by rw [hG]; exact rename_polynomial_immFormula (K := K) (dim t n))

/-! ### The design -/

/-- The coefficient vectors of distinct blocks are distinct once `n ≤ q ^ (8t + 2)`. -/
private theorem coeffs_injective (h : n ≤ prime t n ^ (8 * t + 2)) :
    Function.Injective (coeffs t n) := by
  intro i j hij
  refine Fin.ext (Nat.eq_of_div_pow_mod_eq
    (i.isLt.trans_le h) (j.isLt.trans_le h) fun k hk => ?_)
  have hk' : ((i.val / prime t n ^ k % prime t n : ℕ) : ZMod (prime t n)).val =
      ((j.val / prime t n ^ k % prime t n : ℕ) : ZMod (prime t n)).val :=
    congrArg ZMod.val (congrFun hij ⟨k, hk⟩)
  simpa only [ZMod.val_natCast, Nat.mod_mod] using hk'

/-- Two distinct blocks meet in at most `8t + 1` points once `n ≤ q ^ (8t + 2)`. -/
theorem ConstantDepthHittingSet.card_inter_block_le (h : n ≤ prime t n ^ (8 * t + 2))
    {i j : Fin n} (hij : i ≠ j) :
    #(univ.map (block t n i) ∩ univ.map (block t n j)) ≤ 8 * t + 1 :=
  (isDesign_rsDesign (k := 8 * t + 2) ((le_max_left _ _).trans (le_prime t n))).2 _ _
    ((coeffs_injective h).ne hij)

/-- For large `n`, `n ≤ q ^ (8t + 2)`. -/
private theorem eventually_le_prime_pow (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, n ≤ prime t n ^ (8 * t + 2) := by
  filter_upwards [(tendsto_dim ht).eventually (eventually_ge_atTop 4)] with n hν
  set ν := dim t n
  have hδ : 1 ≤ depth t n :=
    Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two hν)
  have hq : ν * ν ≤ prime t n :=
    le_trans (by nlinarith) ((le_max_left _ _).trans (le_prime t n))
  calc n ≤ (2 * ν) ^ (8 * t) := (lt_two_mul_dim_pow ht n).le
    _ ≤ (ν * ν) ^ (8 * t) := by gcongr; omega
    _ ≤ (ν * ν) ^ (8 * t + 2) := Nat.pow_le_pow_right (by nlinarith) (by omega)
    _ ≤ prime t n ^ (8 * t + 2) := by gcongr

/-! ### Size -/

/-- Upper bound on the evaluation grid size `n ^ c * depth t n + 1` in terms of `Nat.log 2 n`. -/
theorem ConstantDepthHittingSet.gridSize_le_two_pow (c t n : ℕ) :
    n ^ c * depth t n + 1 ≤ 2 ^ ((Nat.log 2 n + 1) * (c + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [depth, dim, Nat.log_zero_right, Nat.zero_div, pow_zero, Nat.log_one_right, mul_zero,
      zero_add]
    exact Nat.one_le_two_pow
  · set L := Nat.log 2 n
    have hnc : n ^ c ≤ 2 ^ ((L + 1) * c) :=
      pow_mul 2 (L + 1) c ▸ Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le c
    have hδ : depth t n + 1 ≤ 2 ^ (L + 1) :=
      (depth_succ_le_dim t n).trans
        (Nat.pow_le_pow_right two_pos ((Nat.div_le_self _ _).trans (Nat.le_succ _)))
    have := Nat.one_le_pow c n hn
    calc n ^ c * depth t n + 1 ≤ n ^ c * (depth t n + 1) := by nlinarith
      _ ≤ 2 ^ ((L + 1) * c) * 2 ^ (L + 1) := Nat.mul_le_mul hnc hδ
      _ = 2 ^ ((L + 1) * (c + 1)) := by rw [← pow_add]; ring_nf

/-- Upper bound on the number of seed variables `numVars t n * prime t n` in terms of `dim t n`. -/
theorem ConstantDepthHittingSet.numVars_mul_prime_le (t n : ℕ) :
    numVars t n * prime t n ≤ 6 * dim t n ^ 6 := by
  set ν := dim t n
  have hδν : depth t n ≤ ν := (Nat.le_succ _).trans (depth_succ_le_dim t n)
  have hm : numVars t n ≤ ν ^ 3 := by
    calc numVars t n = depth t n * (ν * ν) := rfl
      _ ≤ ν * (ν * ν) := Nat.mul_le_mul_right _ hδν
      _ = ν ^ 3 := by ring
  have := Nat.one_le_pow 3 ν (NeZero.pos ν)
  have hq : prime t n ≤ 6 * ν ^ 3 := by
    have := prime_le t n
    omega
  calc numVars t n * prime t n ≤ ν ^ 3 * (6 * ν ^ 3) := Nat.mul_le_mul hm hq
    _ = 6 * ν ^ 6 := by ring

/-- The hitting set has at most `2 ^ 2 ^ ⌊L / t⌋` points once `48 t (c + 1) (r + 1) ≤ 2 ^ r` for
`r = ⌊L / 8t⌋`. -/
private theorem card_le_two_pow_two_pow (K : Type*) [Field K] (c : ℕ) (ht : 1 ≤ t)
    (hr : 48 * t * (c + 1) * (Nat.log 2 n / (8 * t) + 1) ≤ 2 ^ (Nat.log 2 n / (8 * t))) :
    #(constantDepthHittingSet K c t n) ≤ 2 ^ 2 ^ (Nat.log 2 n / t) := by
  set L := Nat.log 2 n
  set r := L / (8 * t)
  have hνr : dim t n = 2 ^ r := rfl
  have h1 := card_generatorHittingSet_le (immFormula K (dim t n) (depth t n)).polynomial
    (block t n) (n ^ c * depth t n)
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at h1
  have hD : n ^ c * depth t n + 1 ≤ 2 ^ ((L + 1) * (c + 1)) := gridSize_le_two_pow c t n
  have hmq : numVars t n * prime t n ≤ 6 * dim t n ^ 6 := numVars_mul_prime_le t n
  have hE : (L + 1) * (c + 1) * (numVars t n * prime t n) ≤ 2 ^ (L / t) := by
    have hL1 : L + 1 ≤ 8 * t * (r + 1) := Nat.lt_mul_div_succ L (by omega)
    have h8r : 8 * r ≤ L / t :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by
        calc 8 * r * t = r * (8 * t) := by ring
          _ ≤ L := Nat.div_mul_le_self L (8 * t))
    calc (L + 1) * (c + 1) * (numVars t n * prime t n)
        ≤ 8 * t * (r + 1) * (c + 1) * (6 * dim t n ^ 6) := by gcongr
      _ = 48 * t * (c + 1) * (r + 1) * 2 ^ (6 * r) := by rw [hνr, ← pow_mul]; ring
      _ ≤ 2 ^ r * 2 ^ (6 * r) := by gcongr
      _ = 2 ^ (7 * r) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (L / t) := Nat.pow_le_pow_right two_pos (by omega)
  calc #(constantDepthHittingSet K c t n)
      ≤ (n ^ c * depth t n + 1) ^ (numVars t n * prime t n) := h1
    _ ≤ (2 ^ ((L + 1) * (c + 1))) ^ (numVars t n * prime t n) := Nat.pow_le_pow_left hD _
    _ = 2 ^ ((L + 1) * (c + 1) * (numVars t n * prime t n)) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (L / t) := Nat.pow_le_pow_right two_pos hE

/-! ### Main results -/

/-- Finite hitting-set correctness for formulas of fixed product-depth and size exponent.
Over a field of characteristic zero, for every product-depth `Δ`, exponent `c` and `t ≥ 1`,
for all sufficiently large `n`, `constantDepthHittingSet K c t n` hits every nonzero polynomial
computed by a formula over `K` in `n` variables of product-depth at most `Δ` with at most
`n ^ c` nodes. -/
theorem eventually_isHittingSet_constantDepthHittingSet (K : Type*) [Field K] [CharZero K]
    (Δ c t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, IsHittingSet (constantDepthHittingSet K c t n)
      {p | ∃ C : SPFormula K n, C.polynomial = p ∧ C.productDepth ≤ Δ ∧ C.nodeCount ≤ n ^ c} := by
  filter_upwards [eventually_rootCost_lt_nodeCount K Δ c (2 ^ (8 * t + 1) * (8 * t + 1 + 1) + 2)
    ht, eventually_le_prime_pow ht] with n hhard hq
  exact isHittingSet_generatorHittingSet_of_hard (degreeOf_immFormula_le K t n)
    (totalDegree_immFormula_le K t n) (fun i j hij => card_inter_block_le hq hij) hhard

/-- For fixed `c` and `t ≥ 1` and all sufficiently large `n`, the cardinality of
`constantDepthHittingSet K c t n` is at most `2 ^ (n ^ (1 / t))`. -/
theorem eventually_card_constantDepthHittingSet_le (K : Type*) [Field K] (c t : ℕ)
    (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, ((constantDepthHittingSet K c t n).card : ℝ) ≤ 2 ^ ((n : ℝ) ^ (1 / t : ℝ)) := by
  filter_upwards [(tendsto_log_div ht).eventually
      (eventually_mul_sq_le_two_pow (48 * t * (c + 1))), eventually_ge_atTop 1] with n hr hn
  have hcard := card_le_two_pow_two_pow K c ht
    ((Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)).trans hr)
  have hexp : ((2 ^ (Nat.log 2 n / t) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / t : ℝ) :=
    Nat.two_pow_log_div_le_rpow (by omega) t
  calc ((constantDepthHittingSet K c t n).card : ℝ) ≤ ((2 ^ 2 ^ (Nat.log 2 n / t) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = (2 : ℝ) ^ (((2 ^ (Nat.log 2 n / t) : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ 2 ^ ((n : ℝ) ^ (1 / t : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp

/-- Finite hitting-set correctness for simple circuits of fixed product-depth and size exponent.
For every product-depth `Δ`, exponent `c` and `t ≥ 1`, for all sufficiently large `n`, the set
`constantDepthHittingSet K ((c + 2) (2 Δ + 1)) t n` hits every nonzero polynomial computed by a
simple circuit over `K` with `n` inputs, of product-depth at most `Δ` and at most `n ^ c` gates.
Such a circuit unfolds to a formula of at most `n ^ ((c + 2) (2 Δ + 1))` nodes. -/
theorem eventually_isHittingSet_constantDepthHittingSet_circuit (K : Type*) [Field K]
    [CharZero K] (Δ c t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, IsHittingSet (constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) t n)
      {p | ∃ C : SPCircuit K n, C.IsSimple ∧ C.polynomial = p ∧ C.productDepth ≤ Δ ∧
        C.size ≤ n ^ c} := by
  filter_upwards [eventually_isHittingSet_constantDepthHittingSet K Δ ((c + 2) * (2 * Δ + 1)) t
    ht, eventually_ge_atTop 2] with n hH hn
  refine hH.mono subset_rfl ?_
  rintro _ ⟨C, hC, rfl, hCΔ, hs⟩
  refine ⟨C.toSPFormula, SPCircuit.polynomial_toSPFormula C,
    (SPCircuit.productDepth_toSPFormula_le C).trans hCΔ, ?_⟩
  have h1 : 1 ≤ n ^ c := Nat.one_le_pow _ _ (by omega)
  have hbase : C.size + n + 1 ≤ n ^ (c + 2) := by
    have := Nat.mul_le_mul_left (n ^ c) (by nlinarith : n + 2 ≤ n ^ 2)
    have := Nat.mul_le_mul_right n h1
    rw [pow_add]
    nlinarith
  calc C.toSPFormula.nodeCount ≤ (C.size + n + 1) ^ (2 * C.productDepth + 1) :=
        SPCircuit.nodeCount_toSPFormula_le hC
    _ ≤ (n ^ (c + 2)) ^ (2 * Δ + 1) := by
        have := Nat.one_le_pow (c + 2) n (by omega)
        gcongr
    _ = n ^ ((c + 2) * (2 * Δ + 1)) := by rw [← pow_mul]

/-- From an exponent `1 / t` to every real exponent `ε ≥ 1 / t`: `n ^ (1 / t) ≤ n ^ ε` for
`n ≥ 1`. -/
private theorem two_rpow_rpow_le {ε : ℝ} {t : ℕ} (ht : 1 / (t : ℝ) ≤ ε) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ≤ 2 ^ ((n : ℝ) ^ (1 / t : ℝ))) : x ≤ 2 ^ ((n : ℝ) ^ ε) :=
  hx.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ht))

/-- Finite hitting-set correctness and cardinality for formulas of fixed product-depth and
size exponent. Over a field of characteristic zero, for every product-depth `Δ`, exponent `c`
and real `ε > 0`, for all sufficiently large `n` the set `constantDepthHittingSet K c ⌈ε⁻¹⌉ n`
has at most `2 ^ (n ^ ε)` points and hits every nonzero polynomial computed by a formula over
`K` in `n` variables of product-depth at most `Δ` with at most `n ^ c` nodes. -/
theorem eventually_isHittingSet_constantDepthHittingSet_rpow (K : Type*) [Field K] [CharZero K]
    (Δ c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      IsHittingSet (constantDepthHittingSet K c ⌈ε⁻¹⌉₊ n)
        {p | ∃ C : SPFormula K n, C.polynomial = p ∧ C.productDepth ≤ Δ ∧ C.nodeCount ≤ n ^ c} ∧
      ((constantDepthHittingSet K c ⌈ε⁻¹⌉₊ n).card : ℝ) ≤ 2 ^ ((n : ℝ) ^ ε) := by
  obtain ⟨ht, htε⟩ := Nat.one_le_ceil_inv_and hε
  filter_upwards [eventually_isHittingSet_constantDepthHittingSet K Δ c _ ht,
    eventually_card_constantDepthHittingSet_le K c _ ht, eventually_ge_atTop 1] with n hH hc hn
  exact ⟨hH, two_rpow_rpow_le htε hn hc⟩

/-- Finite hitting-set correctness and cardinality for simple circuits of fixed product-depth
and size exponent. For every product-depth `Δ`, exponent `c` and real `ε > 0`, for all
sufficiently large `n` the set `constantDepthHittingSet K ((c + 2) (2 Δ + 1)) ⌈ε⁻¹⌉ n` has at
most `2 ^ (n ^ ε)` points and hits every nonzero polynomial computed by a simple circuit over
`K` with `n` inputs, of product-depth at most `Δ` and at most `n ^ c` gates. -/
theorem eventually_isHittingSet_constantDepthHittingSet_circuit_rpow (K : Type*) [Field K]
    [CharZero K] (Δ c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      IsHittingSet (constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) ⌈ε⁻¹⌉₊ n)
        {p | ∃ C : SPCircuit K n, C.IsSimple ∧ C.polynomial = p ∧ C.productDepth ≤ Δ ∧
          C.size ≤ n ^ c} ∧
      ((constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) ⌈ε⁻¹⌉₊ n).card : ℝ) ≤
        2 ^ ((n : ℝ) ^ ε) := by
  obtain ⟨ht, htε⟩ := Nat.one_le_ceil_inv_and hε
  filter_upwards [eventually_isHittingSet_constantDepthHittingSet_circuit K Δ c _ ht,
    eventually_card_constantDepthHittingSet_le K ((c + 2) * (2 * Δ + 1)) _ ht,
    eventually_ge_atTop 1] with n hH hc hn
  exact ⟨hH, two_rpow_rpow_le htε hn hc⟩

end Cslib.Circuits.Arithmetic

end
