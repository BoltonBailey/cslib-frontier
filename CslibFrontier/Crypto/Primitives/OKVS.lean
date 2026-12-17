/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Semantics
public import Cslib.Probability.PMF
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Algorithms.Matching.Edmonds
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.LinearAlgebra.Lagrange

/-!
# Linear Oblivious Key-Value Stores

An *oblivious key-value store* (OKVS) [GarimellaPinkasRosulekTrieuYanai2021] encodes `n` key-value
pairs `(keys i, v i)` into a store `P : Fin m → R` from which every encoded value is recovered as
`decode P (keys i) = v i`, while encoding uniformly random values reveals nothing about the keys.
A *linear* OKVS decodes by the dot product `decode P k = row k ⬝ᵥ P` against a public row vector
`row k : Fin m → R`; encoding solves the linear system `M *ᵥ P = v` for the row matrix
`M = (row (keys i))ᵢ`. The rate of the OKVS is `n / m`.

This module formalizes five layers of linear OKVS:

1. **Affine-fiber encoder.** Given any right inverse `Rinv` of `M` (`M * Rinv = 1`, which exists
   if and only if `M.mulVec` is surjective by `Matrix.mulVec_surjective_iff_exists_right_inverse`),
   the randomized encoder `Cslib.Crypto.OKVS.encodeDist` maps a uniform `u : Fin m → R` to
   `Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u))`. Its support is the affine fiber `{P | M *ᵥ P = v}`
   (`Cslib.Crypto.OKVS.mem_support_encodeDist_iff`), so every encoded store decodes correctly
   (`Cslib.Crypto.OKVS.encodeDist_correct`). Moreover, encoding uniformly random values produces a
   uniform store (`Cslib.Crypto.OKVS.encodeDist_uniform_of_uniform_values`), unconditionally for
   all `M` and `Rinv` over any finite ring.
2. **Polynomial (Vandermonde) OKVS** (rate one). Rows `(1, k, …, k ^ (n - 1))` form a Vandermonde
   row matrix (`Cslib.Crypto.OKVS.vandermondeOKVS`), which has surjective `mulVec` at any `n`
   distinct keys over a field (`Cslib.Crypto.OKVS.vandermondeOKVS_surjective`).
3. **PaXoS / peeling** [PinkasRosulekTrieuYanai2020]. A peelable (2-core-free) matrix admitting a
   `Cslib.Crypto.OKVS.PeelingOrder` (a reverse-peeling / back-substitution solving order with
   distinct nonzero pivot columns) is solved deterministically by back-substitution
   (`Cslib.Crypto.OKVS.PeelingOrder.mulVec_peelingEncode`,
   `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective`).
4. **Matched sparse linear OKVS.** Keys map to arbitrary support sets `ω : Fin n → Finset (Fin m)`
   with field weights (`Cslib.Crypto.OKVS.sparseMatrix`, `Cslib.Crypto.OKVS.sparseOKVS`). Whenever
   the support map admits a left-perfect matching (`Cslib.Crypto.OKVS.HasLeftPerfectMatching`),
   reducing the matched square submatrix to the Edmonds determinant test
   (`Cslib.Algorithms.Matching.card_det_edmondsEval_eq_zero_div_le`) via the Schwartz–Zippel lemma
   [Schwartz1980; Zippel1979] bounds the rank-failure probability over uniform field weights by
   `n / |F|` (`Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching`,
   `Cslib.Crypto.OKVS.sparseOKVS_failProb_le`).
5. **Slack.** With more slots than encoded keys, decoding a random encoding at a key whose row
   lies outside the span of the encoded rows (`Cslib.Crypto.OKVS.LinearOKVS.RowOutsideSpan`) is
   exactly uniform (`Cslib.Crypto.OKVS.encodeDist_decode_eq_uniform`), the property the VOLE-based
   OPRF of structure-aware PSI [RindalSchoppmann2021; GarimellaRosulekSingh2022] needs. The
   polynomial OKVS with `m ≥ n + 1` slots has it at every unencoded key
   (`Cslib.Crypto.OKVS.vandermondeOKVS_rowOutsideSpan`).

## Scope and limitations

* `Cslib.Crypto.OKVS.PeelingOrder` models a peelable (2-core-free) matrix abstractly via its
  reverse-peeling solving order; probabilistic analysis of when random hypergraphs peel is out of
  scope.
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching` and
  `Cslib.Crypto.OKVS.sparseOKVS_failProb_le` take an explicit
  `Cslib.Crypto.OKVS.HasLeftPerfectMatching` hypothesis on the support map; random bipartite graph
  orientability thresholds establishing that random `k`-left-regular configurations admit
  left-perfect matchings with high probability are out of scope.

## Main definitions

* `Cslib.Crypto.OKVS.LinearOKVS`, `Cslib.Crypto.OKVS.LinearOKVS.decode`,
  `Cslib.Crypto.OKVS.LinearOKVS.rowMatrix`: linear OKVS, decoding, and key-list row matrices.
* `Cslib.Crypto.OKVS.encodeDist`, `Cslib.Crypto.OKVS.encodeComp`: the randomized affine-fiber
  encoder as a `PMF` and as a `ProbComp` program (`Cslib.Crypto.OKVS.eval_encodeComp`).
* `Cslib.Crypto.OKVS.rightInvOrZero`: a fixed right inverse, for encoding at random keys.
* `Cslib.Crypto.OKVS.vandermondeOKVS`: the polynomial OKVS.
* `Cslib.Crypto.OKVS.LinearOKVS.RowOutsideSpan`: a key's row lies outside the encoded row space.
* `Cslib.Crypto.OKVS.LinearOKVS.HasSlack`: `RowOutsideSpan` at every unencoded key, at a fixed load.
* `Cslib.Crypto.OKVS.LinearOKVS.RowsOutsideSpan`: the rows of several keys lie jointly outside the
  encoded row space.
* `Cslib.Crypto.OKVS.PeelingOrder`, `Cslib.Crypto.OKVS.PeelingOrder.coeff`,
  `Cslib.Crypto.OKVS.PeelingOrder.peelingEncode`: back-substitution solving orders and
  deterministic peeling encoding.
* `Cslib.Crypto.OKVS.HasLeftPerfectMatching`, `Cslib.Crypto.OKVS.sparseMatrix`,
  `Cslib.Crypto.OKVS.sparseOKVS`, `Cslib.Crypto.OKVS.sparseFailProb`: matched sparse support
  configurations, sparse linear OKVS, and rank-failure probability over uniform weights.

## Main results

* `Cslib.Crypto.OKVS.mem_support_encodeDist_iff`, `Cslib.Crypto.OKVS.encodeDist_correct`:
  affine-fiber support characterization and correctness of the randomized encoder.
* `Cslib.Crypto.OKVS.encodeDist_uniform_of_uniform_values`: perfect obliviousness of
  `encodeDist` on uniformly random values.
* `Cslib.Crypto.OKVS.vandermondeOKVS_surjective`: polynomial OKVS encodes at any distinct keys.
* `Cslib.Crypto.OKVS.LinearOKVS.rowOutsideSpan_iff_exists_ker_decode_one`,
  `Cslib.Crypto.OKVS.encodeDist_decode_eq_uniform`, `Cslib.Crypto.OKVS.encodeDist_decode_eq_prob`,
  `Cslib.Crypto.OKVS.encodeDist_decode_pi_eq_uniform`,
  `Cslib.Crypto.OKVS.bind_encodeDist_const_decode_pi_eq_uniform`: outside the encoded row space,
  decoding a random encoding is uniform, jointly at several keys.
* `Cslib.Crypto.OKVS.vandermondeOKVS_exists_rightInv`,
  `Cslib.Crypto.OKVS.vandermondeOKVS_rowOutsideSpan`, `Cslib.Crypto.OKVS.vandermondeOKVS_hasSlack`,
  `Cslib.Crypto.OKVS.vandermondeOKVS_rowsOutsideSpan`: the polynomial OKVS with slack.
* `Cslib.Crypto.OKVS.PeelingOrder.mulVec_peelingEncode`,
  `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective`: back-substitution solves peelable systems.
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching`,
  `Cslib.Crypto.OKVS.sparseOKVS_failProb_le`: matched sparse matrices and `sparseOKVS` row
  matrices fail full row rank with probability at most `n / |F|`.

## References

* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021]
* [B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *PSI from PaXoS: Fast, Malicious Private Set
  Intersection*][PinkasRosulekTrieuYanai2020]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRosulekSingh2022]
* [J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial
  identities*][Schwartz1980]
* [R. Zippel, *Probabilistic algorithms for sparse polynomials*][Zippel1979]
-/

public section

open Matrix Cslib.Probability
open scoped ENNReal

namespace Cslib.Crypto.OKVS

/-! ### 1. Linear OKVS and the randomized affine-fiber encoder -/

section Core

/-- A *linear oblivious key-value store* (linear OKVS) with `m` slots over `R`: every key `k : K`
maps to a public row vector `row k : Fin m → R`, and a store `P : Fin m → R` is decoded at `k` by
the dot product `row k ⬝ᵥ P`. -/
structure LinearOKVS (K R : Type*) (m : ℕ) where
  /-- The public row vector of a key. -/
  row : K → Fin m → R

namespace LinearOKVS

variable {K R : Type*} {m n : ℕ}

/-- Decoding a store `P` at a key `k`: `decode P k = row k ⬝ᵥ P`. -/
@[expose] def decode [Semiring R] (O : LinearOKVS K R m) (P : Fin m → R) (k : K) : R :=
  O.row k ⬝ᵥ P

/-- The `n × m` row matrix of a key list `keys : Fin n → K`. -/
@[expose] def rowMatrix (O : LinearOKVS K R m) (keys : Fin n → K) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i => O.row (keys i)

/-- Entries of the row matrix. -/
@[simp]
theorem rowMatrix_apply (O : LinearOKVS K R m) (keys : Fin n → K) (i : Fin n) (j : Fin m) :
    O.rowMatrix keys i j = O.row (keys i) j := rfl

/-- Decoding the zero store gives `0`. -/
@[simp]
theorem decode_zero [Semiring R] (O : LinearOKVS K R m) (k : K) :
    O.decode 0 k = 0 :=
  dotProduct_zero (O.row k)

/-- Decoding is additive in the store. -/
@[simp]
theorem decode_add [Semiring R] (O : LinearOKVS K R m) (P Q : Fin m → R) (k : K) :
    O.decode (P + Q) k = O.decode P k + O.decode Q k :=
  dotProduct_add (O.row k) P Q

/-- Decoding commutes with subtraction of stores. -/
@[simp]
theorem decode_sub [Ring R] (O : LinearOKVS K R m) (P Q : Fin m → R) (k : K) :
    O.decode (P - Q) k = O.decode P k - O.decode Q k :=
  dotProduct_sub (O.row k) P Q

/-- Decoding is homogeneous in the store. -/
@[simp]
theorem decode_smul [CommSemiring R] (O : LinearOKVS K R m) (c : R) (P : Fin m → R) (k : K) :
    O.decode (c • P) k = c * O.decode P k :=
  dotProduct_smul c (O.row k) P

end LinearOKVS

variable {R : Type*} [Ring R] {m n : ℕ}

/-- The randomized affine-fiber encoder: map a uniform `u : Fin m → R` to
`Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u))`. When `Rinv` is a right inverse of `M`, this lands in the
affine fiber `{P | M *ᵥ P = v}` and attains every point of it (`mem_support_encodeDist_iff`). -/
noncomputable def encodeDist [Fintype R] (M : Matrix (Fin n) (Fin m) R)
    (Rinv : Matrix (Fin m) (Fin n) R) (v : Fin n → R) : PMF (Fin m → R) :=
  (PMF.uniformOfFintype (Fin m → R)).map fun u => Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u))

/-- Explicit pushforward formula for `encodeDist`. -/
theorem encodeDist_eq [Fintype R] (M : Matrix (Fin n) (Fin m) R)
    (Rinv : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    encodeDist M Rinv v =
      (PMF.uniformOfFintype (Fin m → R)).map fun u => Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u)) := by
  rfl

/-- The randomized affine-fiber encoder as a `ProbComp` program whose evaluation is
`encodeDist M Rinv v` (`eval_encodeComp`). -/
@[expose] noncomputable def encodeComp {R : Type} [Ring R] [Fintype R] {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (Rinv : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    ProbComp (Fin m → R) := do
  let u ← ProbComp.uniform (Fin m → R)
  return Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u))

/-- Evaluating `encodeComp` recovers `encodeDist`. -/
@[simp] theorem eval_encodeComp {R : Type} [Ring R] [Fintype R] {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (Rinv : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    ProbComp.eval (encodeComp M Rinv v) = encodeDist M Rinv v := by
  simp only [encodeComp, encodeDist, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rfl

/-- A fixed right inverse of `M` when one exists, and `0` otherwise. Protocols whose encoded keys
are themselves random, so that no right inverse can be fixed in advance, encode with
`encodeDist M (rightInvOrZero M)`. -/
noncomputable def rightInvOrZero (M : Matrix (Fin n) (Fin m) R) : Matrix (Fin m) (Fin n) R :=
  open Classical in
  if h : ∃ Rinv : Matrix (Fin m) (Fin n) R, M * Rinv = 1 then h.choose else 0

/-- `rightInvOrZero M` is a right inverse of `M` whenever `M` has one. -/
theorem mul_rightInvOrZero {M : Matrix (Fin n) (Fin m) R}
    (h : ∃ Rinv : Matrix (Fin m) (Fin n) R, M * Rinv = 1) : M * rightInvOrZero M = 1 := by
  rw [rightInvOrZero, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

variable [Fintype R]

/-- With a right inverse, the support of `encodeDist M Rinv v` is the affine fiber
`{P | M *ᵥ P = v}`. -/
theorem mem_support_encodeDist_iff {M : Matrix (Fin n) (Fin m) R}
    {Rinv : Matrix (Fin m) (Fin n) R} (hR : M * Rinv = 1) (v : Fin n → R) (P : Fin m → R) :
    P ∈ (encodeDist M Rinv v).support ↔ M *ᵥ P = v := by
  constructor
  · intro hP
    simp only [encodeDist, PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and]
      at hP
    obtain ⟨u, rfl⟩ := hP
    simp [mulVec_add, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hR]
  · intro hP
    simp only [encodeDist, PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and]
    exact ⟨P, by rw [hP]; abel⟩

/-- **Correctness of the linear OKVS encoder**: every encoding of the values `v` at the keys
`keys` decodes to `v i` at `keys i`. -/
theorem encodeDist_correct {K : Type*} (O : LinearOKVS K R m) (keys : Fin n → K)
    {Rinv : Matrix (Fin m) (Fin n) R} (hR : O.rowMatrix keys * Rinv = 1) (v : Fin n → R) :
    ∀ P ∈ (encodeDist (O.rowMatrix keys) Rinv v).support, ∀ i, O.decode P (keys i) = v i := by
  intro P hP i
  exact congrFun ((mem_support_encodeDist_iff hR v P).1 hP) i

/-- **Perfect obliviousness of the affine-fiber encoder**: encoding uniformly random values
yields a uniformly random store, for every matrix `M` and reconstruction matrix `Rinv`. -/
theorem encodeDist_uniform_of_uniform_values (M : Matrix (Fin n) (Fin m) R)
    (Rinv : Matrix (Fin m) (Fin n) R) :
    (PMF.uniformOfFintype (Fin n → R)).bind (encodeDist M Rinv) =
      PMF.uniformOfFintype (Fin m → R) := by
  rw [← PMF.uniformOfFintype_bind_shifted_add_uniform M.mulVec Rinv.mulVec]
  refine congrArg (PMF.bind _) (funext fun v => congrArg (PMF.map · _) (funext fun u => ?_))
  change Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u)) = Rinv *ᵥ (v - M *ᵥ u) + u
  rw [mulVec_sub]; abel

end Core

/-! ### 2. Polynomial (Vandermonde) OKVS -/

section Vandermonde

/-- The polynomial OKVS of rate one: the row of a key `k` is `(1, k, k², …, k ^ (n - 1))`, so a
store is the coefficient vector of a polynomial of degree `< n` and decoding is evaluation. -/
@[expose] def vandermondeOKVS (R : Type*) [Monoid R] (n : ℕ) : LinearOKVS R R n where
  row k j := k ^ (j : ℕ)

/-- The row matrix of the polynomial OKVS is the Vandermonde matrix of the keys. -/
@[simp]
theorem vandermondeOKVS_rowMatrix {R : Type*} [CommRing R] {n : ℕ} (keys : Fin n → R) :
    (vandermondeOKVS R n).rowMatrix keys = Matrix.vandermonde keys := rfl

/-- The Vandermonde OKVS can encode arbitrary values at any `n` distinct keys over a field. -/
theorem vandermondeOKVS_surjective {F : Type*} [Field F] {n : ℕ} {keys : Fin n → F}
    (hkeys : Function.Injective keys) :
    Function.Surjective ((vandermondeOKVS F n).rowMatrix keys).mulVec := by
  rw [vandermondeOKVS_rowMatrix, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]
  exact det_vandermonde_ne_zero_iff.2 hkeys

end Vandermonde

/-! ### 3. Peelable (2-core-free) PaXoS matrices and back-substitution -/

section Peeling

variable {F : Type*} [Field F] {n m : ℕ}

/-- A *peeling order* (in reverse-peeling / back-substitution solving order) of a peelable
(2-core-free) `n × m` matrix `M` [PinkasRosulekTrieuYanai2020]: rows are solved in the order
`σ 0, σ 1, …` (with the row peeled last solved first as `σ 0` and the row peeled first solved
last), each row `r` receives a distinct pivot column `π r`, the pivot entry `M (σ i) (π (σ i))`
is nonzero, and row `σ i` vanishes on the pivot columns of all later rows `σ j` (`i < j`). -/
structure PeelingOrder (M : Matrix (Fin n) (Fin m) F) where
  /-- Reverse-peeling (back-substitution solving) order of the rows. -/
  σ : Equiv.Perm (Fin n)
  /-- The (distinct) pivot column of each row. -/
  π : Fin n ↪ Fin m
  /-- Pivot entries are nonzero. -/
  diag_ne_zero : ∀ i, M (σ i) (π (σ i)) ≠ 0
  /-- Each row vanishes on the pivot columns of all rows solved later. -/
  upper_eq_zero : ∀ i j, i < j → M (σ i) (π (σ j)) = 0

namespace PeelingOrder

variable {M : Matrix (Fin n) (Fin m) F}

/-- Back-substitution coefficients: the value placed on the pivot column of the `i`-th solved row,
determined from the earlier rows `j < i`. -/
def coeff (h : PeelingOrder M) (v : Fin n → F) (i : Fin n) : F :=
  (v (h.σ i) - ∑ j : {j : Fin n // j < i}, M (h.σ i) (h.π (h.σ j)) * h.coeff v j) /
    M (h.σ i) (h.π (h.σ i))
termination_by i.val
decreasing_by exact j.property

/-- The defining recursion of the back-substitution coefficients. -/
theorem coeff_eq (h : PeelingOrder M) (v : Fin n → F) (i : Fin n) :
    h.coeff v i = (v (h.σ i) - ∑ j : {j : Fin n // j < i},
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j) / M (h.σ i) (h.π (h.σ i)) := by
  rw [coeff]

/-- The deterministic peeling (back-substitution) encoder: put `coeff v i` on the pivot column of
the `i`-th solved row and zero elsewhere. -/
@[expose] def peelingEncode (h : PeelingOrder M) (v : Fin n → F) : Fin m → F :=
  ∑ i : Fin n, Pi.single (h.π (h.σ i)) (h.coeff v i)

/-- **Correctness of peeling**: the peeling encoder solves `M *ᵥ P = v`. -/
theorem mulVec_peelingEncode (h : PeelingOrder M) (v : Fin n → F) :
    M *ᵥ h.peelingEncode v = v := by
  funext r
  obtain ⟨i, rfl⟩ := h.σ.surjective r
  have hcol : ∀ j, (M *ᵥ Pi.single (h.π (h.σ j)) (h.coeff v j)) (h.σ i) =
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j := fun j => by
    simp [Matrix.mulVec, dotProduct_single]
  rw [peelingEncode, mulVec_sum, Finset.sum_apply]
  simp only [hcol]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
  have hlow : ∑ j ∈ Finset.univ.filter (· < i), M (h.σ i) (h.π (h.σ j)) * h.coeff v j =
      ∑ j : {j : Fin n // j < i}, M (h.σ i) (h.π (h.σ j)) * h.coeff v j :=
    Finset.sum_subtype _ (by simp) _
  have hhigh : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i),
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j = M (h.σ i) (h.π (h.σ i)) * h.coeff v i := by
    refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
    have hij : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
    simp [h.upper_eq_zero i j hij]
  rw [hlow, hhigh, h.coeff_eq v i, mul_div_cancel₀ _ (h.diag_ne_zero i)]
  abel

/-- A matrix admitting a peeling order has full row rank. -/
theorem peelable_surjective (h : PeelingOrder M) : Function.Surjective M.mulVec :=
  fun v => ⟨h.peelingEncode v, h.mulVec_peelingEncode v⟩

end PeelingOrder

end Peeling

/-! ### 4. Matched sparse linear OKVS -/

section Sparse

/-- A support map `ω : Fin n → Finset (Fin m)` admits a *left-perfect matching* if each of the
`n` keys can be assigned a distinct slot from its support set `ω i`. -/
@[expose] def HasLeftPerfectMatching {n m : ℕ} (ω : Fin n → Finset (Fin m)) : Prop :=
  ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, f i ∈ ω i

/-- The weighted sparse matrix of a support map `ω : Fin n → Finset (Fin m)` (rows = keys,
columns = slots) with weights `w`: entry `(i, j)` is `w i j` when `j ∈ ω i` and `0` otherwise. -/
@[expose] def sparseMatrix {R : Type*} [Zero R] {n m : ℕ} (ω : Fin n → Finset (Fin m))
    (w : Fin n → Fin m → R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j => if j ∈ ω i then w i j else 0

/-- The weighted sparse linear OKVS: a key `x` hashes to a support set `hashSet x` of the `m`
slots and to weights `hashWeight x`. -/
@[expose] def sparseOKVS {K R : Type*} [Zero R] {m : ℕ} (hashSet : K → Finset (Fin m))
    (hashWeight : K → Fin m → R) : LinearOKVS K R m where
  row x j := if j ∈ hashSet x then hashWeight x j else 0

/-- The row matrix of the sparse OKVS on a key list is the weighted sparse matrix of the hashed
support map. -/
@[simp]
theorem sparseOKVS_rowMatrix {K R : Type*} [Zero R] {n m : ℕ} (hashSet : K → Finset (Fin m))
    (hashWeight : K → Fin m → R) (keys : Fin n → K) :
    (sparseOKVS hashSet hashWeight).rowMatrix keys =
      sparseMatrix (hashSet ∘ keys) (hashWeight ∘ keys) := rfl

variable {F : Type*} [Field F] {n m : ℕ}

/-- If the square submatrix on the columns `f` is invertible, the whole matrix has full row
rank. -/
private theorem surjective_mulVec_of_det_submatrix_ne_zero (M : Matrix (Fin n) (Fin m) F)
    (f : Fin n → Fin m) (hdet : (M.submatrix id f).det ≠ 0) : Function.Surjective M.mulVec := by
  have hunit : IsUnit (M.submatrix id f) := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨Rinv, hR⟩ := mulVec_surjective_iff_exists_right_inverse.1
    (mulVec_surjective_iff_isUnit.2 hunit)
  refine mulVec_surjective_iff_exists_right_inverse.2
    ⟨(1 : Matrix (Fin m) (Fin m) F).submatrix id f * Rinv, ?_⟩
  rw [← Matrix.mul_assoc]
  have hsub := mul_submatrix_one (Equiv.refl (Fin m)) f M
  simp only [Equiv.coe_refl, Equiv.refl_symm, Function.id_comp] at hsub
  rw [hsub, hR]

/-- The probability (in `ℝ≥0∞`), over uniformly random field weights, that the weighted sparse
matrix of `ω` fails to have full row rank. -/
@[expose] noncomputable def sparseFailProb (F : Type*) [Field F] [Fintype F]
    (ω : Fin n → Finset (Fin m)) : ℝ≥0∞ :=
  (PMF.uniformOfFintype (Fin n → Fin m → F)).toOuterMeasure
    {w | ¬ Function.Surjective (sparseMatrix ω w).mulVec}

/-- **Full row rank of a random weighted sparse matrix with a left-perfect matching**: if the
support map `ω` admits a left-perfect matching, then over uniformly random field weights the
sparse matrix fails to have full row rank with probability at most `n / |F|` (by reducing the
matched square submatrix to the Edmonds determinant test
`Cslib.Algorithms.Matching.card_det_edmondsEval_eq_zero_div_le` via Schwartz–Zippel
[Schwartz1980; Zippel1979]). -/
theorem sparseFailProb_le_of_hasLeftPerfectMatching [Fintype F]
    (ω : Fin n → Finset (Fin m)) (hω : HasLeftPerfectMatching ω) :
    sparseFailProb F ω ≤ (n : ℝ≥0∞) / Fintype.card F := by
  classical
  obtain ⟨f, hf, hmem⟩ := hω
  let G : Fin n × Fin n → Bool := fun p => decide (f p.2 ∈ ω p.1)
  let proj : (Fin n → Fin m → F) → (Fin n × Fin n → F) := fun w p => w p.1 (f p.2)
  have hG : Cslib.Circuits.BipartiteMatching.HasPerfectMatching G :=
    ⟨Equiv.refl _, fun i => decide_eq_true (hmem i)⟩
  have hmat : ∀ w, (sparseMatrix ω w).submatrix id f =
      Cslib.Algorithms.Matching.edmondsEval G (proj w) := fun w => by
    ext i j
    simp [sparseMatrix, Cslib.Algorithms.Matching.edmondsEval_apply, G, proj]
  have hproj : (PMF.uniformOfFintype (Fin n → Fin m → F)).map proj =
      PMF.uniformOfFintype (Fin n × Fin n → F) := by
    refine PMF.uniformOfFintype_map_of_shift fun c =>
      ⟨Equiv.addRight fun i => Function.extend f (fun j' => c (i, j')) 0,
        fun w => funext fun p => ?_⟩
    simp [proj, hf.extend_apply]
  have hsub : {w : Fin n → Fin m → F | ¬ Function.Surjective (sparseMatrix ω w).mulVec} ⊆
      proj ⁻¹' {r | (Cslib.Algorithms.Matching.edmondsEval G r).det = 0} := fun w hw => by
    by_contra hne
    exact hw (surjective_mulVec_of_det_submatrix_ne_zero _ f (by rwa [hmat w]))
  have hmono : sparseFailProb F ω ≤
      (PMF.uniformOfFintype (Fin n × Fin n → F)).toOuterMeasure
        {r | (Cslib.Algorithms.Matching.edmondsEval G r).det = 0} := by
    rw [sparseFailProb, ← hproj, PMF.toOuterMeasure_map_apply]
    exact (PMF.uniformOfFintype (Fin n → Fin m → F)).toOuterMeasure.mono hsub
  have hsz := ENNReal.coe_le_coe.mpr <| (NNRat.cast_le (K := NNReal)).mpr
    (Cslib.Algorithms.Matching.card_det_edmondsEval_eq_zero_div_le (R := F) hG Finset.univ
      Finset.univ_nonempty)
  rw [PMF.toOuterMeasure_uniformOfFintype] at hmono
  simp only [Set.mem_ofPred_eq, Fintype.card_fun, Nat.cast_pow, ← div_eq_mul_inv] at hmono
  simp only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin, NNRat.cast_div,
    NNRat.cast_pow, NNRat.cast_natCast,
    ENNReal.coe_div (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ENNReal.coe_pow, ENNReal.coe_natCast] at hsz
  exact hmono.trans hsz

/-- **Rank failure of `sparseOKVS`**: for any injective key list `keys` whose hashed support sets
admit a left-perfect matching, over uniformly random key weights the row matrix of `sparseOKVS`
fails to have full row rank with probability at most `n / |F|`. -/
theorem sparseOKVS_failProb_le [Fintype F] {K : Type*} [Fintype K] [DecidableEq K]
    (hashSet : K → Finset (Fin m)) {keys : Fin n → K} (hkeys : Function.Injective keys)
    (hmatch : HasLeftPerfectMatching (hashSet ∘ keys)) :
    (PMF.uniformOfFintype (K → Fin m → F)).toOuterMeasure
        {w | ¬ Function.Surjective ((sparseOKVS hashSet w).rowMatrix keys).mulVec} ≤
      (n : ℝ≥0∞) / Fintype.card F := by
  have hmap : (PMF.uniformOfFintype (K → Fin m → F)).map (fun w => w ∘ keys) =
      PMF.uniformOfFintype (Fin n → Fin m → F) :=
    PMF.uniformOfFintype_map_comp hkeys
  have hpre : {w : K → Fin m → F |
      ¬ Function.Surjective ((sparseOKVS hashSet w).rowMatrix keys).mulVec} =
      (fun w => w ∘ keys) ⁻¹'
        {w | ¬ Function.Surjective (sparseMatrix (hashSet ∘ keys) w).mulVec} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  exact sparseFailProb_le_of_hasLeftPerfectMatching (hashSet ∘ keys) hmatch

end Sparse

/-! ### 5. Slack: decoding outside the encoded row space -/

section Slack

variable {K F : Type*} [Field F] {m n : ℕ}

namespace LinearOKVS

/-- The row of `x` lies outside the span of the rows of the encoded keys `keys`. With slack
(`n < m`) this holds at unencoded keys of the polynomial OKVS (`vandermondeOKVS_rowOutsideSpan`),
and it makes decoding a random encoding at `x` uniform (`encodeDist_decode_eq_uniform`). -/
@[expose] def RowOutsideSpan (O : LinearOKVS K F m) (keys : Fin n → K) (x : K) : Prop :=
  O.row x ∉ Submodule.span F (Set.range (O.rowMatrix keys))

/-- `O` has slack at load `n`: for every `n` encoded keys, every other key has its row outside
their span (`vandermondeOKVS_hasSlack` with `m ≥ n + 1`). -/
@[expose] def HasSlack (O : LinearOKVS K F m) (n : ℕ) : Prop :=
  ∀ (keys : Fin n → K) (x : K), x ∉ Set.range keys → O.RowOutsideSpan keys x

/-- The rows of the keys `xs` lie jointly outside the span of the encoded rows: any values at `xs`
are decoded by some store annihilated by the encoded rows. For one key this is `RowOutsideSpan`
(`rowOutsideSpan_iff_exists_ker_decode_one`), and it makes the decodings at `xs` jointly uniform
(`encodeDist_decode_pi_eq_uniform`). -/
@[expose] def RowsOutsideSpan {ι : Type*} (O : LinearOKVS K F m) (keys : Fin n → K) (xs : ι → K) :
    Prop :=
  ∀ w : ι → F, ∃ z : Fin m → F, O.rowMatrix keys *ᵥ z = 0 ∧ ∀ a, O.decode z (xs a) = w a

/-- A vector outside the row space of `M` pairs to `1` with some kernel vector of `M`. -/
private theorem exists_ker_dotProduct_one {M : Matrix (Fin n) (Fin m) F} {r : Fin m → F}
    (hr : r ∉ Submodule.span F (Set.range M)) :
    ∃ z : Fin m → F, M *ᵥ z = 0 ∧ r ⬝ᵥ z = 1 := by
  obtain ⟨f, hfr, hker⟩ := (Submodule.span F (Set.range M)).exists_dual_map_eq_bot_of_notMem hr
    inferInstance
  let z : Fin m → F := fun j => (f r)⁻¹ * f (Pi.single j 1)
  have hdot : ∀ u : Fin m → F, u ⬝ᵥ z = (f r)⁻¹ * f u := fun u => by
    conv_rhs => rw [pi_eq_sum_univ' u, map_sum, Finset.mul_sum]
    simp only [dotProduct, z, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨z, funext fun i => ?_, by rw [hdot r, inv_mul_cancel₀ hfr]⟩
  change M i ⬝ᵥ z = 0
  have hf0 : f (M i) ∈ (⊥ : Submodule F F) :=
    hker ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
  rw [hdot, (Submodule.mem_bot F).mp hf0, mul_zero]

/-- `RowOutsideSpan` holds iff some store annihilated by the encoded rows decodes to `1` at `x`. -/
theorem rowOutsideSpan_iff_exists_ker_decode_one (O : LinearOKVS K F m) (keys : Fin n → K)
    (x : K) :
    O.RowOutsideSpan keys x ↔ ∃ z : Fin m → F, O.rowMatrix keys *ᵥ z = 0 ∧ O.decode z x = 1 := by
  refine ⟨exists_ker_dotProduct_one, ?_⟩
  rintro ⟨z, hz, hdec⟩ hmem
  let φ : (Fin m → F) →ₗ[F] F := (dotProductBilin F F).flip z
  have hle : Submodule.span F (Set.range (O.rowMatrix keys)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact congrFun hz i
  exact zero_ne_one ((hle hmem : O.decode z x = 0).symm.trans hdec)

end LinearOKVS

variable [Fintype F]

/-- **Joint uniform decoding outside the span.** If `RowsOutsideSpan O keys xs`, then for every
reconstruction matrix `R` and every value vector `v`, the decodings of
`P ← encodeDist (O.rowMatrix keys) R v` at the keys `xs` are jointly uniform. -/
theorem encodeDist_decode_pi_eq_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : LinearOKVS K F m) (keys : Fin n → K) (R : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    {xs : ι → K} (hxs : O.RowsOutsideSpan keys xs) :
    (encodeDist (O.rowMatrix keys) R v).map (fun P a => O.decode P (xs a)) =
      PMF.uniformOfFintype (ι → F) := by
  rw [encodeDist, PMF.map_comp]
  refine Cslib.Probability.PMF.uniformOfFintype_map_of_shift fun c => ?_
  obtain ⟨z, hz, hxz⟩ := hxs c
  refine ⟨Equiv.addRight z, fun u => funext fun a => ?_⟩
  simp only [Function.comp_apply, Equiv.coe_addRight, mulVec_add, hz, add_zero,
    LinearOKVS.decode_add, LinearOKVS.decode_sub, hxz, Pi.add_apply]
  ring

/-- **Encoding a uniform constant.** Let `R` be a right inverse of the encoded rows, and let the
keys `xs` contain one encoded key `xs a₀ = keys i₀` while the rows of the others lie jointly outside
the span. Encoding a uniform constant `t` at every encoded key gives jointly uniform decodings at
`xs` (the decoding at `xs a₀` is `t` itself). -/
theorem bind_encodeDist_const_decode_pi_eq_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : LinearOKVS K F m) (keys : Fin n → K) {R : Matrix (Fin m) (Fin n) F}
    (hR : O.rowMatrix keys * R = 1) {xs : ι → K} {a₀ : ι} {i₀ : Fin n} (h₀ : xs a₀ = keys i₀)
    (hxs : O.RowsOutsideSpan keys fun a : {a // a ≠ a₀} => xs a) :
    (PMF.uniformOfFintype F).bind (fun t =>
      (encodeDist (O.rowMatrix keys) R fun _ => t).map fun P a => O.decode P (xs a)) =
      PMF.uniformOfFintype (ι → F) := by
  simp only [encodeDist, PMF.map_comp, Function.comp_def]
  rw [PMF.uniformOfFintype_bind_map]
  refine Cslib.Probability.PMF.uniformOfFintype_map_of_shift fun c => ?_
  obtain ⟨z, hz, hxz⟩ := hxs fun a => c a - O.decode (R *ᵥ fun _ => c a₀) (xs a)
  refine ⟨Equiv.addRight (c a₀, z), fun p => funext fun a => ?_⟩
  have hconst : (fun _ : Fin n => p.1 + c a₀) = (fun _ => p.1) + fun _ => c a₀ := rfl
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, hconst, mulVec_add, hz, add_zero,
    LinearOKVS.decode_add, LinearOKVS.decode_sub, Pi.add_apply]
  by_cases ha : a = a₀
  · subst ha
    have hz0 : O.decode z (xs a) = 0 := by
      rw [h₀]
      exact congrFun hz i₀
    have hc : O.decode (R *ᵥ fun _ => c a) (xs a) = c a := by
      rw [h₀]
      change (O.rowMatrix keys *ᵥ (R *ᵥ fun _ => c a)) i₀ = c a
      rw [mulVec_mulVec, hR, one_mulVec]
    rw [hz0, hc]
    ring
  · rw [hxz ⟨a, ha⟩]
    ring

/-- **Uniform decoding outside the span.** If `RowOutsideSpan O keys x`, then for every
reconstruction matrix `R` and every value vector `v`, decoding
`P ← encodeDist (O.rowMatrix keys) R v` at `x` is uniform on `F`. -/
theorem encodeDist_decode_eq_uniform (O : LinearOKVS K F m) (keys : Fin n → K)
    (R : Matrix (Fin m) (Fin n) F) (v : Fin n → F) {x : K} (hx : O.RowOutsideSpan keys x) :
    (encodeDist (O.rowMatrix keys) R v).map (fun P => O.decode P x) = PMF.uniformOfFintype F := by
  obtain ⟨z, hz, hxz⟩ := (O.rowOutsideSpan_iff_exists_ker_decode_one keys x).mp hx
  have hxs : O.RowsOutsideSpan keys fun _ : Unit => x :=
    fun w => ⟨w () • z, by simp [mulVec_smul, hz], fun _ => by simp [hxz]⟩
  have h := congrArg (PMF.map fun f : Unit → F => f ())
    (encodeDist_decode_pi_eq_uniform O keys R v hxs)
  rw [PMF.map_comp] at h
  rw [show (fun P => O.decode P x) = (fun f : Unit → F => f ()) ∘ fun P _ => O.decode P x from rfl,
    h]
  exact PMF.uniformOfFintype_map_equiv (Equiv.funUnique Unit F)

/-- Under `RowOutsideSpan O keys x`, a random encoding decodes to any fixed `t` at `x` with
probability exactly `1 / |F|`. -/
theorem encodeDist_decode_eq_prob (O : LinearOKVS K F m) (keys : Fin n → K)
    (R : Matrix (Fin m) (Fin n) F) (v : Fin n → F) {x : K} (hx : O.RowOutsideSpan keys x)
    (t : F) :
    ((encodeDist (O.rowMatrix keys) R v).toOuterMeasure {P | O.decode P x = t}).toReal =
      1 / Fintype.card F := by
  rw [show {P | O.decode P x = t} = (fun P => O.decode P x) ⁻¹' {t} from rfl,
    ← PMF.toOuterMeasure_map_apply, encodeDist_decode_eq_uniform O keys R v hx,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

omit [Fintype F] in
/-- The polynomial OKVS with `m ≥ n` slots admits a right inverse at any `n` distinct keys. -/
theorem vandermondeOKVS_exists_rightInv {keys : Fin n → F} (hkeys : Function.Injective keys)
    (hnm : n ≤ m) :
    ∃ R : Matrix (Fin m) (Fin n) F, (vandermondeOKVS F m).rowMatrix keys * R = 1 := by
  refine mulVec_surjective_iff_exists_right_inverse.mp fun v => ?_
  obtain ⟨w, hw⟩ := vandermondeOKVS_surjective hkeys v
  refine ⟨fun j => if h : (j : ℕ) < n then w ⟨j, h⟩ else 0, funext fun i => ?_⟩
  rw [← hw]
  simp only [mulVec, dotProduct, LinearOKVS.rowMatrix_apply, vandermondeOKVS]
  refine (Fintype.sum_of_injective (Fin.castLE hnm) (Fin.castLE_injective hnm) _ _
    (fun j hj => ?_) fun j => by simp).symm
  have hjn : ¬ (j : ℕ) < n := fun h => hj ⟨⟨j, h⟩, rfl⟩
  simp [hjn]

omit [Fintype F] in
/-- Decoding the polynomial OKVS at the coefficients of a polynomial of degree `< m` evaluates
the polynomial. -/
private theorem vandermondeOKVS_decode_coeff {p : Polynomial F} (hp : p.degree < m) (x : F) :
    (vandermondeOKVS F m).decode (fun j : Fin m => p.coeff j) x = p.eval x := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [LinearOKVS.decode]
  simp only [LinearOKVS.decode, vandermondeOKVS, dotProduct]
  rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hp0).2 hp),
    ← Fin.sum_univ_eq_sum_range (fun j => _) m]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype F] in
/-- **The polynomial OKVS has joint slack.** With `m ≥ n + |ι|` slots, distinct keys `xs` outside
the `n` encoded keys have rows jointly outside their span: for `q` interpolating
`w a / ∏ i, (xs a - keys i)` at the `xs a`, the coefficients of `∏ i, (X - keys i) * q` vanish at
every encoded key and decode to `w a` at `xs a`. -/
theorem vandermondeOKVS_rowsOutsideSpan {ι : Type*} [Fintype ι] {keys : Fin n → F} {xs : ι → F}
    (hm : n + Fintype.card ι ≤ m) (hxs : Function.Injective xs)
    (hx : ∀ a, xs a ∉ Set.range keys) : (vandermondeOKVS F m).RowsOutsideSpan keys xs := by
  classical
  intro w
  let base : Polynomial F := ∏ i, (Polynomial.X - Polynomial.C (keys i))
  have hbase (t : F) : base.eval t = ∏ i, (t - keys i) := by simp [base, Polynomial.eval_prod]
  have hne (a : ι) : base.eval (xs a) ≠ 0 := by
    rw [hbase]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun h => hx a ⟨i, h.symm⟩
  have hinj : Set.InjOn xs (Finset.univ : Finset ι) := hxs.injOn
  let q := Lagrange.interpolate Finset.univ xs fun a => w a / base.eval (xs a)
  have hdeg : (base * q).degree < m := by
    rcases eq_or_ne q 0 with hq | hq
    · simp [hq]
    have hb0 : base ≠ 0 := (Polynomial.monic_prod_of_monic _ _ fun i _ =>
      Polynomial.monic_X_sub_C (keys i)).ne_zero
    rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hb0 hq),
      Polynomial.natDegree_mul hb0 hq]
    have h1 : base.natDegree ≤ n := (Polynomial.natDegree_prod_le _ _).trans (by simp)
    have h2 : q.natDegree < Fintype.card ι := (Polynomial.natDegree_lt_iff_degree_lt hq).2
      (by simpa only [Finset.card_univ] using
        Lagrange.degree_interpolate_lt (r := fun a => w a / base.eval (xs a)) hinj)
    omega
  refine ⟨fun j : Fin m => (base * q).coeff j, funext fun i => ?_, fun a => ?_⟩
  · change (vandermondeOKVS F m).decode _ (keys i) = 0
    rw [vandermondeOKVS_decode_coeff hdeg, Polynomial.eval_mul, hbase,
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_mul]
  · rw [vandermondeOKVS_decode_coeff hdeg, Polynomial.eval_mul,
      Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ a), mul_div_cancel₀ _ (hne a)]

omit [Fintype F] in
/-- **The polynomial OKVS has slack.** With `m ≥ n + 1` slots, every key outside the `n` encoded
keys has its row outside their span (the one-key case of `vandermondeOKVS_rowsOutsideSpan`). -/
theorem vandermondeOKVS_rowOutsideSpan {keys : Fin n → F} (hm : n + 1 ≤ m) {x : F}
    (hx : x ∉ Set.range keys) : (vandermondeOKVS F m).RowOutsideSpan keys x := by
  obtain ⟨z, hz, hxz⟩ := vandermondeOKVS_rowsOutsideSpan (xs := fun _ : Unit => x)
    (by simpa using hm) (fun _ _ _ => rfl) (fun _ => hx) fun _ => 1
  exact (LinearOKVS.rowOutsideSpan_iff_exists_ker_decode_one _ _ _).2 ⟨z, hz, hxz ()⟩

omit [Fintype F] in
/-- The polynomial OKVS with `m ≥ n + 1` slots has slack at load `n`. -/
theorem vandermondeOKVS_hasSlack (hm : n + 1 ≤ m) : (vandermondeOKVS F m).HasSlack n :=
  fun _ _ hx => vandermondeOKVS_rowOutsideSpan hm hx

end Slack

end Cslib.Crypto.OKVS
