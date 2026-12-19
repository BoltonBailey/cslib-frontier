/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.QueryAccounting
public import CslibFrontier.Crypto.Protocols.BCS.ROM
public import CslibFrontier.Crypto.Protocols.WHIR.ConstrainedRS
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round WHIR as a Public-Coin Interactive Oracle Proof

This module instantiates the multi-round WHIR Interactive Oracle Proof of Proximity (IOPP)
for Constrained Reed–Solomon (`CRS`) codes ([ArnonChiesaFenziYogev2025], EUROCRYPT 2025,
ePrint 2024/1586, locator not verified) directly as a canonical
`Cslib.Crypto.Protocols.BCS.PublicCoinIOP` compatible with `BCS.Interactive`,
`BCS.QueryAccounting`, and the two-channel BCS random-oracle compiler `BCS.ROM`
([BenSassonChiesaSpooner2016]).

## Protocol layout (`3 * M + 1` rounds)

Given `params : WHIRParams F` with `M` iterations, initial log-degree `m₀` (`M ≤ m₀`),
table log-size `dMax`, per-round evaluation-domain log-sizes `domLog : Fin (M + 1) → ℕ`
(with smooth cosets `L_i = g_i · ⟨ω_i⟩` of size `2 ^ domLog i ≤ 2 ^ dMax`), `sOOD`
out-of-domain samples, `tShift` shift queries per iteration, and `tFinal` final consistency
queries:

* **Rate shrinkage.** Unlike FRI, each next-round domain `L_{i+1}` is chosen independently
  of the squared folded domain `L_i^{(2)}`: in particular, `WHIRParams.constantDomain` keeps
  `|L_i| = 2 ^ dMax` constant while halving the degree bound `2 ^ (m₀ - i)` every round,
  so the Reed–Solomon rate shrinks geometrically (`rate (i + 1) = rate i / 2`).
* **Rounds.** Each iteration `i : Fin M` occupies three public-coin rounds:
  - Round `3 * i`: prover commits the 3 coefficients `(h₀, h₁, h₂)` of the degree-`≤ 2`
    sumcheck polynomial `h_i`; verifier sends the folding challenge `α_i ∈ F`.
  - Round `3 * i + 1`: prover commits the folded word `f_{i+1}` on `L_{i+1}`; verifier sends
    `sOOD` out-of-domain sample points `z_i : Fin sOOD → F`.
  - Round `3 * i + 2`: prover commits the `sOOD` out-of-domain answers `y_i : Fin sOOD → F`;
    verifier sends `tShift` shift-query indices on `L_i^{(2)}` (uniform via mod-`2 ^ k`
    projection from `Fin (2 ^ dMax)`) together with the constraint-combining scalar `γ_i ∈ F`.
  The final round `3 * M` has the prover send all `2 ^ (m₀ - M)` coefficients of the final
  polynomial `fFinal` and the verifier sample `tFinal` consistency query positions on `L_M`.
* **Query complexity & BCS Merkle cost.** The proof-oracle opening list `whirQueries` has exact
  length `params.proofOracleQueries`, yielding `HasQueryBound` and BCS Merkle verification cost
  `params.proofOracleQueries * (dMax + 1)` (polylogarithmic in `2 ^ dMax` whenever `M`,
  `2 ^ mFinal`, `sOOD`, `tShift`, and `tFinal` are logarithmic/small).

## Main definitions

* `Cslib.Crypto.Protocols.WHIR.WHIRParams`, `Cslib.Crypto.Protocols.WHIR.WHIRParams.constantDomain`:
  multi-round WHIR parameter bundle and constant-domain geometric-rate-shrinkage constructor.
* `Cslib.Crypto.Protocols.WHIR.WHIRStmt`, `Cslib.Crypto.Protocols.WHIR.WHIRChal`:
  statement `(f₀, w₀, σ₀)` and public-coin challenge structure with uniform projection equivalences.
* `Cslib.Crypto.Protocols.WHIR.whirPadTable`, `Cslib.Crypto.Protocols.WHIR.whirRestrictTable`,
  `Cslib.Crypto.Protocols.WHIR.finModPow`: oracle table padding/restriction and exact uniform
  power-of-two modular index projection.
* `Cslib.Crypto.Protocols.WHIR.whirStateAt`, `Cslib.Crypto.Protocols.WHIR.whirWordAt`,
  `Cslib.Crypto.Protocols.WHIR.whirSumcheckPolyAt`: deterministic transcript state extraction.
* `Cslib.Crypto.Protocols.WHIR.whirIOP`: the `(3 * M + 1)`-round `PublicCoinIOP` instantiation.

## Main results

* `Cslib.Crypto.Protocols.WHIR.WHIRParams.constantDomain_rate_succ`,
  `Cslib.Crypto.Protocols.WHIR.WHIRParams.constantDomain_rate_eq`: geometric 2x rate shrinkage.
* `Cslib.Crypto.Protocols.WHIR.length_whirIOP_queries`,
  `Cslib.Crypto.Protocols.WHIR.whirIOP_hasQueryBound`,
  `Cslib.Crypto.Protocols.WHIR.isCostBounded_bcsMTCost_whirVerifyROM`: exact query complexity and
  BCS Merkle verification cost bound.
* `Cslib.Crypto.Protocols.WHIR.iopVerify_whirIOP_eq_true_iff`: exact mathematical characterization
  of `iopVerify (whirIOP params)`.
* `Cslib.Crypto.Protocols.WHIR.whirHonest_invariant`,
  `Cslib.Crypto.Protocols.WHIR.whirIOP_complete`,
  `Cslib.Crypto.Protocols.WHIR.whirBCS_verify_prove_eq_true`,
  `Cslib.Crypto.Protocols.WHIR.whirBCS_honestROMGame_eq_pure_true`: honest-prover round invariant
  and perfect completeness of WHIR as an IOP, under deterministic BCS, and in the two-channel BCS
  random-oracle model.

## References

* [G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, *WHIR: Reed–Solomon Proximity Testing with Super-Fast
  Verification*][ArnonChiesaFenziYogev2025] (EUROCRYPT 2025, ePrint 2024/1586, locator not
  verified).
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.WHIR

open Finset Polynomial Cslib.Code Cslib.Crypto.Protocols.FRI Cslib.Crypto.Protocols.BCS
open Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Table Padding, Uniform Mod-Power Projections, and Coefficient Evaluation -/

section BasicHelpers

variable {F : Type} [Field F]

/-- Pad a length-`n` word with zeros to an `OracleTable d F`. -/
def whirPadTable {n d : ℕ} (w : Fin n → F) : OracleTable d F :=
  fun j => if h : j.val < n then w ⟨j.val, h⟩ else 0

/-- Restrict an `OracleTable d F` to its active length-`n` prefix (`n ≤ 2 ^ d`). -/
def whirRestrictTable {n d : ℕ} (hn : n ≤ 2 ^ d) (π : OracleTable d F) : Fin n → F :=
  fun j => π ⟨j.val, lt_of_lt_of_le j.isLt hn⟩

@[simp, scoped grind =]
theorem whirPadTable_apply_of_lt {n d : ℕ} (w : Fin n → F)
    {j : Fin (2 ^ d)} (hj : j.val < n) :
    whirPadTable w j = w ⟨j.val, hj⟩ := by
  simp [whirPadTable, hj]

@[simp, scoped grind =]
theorem whirRestrictTable_whirPadTable {n d : ℕ} (hn : n ≤ 2 ^ d) (w : Fin n → F) :
    whirRestrictTable hn (whirPadTable w) = w := by
  funext j
  simp [whirRestrictTable]

/-- Transport a Boolean hypercube weight function across an equality of arities. -/
def castBoolFun {a b : ℕ} (h : a = b) (w : (Fin a → Bool) → F) : (Fin b → Bool) → F :=
  fun x => w (fun k => x ⟨k.val, h ▸ k.isLt⟩)

@[simp]
theorem hypercubeWeightSum_castBoolFun {a b : ℕ} (h : a = b) (w : (Fin a → Bool) → F) (f : F[X]) :
    hypercubeWeightSum b (castBoolFun h w) f = hypercubeWeightSum a w f := by
  subst h
  rfl

/-- Computable quadratic evaluation `c₀ + c₁ * x + c₂ * x²`. -/
def evalQuad (c₀ c₁ c₂ x : F) : F :=
  c₀ + c₁ * x + c₂ * (x * x)

/-- Quadratic polynomial `C c₀ + C c₁ * X + C c₂ * X ^ 2` corresponding to `(c₀, c₁, c₂)`. -/
noncomputable def quadPoly (c₀ c₁ c₂ : F) : F[X] :=
  C c₀ + C c₁ * X + C c₂ * X ^ 2

@[simp, scoped grind =]
theorem quadPoly_eval (c₀ c₁ c₂ x : F) : (quadPoly c₀ c₁ c₂).eval x = evalQuad c₀ c₁ c₂ x := by
  simp only [quadPoly, evalQuad, eval_add, eval_mul, eval_C, eval_X, sq]

/-- `quadPoly c₀ c₁ c₂` has degree at most `2`. -/
theorem degree_quadPoly_le (c₀ c₁ c₂ : F) : (quadPoly c₀ c₁ c₂).degree ≤ 2 := by
  unfold quadPoly
  compute_degree!

/-- Any polynomial of degree at most `2` equals `quadPoly (p.coeff 0) (p.coeff 1) (p.coeff 2)`. -/
theorem quadPoly_coeff_eq {p : F[X]} (hp : p.degree ≤ 2) :
    quadPoly (p.coeff 0) (p.coeff 1) (p.coeff 2) = p := by
  ext n
  have hgt : ∀ m > 2, p.coeff m = 0 := fun m hm =>
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (by exact_mod_cast hm))
  match n with
  | 0 => simp [quadPoly]
  | 1 => simp [quadPoly]
  | 2 => simp [quadPoly]
  | n + 3 =>
    simp [quadPoly, hgt (n + 3) (by omega)]

/-- Computable evaluation of a polynomial given by its coefficient vector `c : Fin K → F`. -/
def evalCoeffVec {K : ℕ} (c : Fin K → F) (x : F) : F :=
  ∑ k : Fin K, c k * x ^ k.val

/-- Computable hypercube weight sum of a polynomial given by its coefficient vector. -/
def hypercubeWeightSumVec (m : ℕ) (w : (Fin m → Bool) → F) (c : Fin (2 ^ m) → F) : F :=
  ∑ b : Fin m → Bool, w b * c (BitString.equivFin m b)

/-- Polynomial `∑ k, C (c k) * X ^ k` reconstructed from coefficient vector `c : Fin K → F`. -/
noncomputable def polyOfCoeffs {K : ℕ} (c : Fin K → F) : F[X] :=
  ∑ k : Fin K, C (c k) * X ^ k.val

@[simp]
theorem polyOfCoeffs_coeff {K : ℕ} (c : Fin K → F) (n : ℕ) :
    (polyOfCoeffs c).coeff n = if h : n < K then c ⟨n, h⟩ else 0 := by
  rw [polyOfCoeffs, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases h : n < K
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      have hne : n ≠ b.val := fun heq => hb (Fin.ext heq.symm)
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right fun (heq : n = b.val) => h (heq.symm ▸ b.isLt)

/-- `polyOfCoeffs c` has degree strictly less than `K`. -/
theorem degree_polyOfCoeffs_lt {K : ℕ} (c : Fin K → F) :
    (polyOfCoeffs c).degree < (K : ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe K)).mpr fun k _ => ?_)
  have hle : (C (c k) * X ^ k.val).degree ≤ ((k.val : ℕ) : WithBot ℕ) := by compute_degree!
  exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr k.isLt)

@[simp]
theorem polyOfCoeffs_eval {K : ℕ} (c : Fin K → F) (x : F) :
    (polyOfCoeffs c).eval x = evalCoeffVec c x := by
  rw [polyOfCoeffs, ← Polynomial.coe_evalRingHom, map_sum]
  simp [evalCoeffVec]

@[simp]
theorem hypercubeWeightSum_polyOfCoeffs (m : ℕ) (w : (Fin m → Bool) → F) (c : Fin (2 ^ m) → F) :
    hypercubeWeightSum m w (polyOfCoeffs c) = hypercubeWeightSumVec m w c := by
  unfold hypercubeWeightSum hypercubeWeightSumVec
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [polyOfCoeffs_coeff, dite_eq_left (BitString.equivFin m b).isLt]

/-- Recover `f` from its first `K` coefficients when `f.degree < K`. -/
theorem polyOfCoeffs_coeff_eq {K : ℕ} {f : F[X]} (hf : f.degree < (K : ℕ)) :
    polyOfCoeffs (fun k : Fin K => f.coeff k.val) = f := by
  ext n
  rw [polyOfCoeffs_coeff]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hf (by exact_mod_cast not_lt.mp h))).symm

/-- Power-of-two modular reduction `Fin (2 ^ d) → Fin (2 ^ k)`. -/
def finModPow {k d : ℕ} (x : Fin (2 ^ d)) : Fin (2 ^ k) :=
  ⟨x.val % 2 ^ k, Nat.mod_lt x.val (by positivity)⟩

/-- Exact quotient-remainder equivalence `Fin (2 ^ d) ≃ Fin (2 ^ k) × Fin (2 ^ (d - k))` whose
first projection is `finModPow`. -/
private def finModPowEquiv {k d : ℕ} (hk : k ≤ d) :
    Fin (2 ^ d) ≃ Fin (2 ^ k) × Fin (2 ^ (d - k)) where
  toFun x :=
    (finModPow x,
      ⟨x.val / 2 ^ k, (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by rw [← pow_add, Nat.sub_add_cancel hk]; exact x.isLt)⟩)
  invFun rq :=
    ⟨2 ^ k * rq.2.val + rq.1.val, by
      have h1 : rq.2.val + 1 ≤ 2 ^ (d - k) := rq.2.isLt
      have h2 : 2 ^ k * (rq.2.val + 1) ≤ 2 ^ d := by
        calc 2 ^ k * (rq.2.val + 1) ≤ 2 ^ k * 2 ^ (d - k) := Nat.mul_le_mul_left _ h1
          _ = 2 ^ d := by rw [← pow_add, Nat.add_sub_cancel' hk]
      have := rq.1.isLt
      rw [Nat.mul_add, mul_one] at h2
      omega⟩
  left_inv x := Fin.ext (by simp [finModPow, Nat.div_add_mod])
  right_inv rq := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp [finModPow, Nat.mod_eq_of_lt rq.1.isLt]
    · simp [Nat.mul_add_div (by positivity : 0 < 2 ^ k), Nat.div_eq_of_lt rq.1.isLt]

/-- Tuple quotient-remainder equivalence whose first projection reduces every coordinate via
`finModPow`. -/
private def finModPowFunEquiv {t k d : ℕ} (hk : k ≤ d) :
    (Fin t → Fin (2 ^ d)) ≃ (Fin t → Fin (2 ^ k)) × (Fin t → Fin (2 ^ (d - k))) where
  toFun f := (fun i => (finModPowEquiv hk (f i)).1, fun i => (finModPowEquiv hk (f i)).2)
  invFun pq i := (finModPowEquiv hk).symm (pq.1 i, pq.2 i)
  left_inv f := funext fun i => (finModPowEquiv hk).left_inv (f i)
  right_inv pq := Prod.ext
    (funext fun i => congrArg Prod.fst ((finModPowEquiv hk).right_inv (pq.1 i, pq.2 i)))
    (funext fun i => congrArg Prod.snd ((finModPowEquiv hk).right_inv (pq.1 i, pq.2 i)))

end BasicHelpers

/-! ### Section 2: WHIR Parameters, Rate Shrinkage, Statement, and Challenges -/

section ParamsAndChallenges

variable {F : Type} [Field F]

/-- Public parameters for an `M`-iteration (`3 * M + 1`-round) WHIR IOPP over `F`
([ArnonChiesaFenziYogev2025], EUROCRYPT 2025, ePrint 2024/1586, locator not verified). -/
structure WHIRParams (F : Type) [Field F] where
  /-- Number of WHIR folding-plus-OOD-plus-shift iterations. -/
  M : ℕ
  /-- Initial log-degree (`deg < 2 ^ m₀`). -/
  m₀ : ℕ
  /-- Maximum domain log-size (`OracleTable dMax F` has size `2 ^ dMax`). -/
  dMax : ℕ
  /-- Evaluation domain log-size `domLog i` at round `i : Fin (M + 1)` (`|L_i| = 2 ^ domLog i`). -/
  domLog : Fin (M + 1) → ℕ
  /-- Nonzero coset offset `gDom i` for evaluation domain `L_i`. -/
  gDom : Fin (M + 1) → F
  /-- Primitive `2 ^ domLog i`-th root of unity generating `L_i`. -/
  ωDom : Fin (M + 1) → F
  /-- Number of out-of-domain sample points per iteration. -/
  sOOD : ℕ
  /-- Number of shift queries per iteration. -/
  tShift : ℕ
  /-- Number of final consistency queries on `L_M`. -/
  tFinal : ℕ
  /-- Number of iterations does not exceed initial variable count. -/
  hM : M ≤ m₀
  /-- Each evaluation domain is at least as large as the corresponding RS dimension. -/
  hdom_ge : ∀ i : Fin (M + 1), m₀ - i.val ≤ domLog i
  /-- Each evaluation domain embeds into `OracleTable dMax F`. -/
  hdom_le : ∀ i : Fin (M + 1), domLog i ≤ dMax
  /-- Every coset offset is nonzero. -/
  hg : ∀ i : Fin (M + 1), gDom i ≠ 0
  /-- Every generator is a primitive `2 ^ domLog i`-th root of unity. -/
  hω : ∀ i : Fin (M + 1), IsPrimitiveRoot (ωDom i) (2 ^ domLog i)
  /-- Characteristic is not `2` (required for 2-to-1 coset folding). -/
  h2 : (2 : F) ≠ 0
  /-- Table fits the 3 sumcheck polynomial coefficients `(h₀, h₁, h₂)`. -/
  h3 : 3 ≤ 2 ^ dMax
  /-- Table fits the `sOOD` out-of-domain answers. -/
  hsOOD : sOOD ≤ 2 ^ dMax

namespace WHIRParams

/-- Number of remaining multilinear variables `m₀ - i` at iteration `i : Fin (M + 1)`. -/
abbrev vars (params : WHIRParams F) (i : Fin (params.M + 1)) : ℕ :=
  params.m₀ - i.val

/-- Final number of multilinear variables `m₀ - M`. -/
abbrev mFinal (params : WHIRParams F) : ℕ :=
  params.m₀ - params.M

/-- Reed–Solomon code dimension `2 ^ (m₀ - i)` at iteration `i : Fin (M + 1)`. -/
abbrev dim (params : WHIRParams F) (i : Fin (params.M + 1)) : ℕ :=
  2 ^ params.vars i

/-- Evaluation domain size `2 ^ domLog i` at iteration `i : Fin (M + 1)`. -/
abbrev domainSize (params : WHIRParams F) (i : Fin (params.M + 1)) : ℕ :=
  2 ^ params.domLog i

/-- Squared (folded) domain size `2 ^ (domLog i - 1)` for iteration `i : Fin M`. -/
abbrev halfDomainSize (params : WHIRParams F) (i : Fin params.M) : ℕ :=
  2 ^ (params.domLog i.castSucc - 1)

/-- Evaluation domain `L_i` at iteration `i : Fin (M + 1)`. -/
abbrev evalPt (params : WHIRParams F) (i : Fin (params.M + 1)) :
    Fin (params.domainSize i) → F :=
  cosetPoint (params.gDom i) (params.ωDom i) (params.domainSize i)

/-- Squared (folded) evaluation domain `L_i^{(2)}` for iteration `i : Fin M`. -/
abbrev sqEvalPt (params : WHIRParams F) (i : Fin params.M) :
    Fin (params.halfDomainSize i) → F :=
  cosetPoint (params.gDom i.castSucc ^ 2) (params.ωDom i.castSucc ^ 2) (params.halfDomainSize i)

/-- Reed–Solomon code rate `dim i / domainSize i` at iteration `i : Fin (M + 1)`. -/
def rate (params : WHIRParams F) (i : Fin (params.M + 1)) : ℚ :=
  (params.dim i : ℚ) / (params.domainSize i : ℚ)

/-- Total number of rounds `3 * M + 1` of the WHIR IOP. -/
abbrev numRounds (params : WHIRParams F) : ℕ :=
  3 * params.M + 1

/-- Exact number of committed proof-oracle openings read by `whirIOP.queries`:
`2 ^ m₀` when `M = 0`, and `M * (3 + sOOD) + (M - 1) * (2 * tShift) + 2 ^ (m₀ - M) + tFinal`
when `M ≥ 1` (independent of `2 ^ dMax`). -/
def proofOracleQueries (params : WHIRParams F) : ℕ :=
  if params.M = 0 then
    2 ^ params.m₀
  else
    params.M * (3 + params.sOOD) + (params.M - 1) * (2 * params.tShift) +
      2 ^ params.mFinal + params.tFinal

/-- Variable-count step identity `vars i.castSucc = vars i.succ + 1`. -/
theorem vars_castSucc_eq_succ (params : WHIRParams F) (i : Fin params.M) :
    params.vars i.castSucc = params.vars i.succ + 1 := by
  have := params.hM
  have := i.isLt
  change params.m₀ - i.val = params.m₀ - (i.val + 1) + 1
  omega

/-- Dimension halving identity `dim i.castSucc = 2 * dim i.succ`. -/
theorem dim_castSucc_eq_two_mul_succ (params : WHIRParams F) (i : Fin params.M) :
    params.dim i.castSucc = 2 * params.dim i.succ := by
  rw [dim, params.vars_castSucc_eq_succ i, pow_succ']

/-- Domain halving identity `domainSize i.castSucc = 2 * halfDomainSize i`. -/
theorem domainSize_eq_two_mul_half (params : WHIRParams F) (i : Fin params.M) :
    params.domainSize i.castSucc = 2 * params.halfDomainSize i := by
  have h1 : 1 ≤ params.domLog i.castSucc := by
    have := params.hM
    have := i.isLt
    have := params.hdom_ge i.castSucc
    simp only [Fin.val_castSucc] at this
    omega
  rw [domainSize, halfDomainSize, ← pow_succ', Nat.sub_add_cancel h1]

/-- Every domain size embeds into the table size `2 ^ dMax`. -/
theorem domainSize_le_table (params : WHIRParams F) (i : Fin (params.M + 1)) :
    params.domainSize i ≤ 2 ^ params.dMax :=
  Nat.pow_le_pow_right (by omega) (params.hdom_le i)

/-- Every folded domain log-size is at most `dMax`. -/
theorem halfDomLog_le_dMax (params : WHIRParams F) (i : Fin params.M) :
    params.domLog i.castSucc - 1 ≤ params.dMax :=
  (Nat.sub_le _ 1).trans (params.hdom_le i.castSucc)

/-- Every folded domain size embeds into the table size `2 ^ dMax`. -/
theorem halfDomainSize_le_table (params : WHIRParams F) (i : Fin params.M) :
    params.halfDomainSize i ≤ 2 ^ params.dMax :=
  Nat.pow_le_pow_right (by omega) (params.halfDomLog_le_dMax i)

/-- The final RS dimension `2 ^ mFinal` embeds into the table size `2 ^ dMax`. -/
theorem dim_last_le_table (params : WHIRParams F) :
    params.dim (Fin.last params.M) ≤ 2 ^ params.dMax :=
  (Nat.pow_le_pow_right (by omega) (params.hdom_ge (Fin.last params.M))).trans
    (params.domainSize_le_table (Fin.last params.M))

/-- `ωDom i` is a primitive `(2 * halfDomainSize i)`-th root of unity. -/
theorem isPrimitiveRoot_two_mul_half (params : WHIRParams F) (i : Fin params.M) :
    IsPrimitiveRoot (params.ωDom i.castSucc) (2 * params.halfDomainSize i) := by
  simpa only [← params.domainSize_eq_two_mul_half i] using params.hω i.castSucc

/-- `evalPt i` is injective on `Fin (domainSize i)`. -/
theorem evalPt_injective (params : WHIRParams F) (i : Fin (params.M + 1)) :
    Function.Injective (params.evalPt i) :=
  cosetPoint_injective (params.hg i) (params.hω i)

/-- `sqEvalPt i` is injective on `Fin (halfDomainSize i)`. -/
theorem sqEvalPt_injective (params : WHIRParams F) (i : Fin params.M) :
    Function.Injective (params.sqEvalPt i) := by
  have hω2 : IsPrimitiveRoot (params.ωDom i.castSucc ^ 2) (params.halfDomainSize i) := by
    simpa only [Nat.mul_div_cancel_left _ two_pos] using
      (params.isPrimitiveRoot_two_mul_half i).pow_of_dvd (by decide : (2 : ℕ) ≠ 0)
        (dvd_mul_right 2 _)
  exact cosetPoint_injective (pow_ne_zero 2 (params.hg i.castSucc)) hω2

/-- Construct constant-domain WHIR parameters (`domLog _ = d`) demonstrating WHIR's geometric
2x rate shrinkage (`rate (i + 1) = rate i / 2`). -/
def constantDomain (M m₀ d sOOD tShift tFinal : ℕ) (g ω : F)
    (hM : M ≤ m₀) (hm₀ : m₀ ≤ d) (hd : 2 ≤ d) (hsOOD : sOOD ≤ 2 ^ d)
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot ω (2 ^ d)) : WHIRParams F where
  M := M
  m₀ := m₀
  dMax := d
  domLog := fun _ => d
  gDom := fun _ => g
  ωDom := fun _ => ω
  sOOD := sOOD
  tShift := tShift
  tFinal := tFinal
  hM := hM
  hdom_ge := fun i => (Nat.sub_le m₀ i.val).trans hm₀
  hdom_le := fun _ => le_rfl
  hg := fun _ => hg
  hω := fun _ => hω
  h2 := h2
  h3 := by
    have : 4 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hd
    omega
  hsOOD := hsOOD

/-- **Geometric rate halving for constant-domain WHIR:** every iteration cuts the Reed–Solomon
code rate strictly in half (`rate (i + 1) = rate i / 2`). -/
theorem constantDomain_rate_succ (M m₀ d sOOD tShift tFinal : ℕ) (g ω : F)
    (hM : M ≤ m₀) (hm₀ : m₀ ≤ d) (hd : 2 ≤ d) (hsOOD : sOOD ≤ 2 ^ d)
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot ω (2 ^ d)) (i : Fin M) :
    (constantDomain M m₀ d sOOD tShift tFinal g ω hM hm₀ hd hsOOD hg h2 hω).rate i.succ =
      (constantDomain M m₀ d sOOD tShift tFinal g ω hM hm₀ hd hsOOD hg h2 hω).rate i.castSucc /
        2 := by
  let p := constantDomain M m₀ d sOOD tShift tFinal g ω hM hm₀ hd hsOOD hg h2 hω
  change p.rate i.succ = p.rate i.castSucc / 2
  have hdim : (p.dim i.castSucc : ℚ) = 2 * (p.dim i.succ : ℚ) := by
    exact_mod_cast p.dim_castSucc_eq_two_mul_succ i
  have hdom : p.domainSize i.castSucc = p.domainSize i.succ := rfl
  unfold rate
  rw [hdim, hdom]
  ring

/-- **Exponential rate shrinkage for constant-domain WHIR:** at iteration `i`, the code rate equals
`rate 0 / 2 ^ i`. -/
theorem constantDomain_rate_eq (M m₀ d sOOD tShift tFinal : ℕ) (g ω : F)
    (hM : M ≤ m₀) (hm₀ : m₀ ≤ d) (hd : 2 ≤ d) (hsOOD : sOOD ≤ 2 ^ d)
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot ω (2 ^ d)) (i : Fin (M + 1)) :
    (constantDomain M m₀ d sOOD tShift tFinal g ω hM hm₀ hd hsOOD hg h2 hω).rate i =
      (constantDomain M m₀ d sOOD tShift tFinal g ω hM hm₀ hd hsOOD hg h2 hω).rate 0 /
        (2 : ℚ) ^ i.val := by
  have hi : i.val ≤ m₀ := by have := i.isLt; omega
  have hpow : (2 : ℚ) ^ (m₀ - i.val) * (2 : ℚ) ^ i.val = (2 : ℚ) ^ m₀ := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hne : ((2 : ℚ) ^ i.val) ≠ 0 := by positivity
  simp only [rate, dim, domainSize, vars, constantDomain, Fin.val_zero, Nat.sub_zero,
    Nat.cast_pow, Nat.cast_ofNat, div_div]
  rw [eq_div_iff (mul_ne_zero (by positivity) hne)]
  calc ((2 : ℚ) ^ (m₀ - i.val) / (2 : ℚ) ^ d) * ((2 : ℚ) ^ d * (2 : ℚ) ^ i.val)
      = (2 : ℚ) ^ (m₀ - i.val) * (2 : ℚ) ^ i.val := by field_simp
    _ = (2 : ℚ) ^ m₀ := hpow

end WHIRParams

/-- Statement for a WHIR IOPP instance: input word `f₀` (padded to `OracleTable dMax F`), initial
hypercube weight function `w₀`, and claimed weighted sum `σ₀`. -/
structure WHIRStmt (params : WHIRParams F) where
  /-- Input oracle word `f₀` on `L₀` (padded to `OracleTable params.dMax F`). -/
  f₀ : OracleTable params.dMax F
  /-- Initial Boolean hypercube weight function `w₀ : (Fin params.m₀ → Bool) → F`. -/
  w₀ : (Fin params.m₀ → Bool) → F
  /-- Initial claimed constraint value `σ₀ : F`. -/
  σ₀ : F

instance [DecidableEq F] (params : WHIRParams F) : DecidableEq (WHIRStmt params) := fun a b =>
  decidable_of_iff
    ((∀ i, a.f₀ i = b.f₀ i) ∧ (∀ x, a.w₀ x = b.w₀ x) ∧ a.σ₀ = b.σ₀)
    (by cases a; cases b; simp [funext_iff])

/-- Honest completeness relation for WHIR: witness polynomial `f : F[X]` has degree `< 2 ^ m₀`,
evaluates to `stmt.f₀` on `L₀`, and satisfies the initial hypercube weight constraint `(w₀, σ₀)`. -/
def WHIRParams.completenessRel (params : WHIRParams F) (stmt : WHIRStmt params) (f : F[X]) :
    Prop :=
  f.degree < (2 ^ params.m₀ : ℕ) ∧
    (∀ j : Fin (params.domainSize 0),
      stmt.f₀ ⟨j.val, lt_of_lt_of_le j.isLt (params.domainSize_le_table 0)⟩ =
        f.eval (params.evalPt 0 j)) ∧
    hypercubeWeightSum params.m₀ stmt.w₀ f = stmt.σ₀

/-- Existence of a `completenessRel` witness is equivalent to membership of the restricted input
word in `constrainedRS`. -/
theorem WHIRParams.exists_completenessRel_iff (params : WHIRParams F) (stmt : WHIRStmt params) :
    (∃ f : F[X], params.completenessRel stmt f) ↔
      whirRestrictTable (params.domainSize_le_table 0) stmt.f₀ ∈
        constrainedRS (params.evalPt 0) params.m₀ stmt.w₀ stmt.σ₀ := by
  constructor
  · rintro ⟨f, hdeg, heval, hsum⟩
    exact ⟨f, hdeg, fun j => (heval j).symm, hsum⟩
  · rintro ⟨f, hdeg, heval, hsum⟩
    exact ⟨f, hdeg, fun j => (heval j).symm, hsum⟩

/-- Public-coin verifier challenge for each round of `whirIOP`. Different sub-rounds consume
different projections (`foldScalar` in round `3 * i`, `oodPts` in round `3 * i + 1`,
`(shiftIdxs, combineChal)` in round `3 * i + 2`, and `finalIdxs` in round `3 * M`). -/
structure WHIRChal (F : Type) (dMax sOOD tShift tFinal : ℕ) where
  /-- Sumcheck/folding challenge `α ∈ F`. -/
  foldScalar : F
  /-- Out-of-domain sample points `z : Fin sOOD → F`. -/
  oodPts : Fin sOOD → F
  /-- Shift query positions (projected mod `2 ^ (domLog i - 1)`). -/
  shiftIdxs : Fin tShift → Fin (2 ^ dMax)
  /-- Constraint-combining scalar `γ ∈ F`. -/
  combineChal : F
  /-- Final consistency query positions (projected mod `2 ^ domLog M`). -/
  finalIdxs : Fin tFinal → Fin (2 ^ dMax)

/-- Product equivalence for `WHIRChal`, yielding `Fintype` and uniform marginal identities. -/
def whirChalEquiv (F : Type) (dMax sOOD tShift tFinal : ℕ) :
    WHIRChal F dMax sOOD tShift tFinal ≃
      F × (Fin sOOD → F) × (Fin tShift → Fin (2 ^ dMax)) × F × (Fin tFinal → Fin (2 ^ dMax)) where
  toFun c := (c.foldScalar, c.oodPts, c.shiftIdxs, c.combineChal, c.finalIdxs)
  invFun
    | (α, z, s, g, f) => ⟨α, z, s, g, f⟩
  left_inv _ := rfl
  right_inv
    | (_, _, _, _, _) => rfl

instance [Fintype F] {dMax sOOD tShift tFinal : ℕ} :
    Fintype (WHIRChal F dMax sOOD tShift tFinal) :=
  Fintype.ofEquiv _ (whirChalEquiv F dMax sOOD tShift tFinal).symm

instance [Nonempty F] {dMax sOOD tShift tFinal : ℕ} :
    Nonempty (WHIRChal F dMax sOOD tShift tFinal) :=
  ⟨⟨Classical.arbitrary F, fun _ => Classical.arbitrary F,
    fun _ => ⟨0, by positivity⟩, Classical.arbitrary F, fun _ => ⟨0, by positivity⟩⟩⟩

instance [DecidableEq F] {dMax sOOD tShift tFinal : ℕ} :
    DecidableEq (WHIRChal F dMax sOOD tShift tFinal) := fun a b =>
  decidable_of_iff
    (a.foldScalar = b.foldScalar ∧ (∀ r, a.oodPts r = b.oodPts r) ∧
      (∀ t, a.shiftIdxs t = b.shiftIdxs t) ∧ a.combineChal = b.combineChal ∧
      (∀ t, a.finalIdxs t = b.finalIdxs t))
    (by cases a; cases b; simp [funext_iff])

/-- Marginal identity: `foldScalar` of a uniform `WHIRChal` is uniform on `F`. -/
theorem toOuterMeasure_whirChal_foldScalar [Fintype F] {dMax sOOD tShift tFinal : ℕ}
    (P : F → Prop) :
    (PMF.uniformOfFintype (WHIRChal F dMax sOOD tShift tFinal)).toOuterMeasure
        {c | P c.foldScalar} =
      (PMF.uniformOfFintype F).toOuterMeasure {α | P α} :=
  PMF.toOuterMeasure_uniformOfFintype_fst (whirChalEquiv F dMax sOOD tShift tFinal) P

/-- Marginal identity: `oodPts` of a uniform `WHIRChal` is uniform on `Fin sOOD → F`. -/
theorem toOuterMeasure_whirChal_oodPts [Fintype F] {dMax sOOD tShift tFinal : ℕ}
    (P : (Fin sOOD → F) → Prop) :
    (PMF.uniformOfFintype (WHIRChal F dMax sOOD tShift tFinal)).toOuterMeasure
        {c | P c.oodPts} =
      (PMF.uniformOfFintype (Fin sOOD → F)).toOuterMeasure {z | P z} := by
  let e : WHIRChal F dMax sOOD tShift tFinal ≃
      (Fin sOOD → F) × (F × (Fin tShift → Fin (2 ^ dMax)) × F × (Fin tFinal → Fin (2 ^ dMax))) :=
    { toFun := fun c => (c.oodPts, c.foldScalar, c.shiftIdxs, c.combineChal, c.finalIdxs)
      invFun := fun (z, α, s, g, f) => ⟨α, z, s, g, f⟩
      left_inv := fun _ => rfl
      right_inv := fun (_, _, _, _, _) => rfl }
  exact PMF.toOuterMeasure_uniformOfFintype_fst e P

/-- Marginal identity: `(fun t => finModPow (c.shiftIdxs t), c.combineChal)` of a uniform
`WHIRChal` is uniform on `(Fin tShift → Fin (2 ^ k)) × F` whenever `k ≤ dMax`. -/
theorem toOuterMeasure_whirChal_shiftCombine [Fintype F] {dMax sOOD tShift tFinal k : ℕ}
    (hk : k ≤ dMax) (P : ((Fin tShift → Fin (2 ^ k)) × F) → Prop) :
    (PMF.uniformOfFintype (WHIRChal F dMax sOOD tShift tFinal)).toOuterMeasure
        {c | P (fun t => finModPow (c.shiftIdxs t), c.combineChal)} =
      (PMF.uniformOfFintype ((Fin tShift → Fin (2 ^ k)) × F)).toOuterMeasure {qg | P qg} := by
  let e : WHIRChal F dMax sOOD tShift tFinal ≃
      ((Fin tShift → Fin (2 ^ k)) × F) ×
        ((Fin tShift → Fin (2 ^ (dMax - k))) × F × (Fin sOOD → F) ×
          (Fin tFinal → Fin (2 ^ dMax))) :=
    { toFun := fun c =>
        (((finModPowFunEquiv hk c.shiftIdxs).1, c.combineChal),
          ((finModPowFunEquiv hk c.shiftIdxs).2, c.foldScalar, c.oodPts, c.finalIdxs))
      invFun := fun ((lo, g), (hi, α, z, f)) =>
        ⟨α, z, (finModPowFunEquiv hk).symm (lo, hi), g, f⟩
      left_inv := fun c => by cases c; simp only [Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun ((lo, g), (hi, α, z, f)) => by simp }
  exact PMF.toOuterMeasure_uniformOfFintype_fst e P

/-- Marginal identity: `fun t => finModPow (c.finalIdxs t)` of a uniform `WHIRChal` is uniform
on `Fin tFinal → Fin (2 ^ k)` whenever `k ≤ dMax`. -/
theorem toOuterMeasure_whirChal_finalIdxs [Fintype F] {dMax sOOD tShift tFinal k : ℕ}
    (hk : k ≤ dMax) (P : (Fin tFinal → Fin (2 ^ k)) → Prop) :
    (PMF.uniformOfFintype (WHIRChal F dMax sOOD tShift tFinal)).toOuterMeasure
        {c | P fun t => finModPow (c.finalIdxs t)} =
      (PMF.uniformOfFintype (Fin tFinal → Fin (2 ^ k))).toOuterMeasure {q | P q} := by
  let e : WHIRChal F dMax sOOD tShift tFinal ≃
      (Fin tFinal → Fin (2 ^ k)) ×
        ((Fin tFinal → Fin (2 ^ (dMax - k))) × F × (Fin sOOD → F) ×
          (Fin tShift → Fin (2 ^ dMax)) × F) :=
    { toFun := fun c =>
        ((finModPowFunEquiv hk c.finalIdxs).1,
          ((finModPowFunEquiv hk c.finalIdxs).2, c.foldScalar, c.oodPts,
            c.shiftIdxs, c.combineChal))
      invFun := fun (lo, (hi, α, z, s, g)) =>
        ⟨α, z, s, g, (finModPowFunEquiv hk).symm (lo, hi)⟩
      left_inv := fun c => by cases c; simp only [Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun (lo, (hi, α, z, s, g)) => by simp }
  exact PMF.toOuterMeasure_uniformOfFintype_fst e P

end ParamsAndChallenges

/-! ### Section 3: Transcript State Evolution, Honest Prover, Verifier, and `whirIOP` -/

section Protocol

variable {F : Type} [Field F]

/-- Shorthand for the challenge type of `params : WHIRParams F`. -/
abbrev WHIRChalOf (params : WHIRParams F) : Type :=
  WHIRChal F params.dMax params.sOOD params.tShift params.tFinal

/-- Reduced shift query index in `Fin (params.halfDomainSize i)` from a round challenge. -/
def WHIRParams.shiftIdx (params : WHIRParams F) (i : Fin params.M) (c : WHIRChalOf params)
    (t : Fin params.tShift) : Fin (params.halfDomainSize i) :=
  finModPow (c.shiftIdxs t)

/-- Reduced final consistency query index in `Fin (params.domainSize (Fin.last M))`. -/
def WHIRParams.finalIdx (params : WHIRParams F) (c : WHIRChalOf params)
    (t : Fin params.tFinal) : Fin (params.domainSize (Fin.last params.M)) :=
  finModPow (c.finalIdxs t)

/-- Positive fiber table index `j < 2 ^ dMax` for shift query `j : Fin (halfDomainSize i)`. -/
def WHIRParams.shiftPosTableIdx (params : WHIRParams F) (i : Fin params.M)
    (j : Fin (params.halfDomainSize i)) : Fin (2 ^ params.dMax) :=
  ⟨j.val, lt_of_lt_of_le j.isLt (params.halfDomainSize_le_table i)⟩

/-- Negative fiber table index `j + halfDomainSize i < 2 ^ dMax` for shift query `j`. -/
def WHIRParams.shiftNegTableIdx (params : WHIRParams F) (i : Fin params.M)
    (j : Fin (params.halfDomainSize i)) : Fin (2 ^ params.dMax) :=
  ⟨j.val + params.halfDomainSize i, by
    have h1 := j.isLt
    have h2 := params.domainSize_le_table i.castSucc
    have h3 := params.domainSize_eq_two_mul_half i
    omega⟩

/-- One WHIR constraint-update step combining the sumcheck-folded constraint `(w', σ')` with the
`sOOD` OOD claims `(z, y)` and `tShift` shift claims `(x, v)` via random scalar `γ`. -/
def whirStepState (params : WHIRParams F) (i : Fin params.M)
    (w : (Fin (params.vars i.castSucc) → Bool) → F) (h₀ h₁ h₂ α : F)
    (z y : Fin params.sOOD → F) (shiftIdxs : Fin params.tShift → Fin (params.halfDomainSize i))
    (v : Fin params.tShift → F) (γ : F) :
    ((Fin (params.vars i.succ) → Bool) → F) × F :=
  let w' := foldWeight (castBoolFun (params.vars_castSucc_eq_succ i) w) α
  let σ' := evalQuad h₀ h₁ h₂ α
  let x : Fin params.tShift → F := fun t => params.sqEvalPt i (shiftIdxs t)
  (combineWeights (params.vars i.succ) w' (Fin.append z x) γ,
    combineTargets σ' (Fin.append y v) γ)

/-- Active word `f_k : Fin (params.domainSize ⟨k, hk⟩) → F` at iteration `k ≤ M` (`stmt.f₀` when
`k = 0`, and oracle table `3 * (k - 1) + 1` when `k > 0`). -/
def whirWordAt (params : WHIRParams F) (stmt : WHIRStmt params)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) :
    (k : ℕ) → (hk : k ≤ params.M) → Fin (params.domainSize ⟨k, Nat.lt_succ_of_le hk⟩) → F
  | 0, _ => whirRestrictTable (params.domainSize_le_table 0) stmt.f₀
  | k + 1, hk =>
    whirRestrictTable (params.domainSize_le_table ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      (oracles ⟨3 * k + 1, by simp only [WHIRParams.numRounds]; omega⟩)

/-- Active word `f_i` reindexed as `Fin (2 * params.halfDomainSize i) → F` for `affineFoldWord`. -/
def whirWordHalfAt (params : WHIRParams F) (stmt : WHIRStmt params)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) (i : Fin params.M) :
    Fin (2 * params.halfDomainSize i) → F :=
  fun j => whirWordAt params stmt oracles i.val (Nat.le_of_lt i.isLt)
    ⟨j.val, (params.domainSize_eq_two_mul_half i).symm ▸ j.isLt⟩

/-- Folded word `affineFoldWord (gDom i) (ωDom i) f_i α_i` on `L_i^{(2)}`. -/
def whirFoldedWordAt (params : WHIRParams F) (stmt : WHIRStmt params)
    (oracles : Fin params.numRounds → OracleTable params.dMax F)
    (chals : Fin params.numRounds → WHIRChalOf params) (i : Fin params.M) :
    Fin (params.halfDomainSize i) → F :=
  affineFoldWord (params.gDom i.castSucc) (params.ωDom i.castSucc)
    (whirWordHalfAt params stmt oracles i)
    (chals ⟨3 * i.val, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar

/-- Sumcheck polynomial coefficients `(h₀, h₁, h₂)` committed in round `3 * i`. -/
def whirSumcheckCoeffsAt (params : WHIRParams F)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) (i : Fin params.M) :
    F × F × F :=
  let π := oracles ⟨3 * i.val, by simp only [WHIRParams.numRounds]; omega⟩
  (π ⟨0, by have := params.h3; omega⟩,
   π ⟨1, by have := params.h3; omega⟩,
   π ⟨2, by have := params.h3; omega⟩)

/-- Sumcheck polynomial `h_i ∈ F[X]` committed in round `3 * i`. -/
noncomputable def whirSumcheckPolyAt (params : WHIRParams F)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) (i : Fin params.M) : F[X] :=
  match whirSumcheckCoeffsAt params oracles i with
  | (h₀, h₁, h₂) => quadPoly h₀ h₁ h₂

/-- Out-of-domain answers `y_i : Fin sOOD → F` committed in round `3 * i + 2`. -/
def whirOODAnswersAt (params : WHIRParams F)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) (i : Fin params.M) :
    Fin params.sOOD → F :=
  fun r => oracles ⟨3 * i.val + 2, by simp only [WHIRParams.numRounds]; omega⟩
    ⟨r.val, lt_of_lt_of_le r.isLt params.hsOOD⟩

/-- Final polynomial coefficient vector `cFinal : Fin (2 ^ mFinal) → F` committed in round
`3 * M`. -/
def whirFinalCoeffsAt (params : WHIRParams F)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) :
    Fin (params.dim (Fin.last params.M)) → F :=
  whirRestrictTable params.dim_last_le_table (oracles (Fin.last (3 * params.M)))

/-- Active CRS constraint state `(w_k, σ_k)` at the start of iteration `k ≤ M`. -/
def whirStateAt (params : WHIRParams F) (stmt : WHIRStmt params)
    (oracles : Fin params.numRounds → OracleTable params.dMax F)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    (k : ℕ) → (hk : k ≤ params.M) →
      ((Fin (params.vars ⟨k, Nat.lt_succ_of_le hk⟩) → Bool) → F) × F
  | 0, _ => (stmt.w₀, stmt.σ₀)
  | k + 1, hk =>
    let i : Fin params.M := ⟨k, hk⟩
    let prev := whirStateAt params stmt oracles chals k (Nat.le_of_lt hk)
    let α := (chals ⟨3 * k, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar
    let z := (chals ⟨3 * k + 1, by simp only [WHIRParams.numRounds]; omega⟩).oodPts
    let y := whirOODAnswersAt params oracles i
    let cOOD := chals ⟨3 * k + 2, by simp only [WHIRParams.numRounds]; omega⟩
    let shiftIdxs := fun t => params.shiftIdx i cOOD t
    let v := fun t => whirFoldedWordAt params stmt oracles chals i (shiftIdxs t)
    match whirSumcheckCoeffsAt params oracles i with
    | (h₀, h₁, h₂) => whirStepState params i prev.1 h₀ h₁ h₂ α z y shiftIdxs v cOOD.combineChal

/-- Causality of `whirWordAt`: depends only on rounds `< 3 * k`. -/
theorem whirWordAt_congr (params : WHIRParams F) (stmt : WHIRStmt params)
    {o₁ o₂ : Fin params.numRounds → OracleTable params.dMax F}
    {k : ℕ} (hk : k ≤ params.M)
    (ho : ∀ j : Fin params.numRounds, j.val < 3 * k → o₁ j = o₂ j) :
    whirWordAt params stmt o₁ k hk = whirWordAt params stmt o₂ k hk := by
  cases k with
  | zero => rfl
  | succ k =>
    have hlt : 3 * k + 1 < params.numRounds := by simp only [WHIRParams.numRounds]; omega
    have ho1 := ho ⟨3 * k + 1, hlt⟩ (show 3 * k + 1 < 3 * (k + 1) by omega)
    simp only [whirWordAt, ho1]

/-- Causality of `whirStateAt`: depends only on rounds `< 3 * k`. -/
theorem whirStateAt_congr (params : WHIRParams F) (stmt : WHIRStmt params)
    {o₁ o₂ : Fin params.numRounds → OracleTable params.dMax F}
    {c₁ c₂ : Fin params.numRounds → WHIRChalOf params}
    {k : ℕ} (hk : k ≤ params.M)
    (ho : ∀ j : Fin params.numRounds, j.val < 3 * k → o₁ j = o₂ j)
    (hc : ∀ j : Fin params.numRounds, j.val < 3 * k → c₁ j = c₂ j) :
    whirStateAt params stmt o₁ c₁ k hk = whirStateAt params stmt o₂ c₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkM : k < params.M := hk
    have hprev := ih (Nat.le_of_lt hk) (fun j hj => ho j (by omega)) (fun j hj => hc j (by omega))
    have hw : whirWordAt params stmt o₁ k (Nat.le_of_lt hk) =
        whirWordAt params stmt o₂ k (Nat.le_of_lt hk) :=
      whirWordAt_congr params stmt (Nat.le_of_lt hk) (fun j hj => ho j (by omega))
    have hlt0 : 3 * k < params.numRounds := by simp only [WHIRParams.numRounds]; omega
    have hlt1 : 3 * k + 1 < params.numRounds := by simp only [WHIRParams.numRounds]; omega
    have hlt2 : 3 * k + 2 < params.numRounds := by simp only [WHIRParams.numRounds]; omega
    have ho0 := ho ⟨3 * k, hlt0⟩ (show 3 * k < 3 * (k + 1) by omega)
    have ho2 := ho ⟨3 * k + 2, hlt2⟩ (show 3 * k + 2 < 3 * (k + 1) by omega)
    have hc0 := hc ⟨3 * k, hlt0⟩ (show 3 * k < 3 * (k + 1) by omega)
    have hc1 := hc ⟨3 * k + 1, hlt1⟩ (show 3 * k + 1 < 3 * (k + 1) by omega)
    have hc2 := hc ⟨3 * k + 2, hlt2⟩ (show 3 * k + 2 < 3 * (k + 1) by omega)
    unfold whirStateAt whirSumcheckCoeffsAt whirOODAnswersAt whirFoldedWordAt whirWordHalfAt
    dsimp only
    simp only [hprev, hw, ho0, ho2, hc0, hc1, hc2]

/-! #### Honest Prover -/

/-- Honest prover's folded polynomial at iteration `k ≤ M`, computed strictly causally from the
preceding folding challenges `α_0, ..., α_{k-1}`. -/
noncomputable def whirHonestPoly (params : WHIRParams F) (f₀Poly : F[X])
    {j : ℕ} (prev : Fin j → WHIRChalOf params) :
    (k : ℕ) → (hjk : 3 * k ≤ j) → F[X]
  | 0, _ => f₀Poly
  | k + 1, hjk =>
    affineFoldPoly (whirHonestPoly params f₀Poly prev k (by omega))
      (prev ⟨3 * k, by omega⟩).foldScalar

/-- Honest prover's folded polynomial evaluated using a full challenge vector `chals`. -/
noncomputable def whirHonestPolyFull (params : WHIRParams F) (f₀Poly : F[X])
    (chals : Fin params.numRounds → WHIRChalOf params) : (k : ℕ) → (hk : k ≤ params.M) → F[X]
  | 0, _ => f₀Poly
  | k + 1, hk =>
    affineFoldPoly (whirHonestPolyFull params f₀Poly chals k (Nat.le_of_lt hk))
      (chals ⟨3 * k, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar

/-- Degree invariant: `whirHonestPolyFull` has degree `< 2 ^ (m₀ - k)`. -/
theorem degree_whirHonestPolyFull_lt (params : WHIRParams F) {f₀Poly : F[X]}
    (hdeg : f₀Poly.degree < (2 ^ params.m₀ : ℕ))
    (chals : Fin params.numRounds → WHIRChalOf params) :
    ∀ (k : ℕ) (hk : k ≤ params.M),
      (whirHonestPolyFull params f₀Poly chals k hk).degree <
        (params.dim ⟨k, Nat.lt_succ_of_le hk⟩ : ℕ)
  | 0, _ => by simpa [whirHonestPolyFull, WHIRParams.dim, WHIRParams.vars] using hdeg
  | k + 1, hk => by
    have ih : (whirHonestPolyFull params f₀Poly chals k (Nat.le_of_lt hk)).degree <
        (params.dim (⟨k, hk⟩ : Fin params.M).castSucc : ℕ) :=
      degree_whirHonestPolyFull_lt params hdeg chals k (Nat.le_of_lt hk)
    rw [params.dim_castSucc_eq_two_mul_succ ⟨k, hk⟩] at ih
    exact degree_affineFoldPoly_lt ih _

/-- Prefix agreement for `whirHonestPoly` vs `whirHonestPolyFull`. -/
theorem whirHonestPoly_prefixChallenges (params : WHIRParams F) (f₀Poly : F[X])
    (chals : Fin params.numRounds → WHIRChalOf params) (j : Fin params.numRounds) :
    ∀ (k : ℕ) (hk : k ≤ params.M) (hjk : 3 * k ≤ j.val),
      whirHonestPoly params f₀Poly (prefixChallenges chals j) k hjk =
        whirHonestPolyFull params f₀Poly chals k hk
  | 0, _, _ => rfl
  | k + 1, hk, hjk => by
    simp only [whirHonestPoly, whirHonestPolyFull, prefixChallenges,
      whirHonestPoly_prefixChallenges params f₀Poly chals j k (Nat.le_of_lt hk) (by omega)]

/-- Honest prover's active weight function `w_k` at iteration `k ≤ M`, computed strictly causally
from `prev : Fin j → WHIRChalOf params` (`3 * k ≤ j`). -/
noncomputable def whirHonestWeight (params : WHIRParams F) (stmt : WHIRStmt params)
    {j : ℕ} (prev : Fin j → WHIRChalOf params) :
    (k : ℕ) → (hk : k ≤ params.M) → (hjk : 3 * k ≤ j) →
      (Fin (params.vars ⟨k, Nat.lt_succ_of_le hk⟩) → Bool) → F
  | 0, _, _ => stmt.w₀
  | k + 1, hk, hjk =>
    let i : Fin params.M := ⟨k, hk⟩
    let wPrev := whirHonestWeight params stmt prev k (Nat.le_of_lt hk) (by omega)
    let α := (prev ⟨3 * k, by omega⟩).foldScalar
    let w' := foldWeight (castBoolFun (params.vars_castSucc_eq_succ i) wPrev) α
    let z := (prev ⟨3 * k + 1, by omega⟩).oodPts
    let cOOD := prev ⟨3 * k + 2, by omega⟩
    let x : Fin params.tShift → F := fun t => params.sqEvalPt i (params.shiftIdx i cOOD t)
    combineWeights (params.vars i.succ) w' (Fin.append z x) cOOD.combineChal

/-- Honest WHIR prover round function for round `j : Fin (3 * M + 1)`. -/
noncomputable def whirProveRound (params : WHIRParams F) (j : Fin params.numRounds)
    (stmt : WHIRStmt params) (f₀Poly : F[X]) (prev : Fin j.val → WHIRChalOf params) :
    OracleTable params.dMax F :=
  if hlast : j.val = 3 * params.M then
    let fFinal := whirHonestPoly params f₀Poly prev params.M (by omega)
    whirPadTable fun k : Fin (params.dim (Fin.last params.M)) => fFinal.coeff k.val
  else
    let k := j.val / 3
    have hk : k < params.M := by have := j.isLt; simp only [WHIRParams.numRounds] at this; omega
    let i : Fin params.M := ⟨k, hk⟩
    if h0 : j.val % 3 = 0 then
      let w := whirHonestWeight params stmt prev k (Nat.le_of_lt hk) (by omega)
      let fK := whirHonestPoly params f₀Poly prev k (by omega)
      let hPoly := sumcheckRoundPoly (params.vars i.succ)
        (castBoolFun (params.vars_castSucc_eq_succ i) w) (polyComp 2 fK 0) (polyComp 2 fK 1)
      whirPadTable ![hPoly.coeff 0, hPoly.coeff 1, hPoly.coeff 2]
    else if h1 : j.val % 3 = 1 then
      let fK := whirHonestPoly params f₀Poly prev k (by omega)
      let α := (prev ⟨3 * k, by omega⟩).foldScalar
      let fNext := affineFoldPoly fK α
      whirPadTable fun idx : Fin (params.domainSize i.succ) =>
        fNext.eval (params.evalPt i.succ idx)
    else
      let fK := whirHonestPoly params f₀Poly prev k (by omega)
      let α := (prev ⟨3 * k, by omega⟩).foldScalar
      let fNext := affineFoldPoly fK α
      let z := (prev ⟨3 * k + 1, by omega⟩).oodPts
      whirPadTable fun r : Fin params.sOOD => fNext.eval (z r)

/-! #### Computable Verifier Queries & Decision Procedure -/

/-- Oracle queries issued during iteration `i : Fin M`: 3 sumcheck coefficients from round `3 * i`,
`sOOD` OOD answers from round `3 * i + 2`, and (when `0 < i`) `2 * tShift` fiber openings from
round `3 * (i - 1) + 1`. -/
def whirIterQueries (params : WHIRParams F)
    (chals : Fin params.numRounds → WHIRChalOf params) (i : Fin params.M) :
    List (Fin params.numRounds × Fin (2 ^ params.dMax)) :=
  let rSC : Fin params.numRounds := ⟨3 * i.val, by simp only [WHIRParams.numRounds]; omega⟩
  let rOOD : Fin params.numRounds := ⟨3 * i.val + 2, by simp only [WHIRParams.numRounds]; omega⟩
  let scQs := [(rSC, ⟨0, by have := params.h3; omega⟩),
               (rSC, ⟨1, by have := params.h3; omega⟩),
               (rSC, ⟨2, by have := params.h3; omega⟩)]
  let oodQs := List.ofFn fun r : Fin params.sOOD =>
    (rOOD, ⟨r.val, lt_of_lt_of_le r.isLt params.hsOOD⟩)
  let shiftQs :=
    if hi : 0 < i.val then
      let rPrev : Fin params.numRounds :=
        ⟨3 * (i.val - 1) + 1, by simp only [WHIRParams.numRounds]; omega⟩
      (List.ofFn fun t : Fin params.tShift =>
        (rPrev, params.shiftPosTableIdx i (params.shiftIdx i (chals rOOD) t))) ++
      (List.ofFn fun t : Fin params.tShift =>
        (rPrev, params.shiftNegTableIdx i (params.shiftIdx i (chals rOOD) t)))
    else []
  scQs ++ oodQs ++ shiftQs

/-- Exact length of `whirIterQueries` at iteration `i`. -/
theorem length_whirIterQueries (params : WHIRParams F)
    (chals : Fin params.numRounds → WHIRChalOf params) (i : Fin params.M) :
    (whirIterQueries params chals i).length =
      3 + params.sOOD + if 0 < i.val then 2 * params.tShift else 0 := by
  unfold whirIterQueries
  split_ifs <;> simp <;> omega

/-- Final-round oracle queries: `2 ^ mFinal` coefficients of `fFinal` from round `3 * M`, plus
(when `0 < M`) `tFinal` evaluations of `f_M` from round `3 * (M - 1) + 1`. -/
def whirFinalQueries (params : WHIRParams F)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    List (Fin params.numRounds × Fin (2 ^ params.dMax)) :=
  let rFinal := Fin.last (3 * params.M)
  let coeffQs := List.ofFn fun k : Fin (params.dim (Fin.last params.M)) =>
    (rFinal, ⟨k.val, lt_of_lt_of_le k.isLt params.dim_last_le_table⟩)
  let checkQs :=
    if hM : 0 < params.M then
      let rLast : Fin params.numRounds :=
        ⟨3 * (params.M - 1) + 1, by simp only [WHIRParams.numRounds]; omega⟩
      List.ofFn fun t : Fin params.tFinal =>
        let j := params.finalIdx (chals rFinal) t
        (rLast, ⟨j.val, lt_of_lt_of_le j.isLt (params.domainSize_le_table (Fin.last params.M))⟩)
    else []
  coeffQs ++ checkQs

/-- Exact length of `whirFinalQueries`. -/
theorem length_whirFinalQueries (params : WHIRParams F)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    (whirFinalQueries params chals).length =
      2 ^ params.mFinal + if 0 < params.M then params.tFinal else 0 := by
  by_cases hM : 0 < params.M <;>
    simp [whirFinalQueries, hM, WHIRParams.dim, WHIRParams.vars, WHIRParams.mFinal, Fin.val_last]

/-- Concatenated oracle queries from iteration `k` through the final check (`k + rem = M`). -/
def whirQueriesFrom (params : WHIRParams F)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    (rem k : ℕ) → k + rem = params.M → List (Fin params.numRounds × Fin (2 ^ params.dMax))
  | 0, _, _ => whirFinalQueries params chals
  | rem + 1, k, h =>
    whirIterQueries params chals ⟨k, by omega⟩ ++
      whirQueriesFrom params chals rem (k + 1) (by omega)

/-- Exact length of `whirQueriesFrom` for `rem` remaining iterations starting at `k`. -/
theorem length_whirQueriesFrom (params : WHIRParams F)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    ∀ (rem k : ℕ) (h : k + rem = params.M),
      (whirQueriesFrom params chals rem k h).length =
        rem * (3 + params.sOOD) +
          (if k = 0 then (rem - 1) * (2 * params.tShift) else rem * (2 * params.tShift)) +
          2 ^ params.mFinal + (if 0 < params.M then params.tFinal else 0)
  | 0, _, _ => by
    simp only [whirQueriesFrom, length_whirFinalQueries, Nat.zero_mul, Nat.zero_sub, ite_self,
      Nat.zero_add]
  | rem + 1, k, h => by
    simp only [whirQueriesFrom, List.length_append, length_whirIterQueries,
      length_whirQueriesFrom params chals rem (k + 1) (by omega)]
    by_cases hk : k = 0
    · subst hk
      simp only [lt_self_iff_false, ↓reduceIte, Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      ring
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      simp only [hkpos, ↓reduceIte, hk, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      ring

/-- Full committed-proof-oracle query list of `whirIOP`. -/
def whirQueries (params : WHIRParams F) (_stmt : WHIRStmt params)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    List (Fin params.numRounds × Fin (2 ^ params.dMax)) :=
  whirQueriesFrom params chals params.M 0 (Nat.zero_add params.M)

/-- Exact proof-oracle query count of `whirQueries`. -/
theorem length_whirQueries (params : WHIRParams F) (stmt : WHIRStmt params)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    (whirQueries params stmt chals).length = params.proofOracleQueries := by
  rw [whirQueries, length_whirQueriesFrom, WHIRParams.proofOracleQueries]
  by_cases hM : params.M = 0
  · simp [hM, WHIRParams.mFinal]
  · have hpos : 0 < params.M := Nat.pos_of_ne_zero hM
    simp [hM, hpos]

/-- Computable decision procedure from iteration `k` onward (`k + rem = M`) given active constraint
`(w, σ)` and remaining oracle answers `ans`. -/
def whirCheckFrom [DecidableEq F] (params : WHIRParams F) (stmt : WHIRStmt params)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    (rem k : ℕ) → (h : k + rem = params.M) →
      ((Fin (params.vars ⟨k, by omega⟩) → Bool) → F) → F → List F → Bool
  | 0, k, h, w, σ, ans =>
    let K := params.dim (Fin.last params.M)
    let cFinal : Fin K → F := fun idx => ans.getD idx.val 0
    let wLast : (Fin params.mFinal → Bool) → F :=
      castBoolFun (by simp only [WHIRParams.vars, WHIRParams.mFinal]; omega) w
    let rFinal := Fin.last (3 * params.M)
    let rest := ans.drop K
    let fMVals : Fin params.tFinal → F := fun t =>
      if 0 < params.M then
        rest.getD t.val 0
      else
        let j := params.finalIdx (chals rFinal) t
        stmt.f₀ ⟨j.val, lt_of_lt_of_le j.isLt (params.domainSize_le_table (Fin.last params.M))⟩
    decide (hypercubeWeightSumVec params.mFinal wLast cFinal = σ) &&
      (List.finRange params.tFinal).all fun t =>
        decide (fMVals t = evalCoeffVec cFinal
          (params.evalPt (Fin.last params.M) (params.finalIdx (chals rFinal) t)))
  | rem + 1, k, h, w, σ, ans =>
    let i : Fin params.M := ⟨k, by omega⟩
    let h₀ := ans.getD 0 0
    let h₁ := ans.getD 1 0
    let h₂ := ans.getD 2 0
    let ans₁ := ans.drop 3
    let y : Fin params.sOOD → F := fun r => ans₁.getD r.val 0
    let ans₂ := ans₁.drop params.sOOD
    let rSC : Fin params.numRounds := ⟨3 * k, by simp only [WHIRParams.numRounds]; omega⟩
    let rNext : Fin params.numRounds := ⟨3 * k + 1, by simp only [WHIRParams.numRounds]; omega⟩
    let rOOD : Fin params.numRounds := ⟨3 * k + 2, by simp only [WHIRParams.numRounds]; omega⟩
    let α := (chals rSC).foldScalar
    let z := (chals rNext).oodPts
    let shiftIdxs := fun t => params.shiftIdx i (chals rOOD) t
    let yPos : Fin params.tShift → F := fun t =>
      if 0 < k then ans₂.getD t.val 0
      else stmt.f₀ (params.shiftPosTableIdx i (shiftIdxs t))
    let yNeg : Fin params.tShift → F := fun t =>
      if 0 < k then (ans₂.drop params.tShift).getD t.val 0
      else stmt.f₀ (params.shiftNegTableIdx i (shiftIdxs t))
    let rest := if 0 < k then ans₂.drop (2 * params.tShift) else ans₂
    let v : Fin params.tShift → F := fun t =>
      affineFoldFiber (yPos t) (yNeg t)
        (cosetPoint (params.gDom i.castSucc) (params.ωDom i.castSucc) (2 * params.halfDomainSize i)
          ⟨(shiftIdxs t).val, by have := (shiftIdxs t).isLt; omega⟩) α
    let next := whirStepState params i w h₀ h₁ h₂ α z y shiftIdxs v (chals rOOD).combineChal
    decide (evalQuad h₀ h₁ h₂ 0 + evalQuad h₀ h₁ h₂ 1 = σ) &&
      whirCheckFrom params stmt chals rem (k + 1) (by omega) next.1 next.2 rest

/-- Computable verifier decision procedure for `whirIOP`. -/
def whirDecide [DecidableEq F] (params : WHIRParams F) (stmt : WHIRStmt params)
    (chals : Fin params.numRounds → WHIRChalOf params) (ans : List F) : Bool :=
  decide (ans.length = params.proofOracleQueries) &&
    whirCheckFrom params stmt chals params.M 0 (Nat.zero_add params.M) stmt.w₀ stmt.σ₀ ans

/-- **Multi-round WHIR `PublicCoinIOP`**: `(3 * M + 1)`-round public-coin Interactive Oracle Proof
of Proximity for Constrained Reed–Solomon codes ([ArnonChiesaFenziYogev2025]). -/
noncomputable def whirIOP [DecidableEq F] (params : WHIRParams F) :
    PublicCoinIOP params.numRounds params.dMax (WHIRStmt params) F[X] F (WHIRChalOf params) where
  proveRound := whirProveRound params
  queries := whirQueries params
  decide := whirDecide params

/-! ### Section 4: Query Complexity, Verification Characterization, and Completeness -/

/-- Exact query complexity of `whirIOP`. -/
theorem length_whirIOP_queries [DecidableEq F] (params : WHIRParams F) (stmt : WHIRStmt params)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    ((whirIOP params).queries stmt chals).length = params.proofOracleQueries :=
  length_whirQueries params stmt chals

/-- `whirIOP` satisfies `BCS.PublicCoinIOP.HasQueryBound params.proofOracleQueries`. -/
theorem whirIOP_hasQueryBound [DecidableEq F] (params : WHIRParams F) :
    (whirIOP params).HasQueryBound params.proofOracleQueries :=
  fun stmt chals => (length_whirIOP_queries params stmt chals).le

/-- **BCS Merkle verification cost bound for WHIR:** `bcsVerifyROM` makes at most
`params.proofOracleQueries * (params.dMax + 1)` Merkle hash queries (polylogarithmic in domain
size `2 ^ dMax` whenever `M`, `2 ^ mFinal`, `sOOD`, `tShift`, and `tFinal` are logarithmic/small).
-/
theorem isCostBounded_bcsMTCost_whirVerifyROM [DecidableEq F] (params : WHIRParams F)
    (encSym : F → List Bool) (stmt : WHIRStmt params) (prf : BCSProof params.numRounds F) :
    IsCostBounded bcsMTCost (bcsVerifyROM (whirIOP params) encSym stmt prf)
      (params.proofOracleQueries * (params.dMax + 1)) :=
  isCostBounded_bcsMTCost_bcsVerifyROM_of_hasQueryBound (whirIOP_hasQueryBound params) encSym
    stmt prf

/-- Clean mathematical acceptance predicate for `whirIOP`:
1. Every sumcheck round `i : Fin M` satisfies `h_i(0) + h_i(1) = σ_i`.
2. The final polynomial `polyOfCoeffs (whirFinalCoeffsAt ...)` satisfies the final CRS constraint
   `(w_M, σ_M)`.
3. All `tFinal` queried positions on `L_M` match `f_M` against the final polynomial. -/
def whirAccepts (params : WHIRParams F) (stmt : WHIRStmt params)
    (chals : Fin params.numRounds → WHIRChalOf params)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) : Prop :=
  (∀ i : Fin params.M,
    (whirSumcheckPolyAt params oracles i).eval 0 + (whirSumcheckPolyAt params oracles i).eval 1 =
      (whirStateAt params stmt oracles chals i.val (Nat.le_of_lt i.isLt)).2) ∧
  hypercubeWeightSum params.mFinal
      (whirStateAt params stmt oracles chals params.M le_rfl).1
      (polyOfCoeffs (whirFinalCoeffsAt params oracles)) =
    (whirStateAt params stmt oracles chals params.M le_rfl).2 ∧
  ∀ t : Fin params.tFinal,
    let j := params.finalIdx (chals (Fin.last (3 * params.M))) t
    whirWordAt params stmt oracles params.M le_rfl j =
      (polyOfCoeffs (whirFinalCoeffsAt params oracles)).eval
        (params.evalPt (Fin.last params.M) j)

private theorem getD_map_ofFn_append {α β : Type*} {n : ℕ} (f : Fin n → α) (g : α → β)
    (rest : List β) (d : β) (k : Fin n) :
    (((List.ofFn f).map g) ++ rest).getD k.val d = g (f k) := by
  have hk : k.val < ((List.ofFn f).map g).length := by simp
  have hlt : k.val < (((List.ofFn f).map g) ++ rest).length := by
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left hk]
  simp

/-- Specification of the base case (`rem = 0`) of `whirCheckFrom` on the mapped final queries. -/
theorem whirCheckFrom_zero_iff [DecidableEq F] (params : WHIRParams F)
    (stmt : WHIRStmt params) (chals : Fin params.numRounds → WHIRChalOf params)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) :
    whirCheckFrom params stmt chals 0 params.M (Nat.add_zero params.M)
        (whirStateAt params stmt oracles chals params.M le_rfl).1
        (whirStateAt params stmt oracles chals params.M le_rfl).2
        ((whirFinalQueries params chals).map fun p => oracles p.1 p.2) = true ↔
      hypercubeWeightSum params.mFinal
          (whirStateAt params stmt oracles chals params.M le_rfl).1
          (polyOfCoeffs (whirFinalCoeffsAt params oracles)) =
        (whirStateAt params stmt oracles chals params.M le_rfl).2 ∧
      ∀ t : Fin params.tFinal,
        let j := params.finalIdx (chals (Fin.last (3 * params.M))) t
        whirWordAt params stmt oracles params.M le_rfl j =
          (polyOfCoeffs (whirFinalCoeffsAt params oracles)).eval
            (params.evalPt (Fin.last params.M) j) := by
  let coeffList := (List.ofFn fun idx : Fin (params.dim (Fin.last params.M)) =>
      (Fin.last (3 * params.M),
        ⟨idx.val, lt_of_lt_of_le idx.isLt params.dim_last_le_table⟩)).map fun p => oracles p.1 p.2
  have hlen_c : coeffList.length = params.dim (Fin.last params.M) := by simp [coeffList]
  have hc_eq : ∀ rest : List F,
      (fun idx : Fin (params.dim (Fin.last params.M)) => (coeffList ++ rest).getD idx.val 0) =
        whirFinalCoeffsAt params oracles := fun rest => funext fun idx => by
    dsimp only [coeffList]
    exact getD_map_ofFn_append _
      (fun p : Fin params.numRounds × Fin (2 ^ params.dMax) => oracles p.1 p.2) rest 0 idx
  have hword : ∀ t : Fin params.tFinal,
      (if 0 < params.M then
        (((whirFinalQueries params chals).map fun p => oracles p.1 p.2).drop
          (params.dim (Fin.last params.M))).getD t.val 0
      else
        let j := params.finalIdx (chals (Fin.last (3 * params.M))) t
        stmt.f₀ ⟨j.val, lt_of_lt_of_le j.isLt (params.domainSize_le_table (Fin.last params.M))⟩) =
      whirWordAt params stmt oracles params.M le_rfl
        (params.finalIdx (chals (Fin.last (3 * params.M))) t) := fun t => by
    unfold whirFinalQueries
    rw [List.map_append, List.drop_left' hlen_c]
    rcases params with ⟨M, m₀, dMax, domLog, gDom, ωDom, sOOD, tShift, tFinal, hM, hdg, hdl,
      hg, hω, h2, h3, hsOOD⟩
    cases M with
    | zero => simp [whirWordAt, whirRestrictTable]
    | succ M' =>
      let p : WHIRParams F := ⟨M' + 1, m₀, dMax, domLog, gDom, ωDom, sOOD, tShift, tFinal,
        hM, hdg, hdl, hg, hω, h2, h3, hsOOD⟩
      simp only [Nat.zero_lt_succ, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]
      simpa only [List.append_nil, whirWordAt, whirRestrictTable] using
        getD_map_ofFn_append
          (fun t : Fin tFinal =>
            (⟨3 * M' + 1, by simp only [WHIRParams.numRounds]; omega⟩,
              ⟨(p.finalIdx (chals (Fin.last (3 * (M' + 1)))) t).val,
                lt_of_lt_of_le (p.finalIdx (chals (Fin.last (3 * (M' + 1)))) t).isLt
                  (p.domainSize_le_table (Fin.last (M' + 1)))⟩))
          (fun q => oracles q.1 q.2) [] 0 t
  have hq : (whirFinalQueries params chals).map (fun p => oracles p.1 p.2) =
      coeffList ++ (if hM : 0 < params.M then
        (List.ofFn fun t : Fin params.tFinal =>
          let j := params.finalIdx (chals (Fin.last (3 * params.M))) t
          (⟨3 * (params.M - 1) + 1, by simp only [WHIRParams.numRounds]; omega⟩,
            ⟨j.val, lt_of_lt_of_le j.isLt (params.domainSize_le_table (Fin.last params.M))⟩)).map
          fun p => oracles p.1 p.2
      else []) := by
    unfold whirFinalQueries
    rw [List.map_append]
    split_ifs <;> rfl
  simp only [whirCheckFrom, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies]
  simp_rw [hword]
  change (hypercubeWeightSumVec params.mFinal
      (whirStateAt params stmt oracles chals params.M le_rfl).1 _ = _ ∧ _) ↔ _
  rw [hq, hc_eq, ← hypercubeWeightSum_polyOfCoeffs]
  simp_rw [← polyOfCoeffs_eval]

/-- Specification of the shift-query answer slice read during iteration `k < params.M` of
`whirCheckFrom`. -/
theorem whirIterQueries_shift_spec (params : WHIRParams F) (stmt : WHIRStmt params)
    (chals : Fin params.numRounds → WHIRChalOf params)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) (k : ℕ) (hk : k < params.M)
    (tail : List F) :
    let i : Fin params.M := ⟨k, hk⟩
    let rSC : Fin params.numRounds := ⟨3 * k, by simp only [WHIRParams.numRounds]; omega⟩
    let rOOD : Fin params.numRounds := ⟨3 * k + 2, by simp only [WHIRParams.numRounds]; omega⟩
    let shiftIdxs := fun t => params.shiftIdx i (chals rOOD) t
    let shiftAns : List F :=
      if hk0 : 0 < k then
        let rPrev : Fin params.numRounds :=
          ⟨3 * (k - 1) + 1, by simp only [WHIRParams.numRounds]; omega⟩
        ((List.ofFn fun t : Fin params.tShift =>
          (rPrev, params.shiftPosTableIdx i (shiftIdxs t))).map fun p => oracles p.1 p.2) ++
        ((List.ofFn fun t : Fin params.tShift =>
          (rPrev, params.shiftNegTableIdx i (shiftIdxs t))).map fun p => oracles p.1 p.2)
      else []
    let ans₂ := shiftAns ++ tail
    (∀ t : Fin params.tShift,
      affineFoldFiber
        (if 0 < k then ans₂.getD t.val 0
          else stmt.f₀ (params.shiftPosTableIdx i (shiftIdxs t)))
        (if 0 < k then (ans₂.drop params.tShift).getD t.val 0
          else stmt.f₀ (params.shiftNegTableIdx i (shiftIdxs t)))
        (cosetPoint (params.gDom i.castSucc) (params.ωDom i.castSucc)
          (2 * params.halfDomainSize i) ⟨(shiftIdxs t).val, by have := (shiftIdxs t).isLt; omega⟩)
        (chals rSC).foldScalar =
      whirFoldedWordAt params stmt oracles chals i (shiftIdxs t)) ∧
    (if 0 < k then ans₂.drop (2 * params.tShift) else ans₂) = tail := by
  intro i rSC rOOD shiftIdxs shiftAns ans₂
  cases k with
  | zero =>
    refine ⟨fun t => ?_, by simp [ans₂, shiftAns]⟩
    dsimp only [i, rSC, shiftIdxs]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  | succ k' =>
    have hlen_p : ((List.ofFn fun t : Fin params.tShift =>
        (⟨3 * k' + 1, by simp only [WHIRParams.numRounds]; omega⟩,
          params.shiftPosTableIdx i (shiftIdxs t))).map fun p => oracles p.1 p.2).length =
        params.tShift := by simp
    have hlen_pn : (((List.ofFn fun t : Fin params.tShift =>
        (⟨3 * k' + 1, by simp only [WHIRParams.numRounds]; omega⟩,
          params.shiftPosTableIdx i (shiftIdxs t))).map fun p => oracles p.1 p.2) ++
      ((List.ofFn fun t : Fin params.tShift =>
        (⟨3 * k' + 1, by simp only [WHIRParams.numRounds]; omega⟩,
          params.shiftNegTableIdx i (shiftIdxs t))).map fun p => oracles p.1 p.2)).length =
        2 * params.tShift := by
      simp only [List.length_append, List.length_map, List.length_ofFn]
      omega
    refine ⟨fun t => ?_, ?_⟩
    · dsimp only [ans₂, shiftAns]
      simp only [Nat.zero_lt_succ, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, List.append_assoc]
      rw [List.drop_left' hlen_p, getD_map_ofFn_append, getD_map_ofFn_append]
      rfl
    · simp only [ans₂, shiftAns, Nat.zero_lt_succ, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]
      exact List.drop_left' hlen_pn

/-- Exact characterization of `whirCheckFrom` starting from iteration `k` with `rem` remaining
iterations on the mapped query answers `whirQueriesFrom`. -/
theorem whirCheckFrom_iff [DecidableEq F] (params : WHIRParams F)
    (stmt : WHIRStmt params) (chals : Fin params.numRounds → WHIRChalOf params)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) :
    ∀ (rem k : ℕ) (h : k + rem = params.M),
      whirCheckFrom params stmt chals rem k h
          (whirStateAt params stmt oracles chals k (by omega)).1
          (whirStateAt params stmt oracles chals k (by omega)).2
          ((whirQueriesFrom params chals rem k h).map fun p => oracles p.1 p.2) = true ↔
        (∀ i : Fin params.M, k ≤ i.val →
          (whirSumcheckPolyAt params oracles i).eval 0 +
            (whirSumcheckPolyAt params oracles i).eval 1 =
            (whirStateAt params stmt oracles chals i.val (Nat.le_of_lt i.isLt)).2) ∧
        hypercubeWeightSum params.mFinal
            (whirStateAt params stmt oracles chals params.M le_rfl).1
            (polyOfCoeffs (whirFinalCoeffsAt params oracles)) =
          (whirStateAt params stmt oracles chals params.M le_rfl).2 ∧
        ∀ t : Fin params.tFinal,
          let j := params.finalIdx (chals (Fin.last (3 * params.M))) t
          whirWordAt params stmt oracles params.M le_rfl j =
            (polyOfCoeffs (whirFinalCoeffsAt params oracles)).eval
              (params.evalPt (Fin.last params.M) j)
  | 0, k, h => by
    have hkM : k = params.M := by omega
    subst hkM
    rw [whirQueriesFrom, whirCheckFrom_zero_iff]
    exact ⟨fun hres => ⟨fun i hi => absurd i.isLt (not_lt.mpr hi), hres⟩, fun hres => hres.2⟩
  | rem + 1, k, h => by
    have hnum : params.numRounds = 3 * params.M + 1 := rfl
    have h3 : 3 ≤ 2 ^ params.dMax := params.h3
    let i : Fin params.M := ⟨k, by omega⟩
    let r0 : Fin params.numRounds := ⟨3 * k, by omega⟩
    let rOOD : Fin params.numRounds := ⟨3 * k + 2, by omega⟩
    let h₀ := oracles r0 ⟨0, by omega⟩
    let h₁ := oracles r0 ⟨1, by omega⟩
    let h₂ := oracles r0 ⟨2, by omega⟩
    let oodAns := (List.ofFn fun r : Fin params.sOOD =>
      (rOOD, ⟨r.val, lt_of_lt_of_le r.isLt params.hsOOD⟩)).map fun p => oracles p.1 p.2
    let tail := (whirQueriesFrom params chals rem (k + 1) (by omega)).map fun p => oracles p.1 p.2
    obtain ⟨hv, hrest⟩ := whirIterQueries_shift_spec params stmt chals oracles k (by omega) tail
    have hsplit : (whirQueriesFrom params chals (rem + 1) k h).map (fun p => oracles p.1 p.2) =
        h₀ :: h₁ :: h₂ ::
        (oodAns ++ ((if hk0 : 0 < k then
          let rPrev : Fin params.numRounds := ⟨3 * (k - 1) + 1, by omega⟩
          ((List.ofFn fun t : Fin params.tShift =>
            (rPrev, params.shiftPosTableIdx i (params.shiftIdx i (chals rOOD) t))).map
            fun p => oracles p.1 p.2) ++
          ((List.ofFn fun t : Fin params.tShift =>
            (rPrev, params.shiftNegTableIdx i (params.shiftIdx i (chals rOOD) t))).map
            fun p => oracles p.1 p.2)
        else []) ++ tail)) := by
      unfold whirQueriesFrom whirIterQueries
      split_ifs <;> simp [h₀, h₁, h₂, oodAns, tail, List.append_assoc, i, r0, rOOD]
    have hlen_ood : oodAns.length = params.sOOD := by simp [oodAns]
    have hy_eq : ∀ rest : List F, (fun r : Fin params.sOOD => (oodAns ++ rest).getD r.val 0) =
        whirOODAnswersAt params oracles i := fun rest => funext fun r => by
      dsimp only [oodAns]
      exact getD_map_ofFn_append _
        (fun p : Fin params.numRounds × Fin (2 ^ params.dMax) => oracles p.1 p.2) rest 0 r
    dsimp only at hv hrest
    rw [hsplit]
    simp only [whirCheckFrom, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
      List.drop_zero, hy_eq, List.drop_left' hlen_ood, Bool.and_eq_true, decide_eq_true_eq]
    rw [funext hv, hrest]
    change (evalQuad h₀ h₁ h₂ 0 + evalQuad h₀ h₁ h₂ 1 = _ ∧
      whirCheckFrom params stmt chals rem (k + 1) (by omega)
        (whirStateAt params stmt oracles chals (k + 1) (by omega)).1
        (whirStateAt params stmt oracles chals (k + 1) (by omega)).2 tail = true) ↔ _
    rw [whirCheckFrom_iff params stmt chals oracles rem (k + 1) (by omega)]
    have hsc : evalQuad h₀ h₁ h₂ 0 + evalQuad h₀ h₁ h₂ 1 =
        (whirSumcheckPolyAt params oracles i).eval 0 +
          (whirSumcheckPolyAt params oracles i).eval 1 := by
      simp only [whirSumcheckPolyAt, whirSumcheckCoeffsAt, quadPoly_eval, h₀, h₁, h₂, r0, i]
    rw [hsc]
    refine ⟨fun ⟨h0, hr, hf, hc⟩ => ⟨fun j hj => ?_, hf, hc⟩,
      fun ⟨ha, hf, hc⟩ => ⟨ha i le_rfl, fun j hj => ha j (Nat.le_of_lt hj), hf, hc⟩⟩
    rcases Nat.eq_or_lt_of_le hj with hjk | hlt
    · have : j = i := Fin.ext hjk.symm
      subst this
      exact h0
    · exact hr j hlt

/-- **Exact characterization of WHIR IOP verification:** `iopVerify (whirIOP params)` accepts
`oracles` on `(stmt, chals)` if and only if `whirAccepts params stmt chals oracles` holds. -/
theorem iopVerify_whirIOP_eq_true_iff [DecidableEq F] (params : WHIRParams F)
    (stmt : WHIRStmt params) (chals : Fin params.numRounds → WHIRChalOf params)
    (oracles : Fin params.numRounds → OracleTable params.dMax F) :
    iopVerify (whirIOP params) stmt chals oracles = true ↔
      whirAccepts params stmt chals oracles := by
  simp only [iopVerify, iopAnswers, whirIOP, whirDecide, List.length_map, length_whirQueries,
    decide_true, Bool.true_and]
  rw [whirQueries]
  change whirCheckFrom params stmt chals params.M 0 (Nat.zero_add params.M)
    (whirStateAt params stmt oracles chals 0 (Nat.zero_le _)).1
    (whirStateAt params stmt oracles chals 0 (Nat.zero_le _)).2 _ = true ↔ _
  rw [whirCheckFrom_iff]
  simp [whirAccepts]

/-- The honest prover's committed oracle table at iteration `k + 1` evaluates
`whirHonestPolyFull ... (k + 1)` at every point of `L_{k+1}`. -/
theorem whirHonest_word_succ [DecidableEq F] (params : WHIRParams F) (stmt : WHIRStmt params)
    (f₀Poly : F[X]) (chals : Fin params.numRounds → WHIRChalOf params)
    (k : ℕ) (hk : k < params.M) (idx : Fin (params.domainSize ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    whirWordAt params stmt (iopProverOracles (whirIOP params) stmt f₀Poly chals) (k + 1) hk idx =
      (whirHonestPolyFull params f₀Poly chals (k + 1) hk).eval
        (params.evalPt ⟨k + 1, Nat.succ_lt_succ hk⟩ idx) := by
  let j1 : Fin params.numRounds := ⟨3 * k + 1, by simp only [WHIRParams.numRounds]; omega⟩
  have hne : j1.val ≠ 3 * params.M := by simp only [j1]; omega
  have hm0 : j1.val % 3 ≠ 0 := by simp only [j1]; omega
  have hm1 : j1.val % 3 = 1 := by simp only [j1]; omega
  have hd : j1.val / 3 = k := by simp only [j1]; omega
  change whirProveRound params j1 stmt f₀Poly (prefixChallenges chals j1)
    ⟨idx.val, lt_of_lt_of_le idx.isLt (params.domainSize_le_table ⟨k + 1, Nat.succ_lt_succ hk⟩)⟩ = _
  rw [whirProveRound, dite_eq_right hne, dite_eq_right hm0, dite_eq_left hm1]
  rw [whirPadTable_apply_of_lt _ (by simp [hd])]
  simp only [prefixChallenges, whirHonestPolyFull]
  have hgen : ∀ (kv : ℕ) (hkv : kv < params.M) (h3 : 3 * kv ≤ j1.val)
      (hidx : idx.val < params.domainSize (⟨kv, hkv⟩ : Fin params.M).succ), kv = k →
      (affineFoldPoly (whirHonestPoly params f₀Poly (prefixChallenges chals j1) kv h3)
          (chals ⟨3 * kv, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar).eval
        (params.evalPt (⟨kv, hkv⟩ : Fin params.M).succ ⟨idx.val, hidx⟩) =
      (affineFoldPoly (whirHonestPolyFull params f₀Poly chals k (Nat.le_of_lt hk))
          (chals ⟨3 * k, by simp only [WHIRParams.numRounds]; omega⟩).foldScalar).eval
        (params.evalPt ⟨k + 1, Nat.succ_lt_succ hk⟩ idx) := by
    rintro kv hkv h3 hidx rfl
    rw [whirHonestPoly_prefixChallenges params f₀Poly chals j1 kv (Nat.le_of_lt hkv) h3]
    rfl
  exact hgen (j1.val / 3) _ _ _ hd

private theorem honest_ood_eval [DecidableEq F] (params : WHIRParams F) (stmt : WHIRStmt params)
    (f₀Poly : F[X]) (chals : Fin params.numRounds → WHIRChalOf params)
    (i : Fin params.M) (r : Fin params.sOOD) :
    whirOODAnswersAt params (iopProverOracles (whirIOP params) stmt f₀Poly chals) i r =
      (whirHonestPolyFull params f₀Poly chals (i.val + 1) i.isLt).eval
        ((chals ⟨3 * i.val + 1, by simp only [WHIRParams.numRounds]; omega⟩).oodPts r) := by
  let j2 : Fin params.numRounds := ⟨3 * i.val + 2, by simp only [WHIRParams.numRounds]; omega⟩
  have hne : j2.val ≠ 3 * params.M := by simp only [j2]; have := i.isLt; omega
  have hm0 : j2.val % 3 ≠ 0 := by simp only [j2]; omega
  have hm1 : j2.val % 3 ≠ 1 := by simp only [j2]; omega
  have hd : j2.val / 3 = i.val := by simp only [j2]; omega
  change whirProveRound params j2 stmt f₀Poly (prefixChallenges chals j2)
    ⟨r.val, lt_of_lt_of_le r.isLt params.hsOOD⟩ = _
  simp only [whirProveRound, hne, ↓reduceDIte, hm0, hm1]
  rw [whirPadTable_apply_of_lt _ r.isLt]
  simp only [hd, prefixChallenges, whirHonestPolyFull,
    whirHonestPoly_prefixChallenges params f₀Poly chals j2 i.val (Nat.le_of_lt i.isLt)
      (by simp only [j2]; omega)]

private theorem honest_sumcheckPoly [DecidableEq F] (params : WHIRParams F) (stmt : WHIRStmt params)
    (f₀Poly : F[X]) (chals : Fin params.numRounds → WHIRChalOf params) (i : Fin params.M)
    (hw : (whirStateAt params stmt (iopProverOracles (whirIOP params) stmt f₀Poly chals) chals
        i.val (Nat.le_of_lt i.isLt)).1 =
      whirHonestWeight params stmt
        (prefixChallenges chals ⟨3 * i.val, by simp only [WHIRParams.numRounds]; omega⟩)
        i.val (Nat.le_of_lt i.isLt) le_rfl) :
    whirSumcheckPolyAt params (iopProverOracles (whirIOP params) stmt f₀Poly chals) i =
      sumcheckRoundPoly (params.vars i.succ)
        (castBoolFun (params.vars_castSucc_eq_succ i)
          (whirStateAt params stmt (iopProverOracles (whirIOP params) stmt f₀Poly chals) chals
            i.val (Nat.le_of_lt i.isLt)).1)
        (polyComp 2 (whirHonestPolyFull params f₀Poly chals i.val (Nat.le_of_lt i.isLt)) 0)
        (polyComp 2 (whirHonestPolyFull params f₀Poly chals i.val (Nat.le_of_lt i.isLt)) 1) := by
  let j0 : Fin params.numRounds := ⟨3 * i.val, by simp only [WHIRParams.numRounds]; omega⟩
  have hne : j0.val ≠ 3 * params.M := by simp only [j0]; have := i.isLt; omega
  have hm0 : j0.val % 3 = 0 := by simp only [j0]; omega
  set hP := sumcheckRoundPoly (params.vars i.succ)
    (castBoolFun (params.vars_castSucc_eq_succ i)
      (whirStateAt params stmt (iopProverOracles (whirIOP params) stmt f₀Poly chals) chals
        i.val (Nat.le_of_lt i.isLt)).1)
    (polyComp 2 (whirHonestPolyFull params f₀Poly chals i.val (Nat.le_of_lt i.isLt)) 0)
    (polyComp 2 (whirHonestPolyFull params f₀Poly chals i.val (Nat.le_of_lt i.isLt)) 1)
  have hc : whirSumcheckCoeffsAt params (iopProverOracles (whirIOP params) stmt f₀Poly chals) i =
      (hP.coeff 0, hP.coeff 1, hP.coeff 2) := by
    change (whirProveRound params j0 stmt f₀Poly (prefixChallenges chals j0) ⟨0, _⟩,
      whirProveRound params j0 stmt f₀Poly (prefixChallenges chals j0) ⟨1, _⟩,
      whirProveRound params j0 stmt f₀Poly (prefixChallenges chals j0) ⟨2, _⟩) = _
    rw [whirProveRound, dite_eq_right hne, dite_eq_left hm0]
    rw [whirPadTable_apply_of_lt _ (by omega : 0 < 3),
      whirPadTable_apply_of_lt _ (by omega : 1 < 3),
      whirPadTable_apply_of_lt _ (by omega : 2 < 3)]
    have hdiv : j0.val / 3 = i.val := by simp only [j0]; omega
    have hgen : ∀ (kv : ℕ) (hkv : kv < params.M) (h3 : 3 * kv ≤ j0.val), kv = i.val →
        sumcheckRoundPoly (params.vars (⟨kv, hkv⟩ : Fin params.M).succ)
          (castBoolFun (params.vars_castSucc_eq_succ ⟨kv, hkv⟩)
            (whirHonestWeight params stmt (prefixChallenges chals j0) kv (Nat.le_of_lt hkv) h3))
          (polyComp 2 (whirHonestPoly params f₀Poly (prefixChallenges chals j0) kv h3) 0)
          (polyComp 2 (whirHonestPoly params f₀Poly (prefixChallenges chals j0) kv h3) 1) =
        hP := by
      rintro kv hkv h3 rfl
      rw [whirHonestPoly_prefixChallenges params f₀Poly chals j0 i.val (Nat.le_of_lt i.isLt) h3,
        ← hw]
    have hwt := hgen (j0.val / 3) (by have := i.isLt; omega) (by omega) hdiv
    simp only [hwt]
    rfl
  rw [whirSumcheckPolyAt, hc]
  exact quadPoly_coeff_eq (degree_sumcheckRoundPoly_le _ _ _ _)

/-- **Honest multi-round WHIR invariant:** at every iteration `k ≤ M`, the honest prover's
committed oracle table `whirWordAt` evaluates `whirHonestPolyFull` on `L_k`, the running weight
equals `whirHonestWeight`, and `hypercubeWeightSum` matches the running target. -/
theorem whirHonest_invariant [DecidableEq F] (params : WHIRParams F)
    {stmt : WHIRStmt params} {f₀Poly : F[X]} (hrel : params.completenessRel stmt f₀Poly)
    (chals : Fin params.numRounds → WHIRChalOf params) :
    let oracles := iopProverOracles (whirIOP params) stmt f₀Poly chals
    ∀ (k : ℕ) (hk : k ≤ params.M),
      (∀ idx : Fin (params.domainSize ⟨k, Nat.lt_succ_of_le hk⟩),
        whirWordAt params stmt oracles k hk idx =
          (whirHonestPolyFull params f₀Poly chals k hk).eval
            (params.evalPt ⟨k, Nat.lt_succ_of_le hk⟩ idx)) ∧
      (∀ (j : Fin params.numRounds) (hjk : 3 * k ≤ j.val),
        (whirStateAt params stmt oracles chals k hk).1 =
          whirHonestWeight params stmt (prefixChallenges chals j) k hk hjk) ∧
      hypercubeWeightSum (params.vars ⟨k, Nat.lt_succ_of_le hk⟩)
          (whirStateAt params stmt oracles chals k hk).1
          (whirHonestPolyFull params f₀Poly chals k hk) =
        (whirStateAt params stmt oracles chals k hk).2 := by
  intro oracles k hk
  induction k with
  | zero =>
    refine ⟨fun idx => hrel.2.1 idx, fun _ _ => rfl, hrel.2.2⟩
  | succ k ih =>
    obtain ⟨hword, hw_eq, _⟩ := ih (Nat.le_of_lt hk)
    let i : Fin params.M := ⟨k, hk⟩
    have hfNext_deg := degree_whirHonestPolyFull_lt params hrel.1 chals (k + 1) hk
    have hw_next : ∀ (j : Fin params.numRounds) (hjk : 3 * (k + 1) ≤ j.val),
        (whirStateAt params stmt oracles chals (k + 1) hk).1 =
          whirHonestWeight params stmt (prefixChallenges chals j) (k + 1) hk hjk := fun j hjk => by
      simp only [whirStateAt, whirStepState, whirHonestWeight]
      rw [hw_eq j (by omega)]
      rfl
    have hsc := honest_sumcheckPoly params stmt f₀Poly chals i
      (hw_eq ⟨3 * k, by simp only [WHIRParams.numRounds]; omega⟩ le_rfl)
    have hfold_val : ∀ t : Fin params.tShift,
        whirFoldedWordAt params stmt oracles chals i
            (params.shiftIdx i (chals ⟨3 * k + 2, by simp only [WHIRParams.numRounds]; omega⟩) t) =
          (whirHonestPolyFull params f₀Poly chals (k + 1) hk).eval
            (params.sqEvalPt i
              (params.shiftIdx i
                (chals ⟨3 * k + 2, by simp only [WHIRParams.numRounds]; omega⟩) t)) := fun t => by
      have hw_eval : whirWordHalfAt params stmt oracles i = fun idx =>
          (whirHonestPolyFull params f₀Poly chals k (Nat.le_of_lt hk)).eval
            (cosetPoint (params.gDom i.castSucc) (params.ωDom i.castSucc)
              (2 * params.halfDomainSize i) idx) := funext fun idx => by
        dsimp only [i]
        simpa [whirWordHalfAt, WHIRParams.evalPt, cosetPoint] using
          hword ⟨idx.val, (params.domainSize_eq_two_mul_half i).symm ▸ idx.isLt⟩
      rw [whirFoldedWordAt, hw_eval, whirHonestPolyFull]
      exact congrFun (affineFoldWord_eval (params.hg i.castSucc) params.h2
        (params.isPrimitiveRoot_two_mul_half i) _ _) _
    refine ⟨whirHonest_word_succ params stmt f₀Poly chals k hk, hw_next, ?_⟩
    simp only [whirStateAt, whirStepState]
    refine hypercubeWeightSum_combineWeights_eq _ _ _ _ _ hfNext_deg ?_
      (Fin.addCases
        (fun idx => by
          simpa only [Fin.append_left] using (honest_ood_eval params stmt f₀Poly chals i idx).symm)
        (fun idx => by
          simpa only [Fin.append_right] using (hfold_val idx).symm)) _
    rw [← quadPoly_eval]
    change hypercubeWeightSum _ _ _ = (whirSumcheckPolyAt params oracles i).eval _
    rw [hsc, sumcheckRoundPoly_eval]
    rfl

/-- **Perfect completeness of the multi-round WHIR IOP:** for every `(stmt, f₀Poly)` satisfying
`params.completenessRel` and every challenge vector `chals`, `whirIOP` accepts the honest prover's
oracle tables. -/
theorem whirIOP_complete [DecidableEq F] (params : WHIRParams F) :
    IOPCompleteness (whirIOP params) params.completenessRel := by
  intro stmt f₀Poly hrel chals
  rw [iopVerify_whirIOP_eq_true_iff]
  set oracles := iopProverOracles (whirIOP params) stmt f₀Poly chals
  have hinv := whirHonest_invariant params hrel chals
  have hfinal_poly :
      polyOfCoeffs (whirFinalCoeffsAt params oracles) =
        whirHonestPolyFull params f₀Poly chals params.M le_rfl := by
    have hcoeffs : whirFinalCoeffsAt params oracles =
        fun idx : Fin (params.dim (Fin.last params.M)) =>
          (whirHonestPolyFull params f₀Poly chals params.M le_rfl).coeff idx.val := by
      funext idx
      change whirProveRound params (Fin.last (3 * params.M)) stmt f₀Poly
        (prefixChallenges chals (Fin.last (3 * params.M))) ⟨idx.val, _⟩ = _
      simp only [whirProveRound, Fin.val_last, ↓reduceDIte, whirPadTable, idx.isLt,
        whirHonestPoly_prefixChallenges params f₀Poly chals (Fin.last (3 * params.M))
          params.M le_rfl le_rfl]
    rw [hcoeffs]
    exact polyOfCoeffs_coeff_eq (degree_whirHonestPolyFull_lt params hrel.1 chals params.M le_rfl)
  refine ⟨fun i => ?_, ?_, fun t => ?_⟩
  · obtain ⟨_, hw_eq, hsum⟩ := hinv i.val (Nat.le_of_lt i.isLt)
    have hsc := honest_sumcheckPoly params stmt f₀Poly chals i
      (hw_eq ⟨3 * i.val, by simp only [WHIRParams.numRounds]; omega⟩ le_rfl)
    rw [hsc, sumcheckRoundPoly_eval_zero_add_one, hypercubeWeightSum_castBoolFun,
      even_odd_polyComp_eq]
    exact hsum
  · rw [hfinal_poly]
    exact (hinv params.M le_rfl).2.2
  · rw [hfinal_poly]
    exact (hinv params.M le_rfl).1 _

/-- **Perfect deterministic BCS completeness for WHIR:** for any fixed-length hash `H k`,
Fiat–Shamir function `hFS`, and symbol encoding `encSym`, `bcsVerify` accepts `bcsProve` on every
valid `(stmt, f₀Poly)`. -/
theorem whirBCS_verify_prove_eq_true [DecidableEq F] (params : WHIRParams F)
    (H : List Bool → List Bool → List Bool) (k : List Bool) {ℓ : ℕ}
    (hlen : ∀ y, (H k y).length = ℓ) (encSym : F → List Bool)
    (hFS : WHIRStmt params → List (List Bool) → WHIRChalOf params)
    {stmt : WHIRStmt params} {f₀Poly : F[X]} (hrel : params.completenessRel stmt f₀Poly) :
    bcsVerify (whirIOP params) H k encSym hFS stmt
      (bcsProve (whirIOP params) H k encSym hFS stmt f₀Poly) = true :=
  bcsVerify_bcsProve_eq_true (whirIOP_complete params) H k hlen encSym hFS hrel

/-- **Perfect BCS ROM completeness for WHIR:** in the lazy two-channel random-oracle model with any
digest length `σ`, `bcsHonestROMGame` returns `PMF.pure true` for every valid `(stmt, f₀Poly)`. -/
theorem whirBCS_honestROMGame_eq_pure_true [DecidableEq F] [Fintype F] (params : WHIRParams F)
    (encSym : F → List Bool) {stmt : WHIRStmt params} {f₀Poly : F[X]}
    (hrel : params.completenessRel stmt f₀Poly) (σ : ℕ) :
    bcsHonestROMGame (whirIOP params) encSym stmt f₀Poly σ = PMF.pure true :=
  bcsHonestROMGame_eq_pure_true (whirIOP_complete params) encSym hrel σ

end Protocol

/-! ### Concrete Multi-Round Witnesses over `ZMod 17` -/

private example :
    ∃ (_ : Fact (Nat.Prime 17)) (h2 : (2 : ZMod 17) ≠ 0) (hprim : IsPrimitiveRoot (3 : ZMod 17) 16),
      ∀ encSym : ZMod 17 → List Bool,
        let p := WHIRParams.constantDomain (F := ZMod 17) 2 2 4 1 2 2 1 3
          le_rfl (by decide) (by decide) (by decide) one_ne_zero h2 hprim
        let f : (ZMod 17)[X] := C 1 + C 3 * X + C 5 * X ^ 2 + C 2 * X ^ 3
        let stmt : WHIRStmt p :=
          ⟨fun idx => f.eval (p.evalPt 0 idx), powWeight 2 5, f.eval 5⟩
        p.rate 0 = 1 / 4 ∧ p.rate 1 = p.rate 0 / 2 ∧ p.rate 2 = p.rate 0 / 4 ∧
        p.proofOracleQueries = 15 ∧
        (whirIOP p).HasQueryBound 15 ∧
        (∀ prf, IsCostBounded bcsMTCost (bcsVerifyROM (whirIOP p) encSym stmt prf) 75) ∧
        (∀ chals, iopVerify (whirIOP p) stmt chals
          (iopProverOracles (whirIOP p) stmt f chals) = true) := by
  have hprim16 : IsPrimitiveRoot (3 : ZMod 17) 16 :=
    IsPrimitiveRoot.mk_of_lt (3 : ZMod 17) (by decide) (by decide) fun l hl hlt => by
      interval_cases l <;> decide
  have h2_ne : (2 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨this, h2_ne, hprim16, fun encSym => ?_⟩
  let p := WHIRParams.constantDomain (F := ZMod 17) 2 2 4 1 2 2 1 3
    le_rfl (by decide) (by decide) (by decide) one_ne_zero h2_ne hprim16
  let f : (ZMod 17)[X] := C 1 + C 3 * X + C 5 * X ^ 2 + C 2 * X ^ 3
  let stmt : WHIRStmt p := ⟨fun idx => f.eval (p.evalPt 0 idx), powWeight 2 5, f.eval 5⟩
  have hdeg : f.degree < (2 ^ 2 : ℕ) := by
    dsimp only [f]
    compute_degree!
  have hrel : p.completenessRel stmt f :=
    ⟨hdeg, fun _ => rfl, hypercubeWeightSum_powWeight 2 5 hdeg⟩
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, fun chals => whirIOP_complete p stmt f hrel chals⟩
  · change (4 : ℚ) / 16 = 1 / 4
    ring
  · exact WHIRParams.constantDomain_rate_succ 2 2 4 1 2 2 1 3 le_rfl (by decide) (by decide)
      (by decide) one_ne_zero h2_ne hprim16 0
  · have hrate2 := WHIRParams.constantDomain_rate_eq 2 2 4 1 2 2 1 3 le_rfl (by decide)
      (by decide) (by decide) one_ne_zero h2_ne hprim16 2
    refine hrate2.trans ?_
    change p.rate 0 / (2 : ℚ) ^ 2 = p.rate 0 / 4
    ring
  · exact whirIOP_hasQueryBound p
  · intro prf
    exact isCostBounded_bcsMTCost_whirVerifyROM p encSym stmt prf

private example :
    ∃ (_ : Fact (Nat.Prime 17)) (h2 : (2 : ZMod 17) ≠ 0) (hprim : IsPrimitiveRoot (3 : ZMod 17) 16),
      let p := WHIRParams.constantDomain (F := ZMod 17) 2 2 4 1 2 2 1 3
        le_rfl (by decide) (by decide) (by decide) one_ne_zero h2 hprim
      let stmtBad : WHIRStmt p := ⟨fun _ => 0, powWeight 2 5, 1⟩
      ∀ chals, iopVerify (whirIOP p) stmtBad chals (fun _ _ => 0) = false := by
  have hprim16 : IsPrimitiveRoot (3 : ZMod 17) 16 :=
    IsPrimitiveRoot.mk_of_lt (3 : ZMod 17) (by decide) (by decide) fun l hl hlt => by
      interval_cases l <;> decide
  have h2_ne : (2 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨this, h2_ne, hprim16, fun chals => ?_⟩
  rw [Bool.eq_false_iff]
  intro htrue
  have hacc := (iopVerify_whirIOP_eq_true_iff _ _ chals _).mp htrue
  have hsc0 := hacc.1 ⟨0, Nat.zero_lt_two⟩
  simp only [whirSumcheckPolyAt, whirSumcheckCoeffsAt, quadPoly_eval, evalQuad,
    mul_zero, add_zero] at hsc0
  exact zero_ne_one hsc0

end Cslib.Crypto.Protocols.WHIR
