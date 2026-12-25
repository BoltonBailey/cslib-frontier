/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Protocols.ObliviousPolyEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Languages.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Foundations.Data.List.InsertIdx
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Naor–Pinkas Oblivious Polynomial Evaluation (OPE)

This module defines word-level algorithms, uniform strict-PPT / polynomial-time certificates,
algebraic bridges to `Cslib.Crypto.Protocols.ObliviousPolyEval`, and end-to-end completeness for
Naor–Pinkas oblivious polynomial evaluation (STOC 1999; *SIAM Journal on Computing*, 2006) over
`ZMod (F.order d)` for a `PrimeOrderGroupFamily` `F`, parameterized by configurable chaff row
width `t` (`1`-out-of-`t` batch OT), in two complementary layers:

1. **Scalar OT-hybrid Naor–Pinkas OPE (width-`t` chaff rows, 1-out-of-`t` batch OT model):**
   * Polynomial representation `opePolyOfList` and forward left-fold evaluation `opePolyEvalNat`,
     bridging directly to `Shamir.Polynomial.tailPolynomial`, `Shamir.Polynomial.sharingPolynomial`,
     and `Protocols.ObliviousPolyEval.{evalPoint, maskedCurve}`.
   * Receiver query preparation (`opeBuildChaffRows`, `opeReceiverPrepare`):
     hides `α` as the constant term of a degree-`k` curve `S`, samples `t - 1` chaff values and a
     random slot index `cᵢ < t` per row across `m` rows `pts`, and inserts `S(xᵢ)` at slot `cᵢ`.
   * Sender masking and evaluation (`opeSenderEvalRows`, `opeSenderRespond`):
     draws `dR` mask tail coefficients via `F.sampleExp n d` and evaluates `Q(xᵢ, y) = R(xᵢ) + P(y)`
     on all `t` entries of every row.
   * Ideal 1-out-of-`t` batch OT selection (`opeSelectOT`) and receiver Lagrange reconstruction at
     `0` (`opeInterpolateZeroNat`), reusing `PrimeOrderGroupFamily.lagrangeWeightNat`.
   * Keyless strict-PPT OT-hybrid sender-privacy simulator (`opeSimEvalView`).
   * Exact completeness (`ope_complete`, `ope_otHybrid_complete`) recovering `P.eval α`.

2. **Plain-model exponent-domain Naor-Pinkas OPE (`P(α) • g ∈ F.Carrier d` via parallel 1-out-of-`t`
   DDH-OT over a `DecodablePrimeOrderGroupFamily`):**
   * Parallel 1-out-of-`t` ElGamal/DDH-OT over a shared non-identity sender base `u = a • g` using
     additive shifts `pk_{i,0} = rᵢ • g - cᵢ • u` and `pk_{i,j} = pk_{i,0} + j • u`
     (`opeExpReceiverKeys`, `opeExpEncryptBranch`, `opeExpDecryptBranch`,
     `opeExpSenderReply`, `opeExpDecryptSelected`, `opeExpReceiverReconstruct`), validating
     canonical group membership (`F.isElem`), non-identity of `uWord`, and slot bounds
     (`c < ctRow.length`) and returning `Option`, then reconstructing `P(α) • g` via
     `PrimeOrderGroupFamily.lagrangeCombine`.
   * Keyless strict-PPT plain-model sender-privacy simulator (`opeExpSimCiphertexts`), taking only
     the encoded target group element `F.encode d (P(α) • g)`.
   * Exact exponent-domain completeness (`opeExp_complete`).

## Parameter regime and Guruswami–Sudan list-decoding threshold

Completeness requires `dP * k ≤ dR` and `m = pts.length ≥ dR + 1 ≥ dP * k + 1` distinct points
modulo prime `q = F.order d`. With row width `t`, the full chaff table contains `N = t * m` points
in `(ZMod q)^2` of which `m` lie on the degree-`k` curve `S`. Avoiding the Guruswami–Sudan
polynomial-time list-decoding attack (`m > √(k · t · m)`, equivalently `m > t * k`) requires
`m ≤ t * k` (or strictly `m < t * k` when `m = dP * k + 1`, giving `t > dP` for `k ≥ 2` and
`t ≥ dP + 2` for `k = 1`). In particular, fixing `t = 2` makes full-table receiver privacy
unconditionally false in PPT for every nonlinear polynomial `dP ≥ 2` and `k ≥ 1` (`m ≥ 2 * k + 1`).

## Main definitions

* `Cslib.Crypto.ObliviousPolyEval.opePolyOfList`, `Cslib.Crypto.ObliviousPolyEval.opePolyEvalNat`,
  `Cslib.Crypto.ObliviousPolyEval.opeEvalPointNat`,
  `Cslib.Crypto.ObliviousPolyEval.opeInterpolateZeroNat`: polynomial evaluation and Lagrange
  interpolation at `0` modulo `q`.
* `Cslib.Crypto.ObliviousPolyEval.encOPENatRows`, `Cslib.Crypto.ObliviousPolyEval.encOPEChoices`,
  `Cslib.Crypto.ObliviousPolyEval.opeBuildChaffRows`,
  `Cslib.Crypto.ObliviousPolyEval.opeReceiverPrepare`,
  `Cslib.Crypto.ObliviousPolyEval.opeSenderEvalRows`,
  `Cslib.Crypto.ObliviousPolyEval.opeSenderRespond`,
  `Cslib.Crypto.ObliviousPolyEval.opeSelectOT`,
  `Cslib.Crypto.ObliviousPolyEval.opeSimEvalView`: scalar OT-hybrid OPE party algorithms and
  keyless PPT simulator.
* `Cslib.Crypto.ObliviousPolyEval.OPEExpOTCiphertext`,
  `Cslib.Crypto.ObliviousPolyEval.encOPEExpOTRows`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverKeys`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpEncryptBranch`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpDecryptBranch`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSenderReply`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpDecryptSelected`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverReconstruct`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSimCiphertexts`: plain-model exponent-domain 1-out-of-`t`
  OPE algorithms and keyless PPT simulator.

## Main results

* `Cslib.Crypto.ObliviousPolyEval.opePolyEvalNat_cast_eq`,
  `Cslib.Crypto.ObliviousPolyEval.opePolyOfList_cons_eq_sharingPolynomial`,
  `Cslib.Crypto.ObliviousPolyEval.opeEvalPointNat_cast_eq`,
  `Cslib.Crypto.ObliviousPolyEval.opeInterpolateZeroNat_cast_eq_eval_zero`: algebraic bridges to
  `Shamir.Polynomial` and `Protocols.ObliviousPolyEval`.
* `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opePolyEvalNat`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeEvalPointNat`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeInterpolateZeroNat`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeBuildChaffRows`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeReceiverPrepare`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeSenderEvalRows`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeSenderRespond`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeSelectOT`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeSimEvalView`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeExpReceiverKeys`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeExpSenderReply`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeExpDecryptSelected`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeExpSimCiphertexts`: uniform polynomial-time and
  strict-PPT witnesses.
* `Cslib.Crypto.ObliviousPolyEval.opeExpSenderReplyWithCoins_eq_ite`,
  `Cslib.Crypto.ObliviousPolyEval.ope_complete`,
  `Cslib.Crypto.ObliviousPolyEval.ope_otHybrid_complete`,
  `Cslib.Crypto.ObliviousPolyEval.opeExp_complete`: sender-reply characterization and scalar and
  exponent-domain OPE completeness.
-/

public section

namespace Cslib.Crypto.ObliviousPolyEval

open Cslib.Probability Cslib.Crypto.Protocols.SecretSharing
  Cslib.Crypto.Protocols.ObliviousPolyEval Turing.MultiTapeTM Polynomial

/-! ### Polynomial representation, evaluation, and Lagrange interpolation modulo `q` -/

/-- Interpret a coefficient list `[c₀, c₁, …, c_d]` as the polynomial
`∑ i, c_i * X^i` over `ZMod q`. -/
@[expose] noncomputable def opePolyOfList (q : ℕ) : List ℕ → (ZMod q)[X]
  | [] => 0
  | c :: cs => Polynomial.C (c : ZMod q) + Polynomial.X * opePolyOfList q cs

/-- Coefficient formula for `opePolyOfList`. -/
theorem opePolyOfList_coeff (q : ℕ) (coeffs : List ℕ) (i : ℕ) :
    (opePolyOfList q coeffs).coeff i =
      if h : i < coeffs.length then (coeffs[i] : ZMod q) else 0 := by
  induction coeffs generalizing i with
  | nil => simp [opePolyOfList]
  | cons _ _ ih => cases i <;> simp [opePolyOfList, ih]

/-- Degree bound for `opePolyOfList`: `natDegree ≤ coeffs.length - 1`. -/
theorem natDegree_opePolyOfList_le (q : ℕ) (coeffs : List ℕ) :
    (opePolyOfList q coeffs).natDegree ≤ coeffs.length - 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [opePolyOfList_coeff, dite_eq_right_iff.mpr fun _ => by omega]

/-- Bridge from `opePolyOfList q (a :: v)` to `Shamir.Polynomial.sharingPolynomial` and
`Shamir.Polynomial.tailPolynomial`. -/
theorem opePolyOfList_cons_eq_sharingPolynomial (q : ℕ) [Fact q.Prime] (a : ℕ) (v : List ℕ) :
    opePolyOfList q (a :: v) =
      Shamir.Polynomial.sharingPolynomial (a : ZMod q)
        (Shamir.Polynomial.tailPolynomial v.length fun i => (v[i] : ZMod q)) := by
  refine congrArg (C (a : ZMod q) + X * ·) ?_
  ext k
  by_cases hk : k < v.length
  · simpa [opePolyOfList_coeff, hk] using
      (Shamir.Polynomial.tailPolynomial_coeff v.length (fun i => (v[i] : ZMod q)) ⟨k, hk⟩).symm
  · simpa [opePolyOfList_coeff, hk] using (Polynomial.coeff_eq_zero_of_degree_lt <|
      (Shamir.Polynomial.tailPolynomial_degree_lt (F := ZMod q) v.length _).trans_le
        (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk))).symm

/-- Zero-constant-term specialization: `opePolyOfList q (0 :: r)` equals
`X * tailPolynomial r.length (fun i => r[i])`. -/
theorem opePolyOfList_zero_cons_eq (q : ℕ) [Fact q.Prime] (r : List ℕ) :
    opePolyOfList q (0 :: r) =
      Polynomial.X * Shamir.Polynomial.tailPolynomial r.length fun i => (r[i] : ZMod q) := by
  simp [opePolyOfList_cons_eq_sharingPolynomial, Shamir.Polynomial.sharingPolynomial]

/-- Evaluate a coefficient list `[c₀, c₁, …, c_d]` at `x` modulo `q` via a single forward left
fold maintaining `(acc, x^i mod q)`. -/
@[expose] def opePolyEvalNat (q : ℕ) (coeffs : List ℕ) (x : ℕ) : ℕ :=
  (coeffs.foldl (fun st c => ((st.1 + c * st.2) % q, (st.2 * x) % q)) (0, 1 % q)).1

private theorem opePolyEvalStep_foldl_cast (q : ℕ) (coeffs : List ℕ) (x acc pow : ℕ) :
    (((coeffs.foldl (fun st c => ((st.1 + c * st.2) % q, (st.2 * x) % q)) (acc, pow)).1 : ℕ) :
      ZMod q) =
      (acc : ZMod q) + (pow : ZMod q) * (opePolyOfList q coeffs).eval (x : ZMod q) := by
  induction coeffs generalizing acc pow with
  | nil => simp [opePolyOfList]
  | cons c cs ih => simp [ih, opePolyOfList, ZMod.natCast_mod]; ring

/-- Modulo `q`, `opePolyEvalNat q coeffs x` equals `(opePolyOfList q coeffs).eval (x : ZMod q)`. -/
theorem opePolyEvalNat_cast_eq (q : ℕ) (coeffs : List ℕ) (x : ℕ) :
    ((opePolyEvalNat q coeffs x : ℕ) : ZMod q) = (opePolyOfList q coeffs).eval (x : ZMod q) := by
  simpa [opePolyEvalNat, ZMod.natCast_mod] using opePolyEvalStep_foldl_cast q coeffs x 0 (1 % q)

/-- When `0 < q`, `opePolyEvalNat q coeffs x < q`. -/
theorem opePolyEvalNat_lt {q : ℕ} (hq : 0 < q) (coeffs : List ℕ) (x : ℕ) :
    opePolyEvalNat q coeffs x < q := by
  suffices ∀ acc pow, acc < q →
      (coeffs.foldl (fun st c => ((st.1 + c * st.2) % q, (st.2 * x) % q)) (acc, pow)).1 < q from
    this 0 (1 % q) hq
  induction coeffs with
  | nil => exact fun _ _ h => h
  | cons _ _ ih => exact fun _ _ _ => ih _ _ (Nat.mod_lt _ hq)

/-- `opePolyEvalNat` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opePolyEvalNat {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {coeffs : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcoeffs : ComputableInPolyTime coeffs enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => opePolyEvalNat (F.order (d a)) (coeffs a) (x a)) enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  refine (ComputableInPolyTime.fst encNat encNat).comp <| ComputableInPolyTime.foldlWith_inv
    (encP := encProd encNat encNat)
    (par := fun a => (F.order (d a), x a)) (init := fun a => (0, 1 % F.order (d a)))
    (step := fun (par st : ℕ × ℕ) c => ((st.1 + c * st.2) % par.1, (st.2 * par.2) % par.1))
    (inv := fun a st => st.1 ≤ F.order (d a) ∧ st.2 ≤ F.order (d a))
    (by realize_ppt) hcoeffs (by realize_ppt) (by realize_ppt)
    (fun a => ⟨Nat.zero_le _, (Nat.mod_lt _ (F.prime_order (d a)).pos).le⟩)
    (fun a _ _ _ _ => by constructor <;> exact (Nat.mod_lt _ (F.prime_order (d a)).pos).le)
    (((PolyBounded.const 3).mul hq.polyBounded_length).add (.const 1)) fun _ _ h => by
      simp only [length_encProd]; linarith [length_encNat_mono h.1, length_encNat_mono h.2]

/-- Word-level bivariate evaluation `Q(x, y) = R(x) + P(y) mod q` with `R(X) = X * tail(rTail)`. -/
@[expose] def opeEvalPointNat (q : ℕ) (pCoeffs rTail : List ℕ) (x y : ℕ) : ℕ :=
  (opePolyEvalNat q (0 :: rTail) x + opePolyEvalNat q pCoeffs y) % q

/-- Modulo `q`, `opeEvalPointNat` matches `Protocols.ObliviousPolyEval.evalPoint`. -/
theorem opeEvalPointNat_cast_eq (q : ℕ) (pCoeffs rTail : List ℕ) (x y : ℕ) :
    ((opeEvalPointNat q pCoeffs rTail x y : ℕ) : ZMod q) =
      evalPoint (opePolyOfList q pCoeffs) (opePolyOfList q (0 :: rTail)) (x : ZMod q)
        (y : ZMod q) := by
  simp only [opeEvalPointNat, evalPoint, ZMod.natCast_mod, Nat.cast_add, opePolyEvalNat_cast_eq]

/-- `opeEvalPointNat` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeEvalPointNat {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pCoeffs rTail : α → List ℕ} {x y : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hP : ComputableInPolyTime pCoeffs enc (encList encNat))
    (hR : ComputableInPolyTime rTail enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime
      (fun a => opeEvalPointNat (F.order (d a)) (pCoeffs a) (rTail a) (x a) (y a)) enc encNat := by
  realize_ppt [opeEvalPointNat]

/-- Word-level Lagrange interpolation at `0` modulo `q`, reusing
`PrimeOrderGroupFamily.lagrangeWeightNat`. -/
@[expose] def opeInterpolateZeroNat (q : ℕ) (pts vals : List ℕ) : ℕ :=
  (pts.zip vals).foldl
    (fun acc p => (acc + PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 * p.2) % q) 0

/-- Modulo `q`, folding `opeInterpolateZeroNat` from accumulator `acc` adds the `ZMod q`-weighted
sum over `pairs`. -/
theorem foldl_opeInterpolate_cast (q : ℕ) (pts : List ℕ)
    (pairs : List (ℕ × ℕ)) (acc : ℕ) :
    (((pairs.foldl
        (fun acc p => (acc + PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 * p.2) % q)
        acc : ℕ) : ZMod q)) =
      (acc : ZMod q) + (pairs.map fun p =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 : ZMod q) * (p.2 : ZMod q)).sum := by
  induction pairs generalizing acc with
  | nil => simp
  | cons p ps ih => simp [ih, ZMod.natCast_mod]; ring

/-- Modulo a prime `q`, `opeInterpolateZeroNat q pts vals` recovers `f.eval 0` whenever `pts` has
distinct residues modulo `q`, `f.degree < pts.length`, and `vals` matches `f.eval` on `pts`. -/
theorem opeInterpolateZeroNat_cast_eq_eval_zero {q : ℕ} [Fact q.Prime] {pts vals : List ℕ}
    (hpts : (pts.map (Nat.cast : ℕ → ZMod q)).Nodup) (hlen : pts.length ≤ vals.length)
    {f : (ZMod q)[X]} (hf : f.degree < pts.length)
    (hvals : ∀ (i : ℕ) (hi : i < pts.length),
      (vals[i]'(by omega) : ZMod q) = f.eval (pts[i] : ZMod q)) :
    ((opeInterpolateZeroNat q pts vals : ℕ) : ZMod q) = f.eval 0 := by
  rw [opeInterpolateZeroNat, foldl_opeInterpolate_cast, Nat.cast_zero, zero_add,
    ← Nat.cast_zero (R := ZMod q),
    PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval hpts hf 0]
  refine congrArg List.sum <| List.ext_getElem (by simp; omega) fun i _ hi => ?_
  simp only [List.getElem_map, List.getElem_zip, hvals i (by simpa using hi)]

/-- When `0 < q`, `opeInterpolateZeroNat q pts vals < q`. -/
theorem opeInterpolateZeroNat_lt {q : ℕ} (hq : 0 < q) (pts vals : List ℕ) :
    opeInterpolateZeroNat q pts vals < q := by
  suffices ∀ (pairs : List (ℕ × ℕ)) acc, acc < q →
      pairs.foldl (fun acc p =>
        (acc + PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 * p.2) % q) acc < q from
    this (pts.zip vals) 0 hq
  intro pairs
  induction pairs with
  | nil => exact fun _ h => h
  | cons _ _ ih => exact fun _ _ => ih _ (Nat.mod_lt _ hq)

/-- `opeInterpolateZeroNat` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeInterpolateZeroNat {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pts vals : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hvals : ComputableInPolyTime vals enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => opeInterpolateZeroNat (F.order (d a)) (pts a) (vals a)) enc encNat := by
  exact ComputableInPolyTime.foldlWith_nat_le
    (step := fun (par : F.Desc × List ℕ) acc (p : ℕ × ℕ) =>
      (acc + PrimeOrderGroupFamily.lagrangeWeightNat (F.order par.1) par.2 p.1 0 * p.2) %
        F.order par.1)
    (hd.prod hpts) (by realize_ppt) (.const 0) (by realize_ppt) (by realize_ppt)
    (fun _ => Nat.zero_le _) fun a _ _ _ _ => (Nat.mod_lt _ (F.prime_order (d a)).pos).le

/-! ### Scalar OT-hybrid Naor–Pinkas OPE algorithms and PPT certificates -/

/-- Canonical encoding for a list of natural-number rows (chaff or evaluation rows, binary
entries). -/
abbrev encOPENatRows : List (List ℕ) ↪ List Bool := encList (encList encNat)

/-- Canonical encoding for receiver 1-out-of-`t` OT choice indices (unary entries). -/
abbrev encOPEChoices : List ℕ ↪ List Bool := encList encUnary

/-- Build the receiver's `m` chaff rows of width `t`: row `i` reduces the `t - 1` chaff values in
`chaffRows[i]` modulo `q` and inserts `S(xᵢ)` at slot `choices[i]`
(`ysChaff.take idx ++ yReal :: ysChaff.drop idx`). -/
@[expose] def opeBuildChaffRows (q : ℕ) (α : ℕ) (sTail pts : List ℕ)
    (chaffRows : List (List ℕ)) (choices : List ℕ) : List (List ℕ) :=
  (pts.zip (chaffRows.zip choices)).map fun (x, cs, idx) =>
    let yReal := opePolyEvalNat q (α :: sTail) x
    let ysChaff := cs.map (· % q)
    ysChaff.take idx ++ yReal :: ysChaff.drop idx

/-- `opeBuildChaffRows` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeBuildChaffRows {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {sec : α → ℕ}
    {sTail pts : α → List ℕ} {chaffRows : α → List (List ℕ)} {choices : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsec : ComputableInPolyTime sec enc encNat)
    (hsTail : ComputableInPolyTime sTail enc (encList encNat))
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hchaff : ComputableInPolyTime chaffRows enc encOPENatRows)
    (hchoices : ComputableInPolyTime choices enc encOPEChoices) :
    ComputableInPolyTime
      (fun a => opeBuildChaffRows (F.order (d a)) (sec a) (sTail a) (pts a) (chaffRows a)
        (choices a))
      enc encOPENatRows := by
  realize_ppt [opeBuildChaffRows]

/-- Input record for `opeReceiverPrepare`. -/
structure OPEReceiverPrepIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description supplying prime modulus `q = F.order desc`. -/
  desc : F.Desc
  /-- Chaff row width `t` for 1-out-of-`t` OT (encoded in unary). -/
  rowWidth : ℕ
  /-- Degree `k` of the receiver's hiding curve `S` (encoded in unary). -/
  curveDeg : ℕ
  /-- Secret evaluation point `α`. -/
  secret : ℕ
  /-- Public evaluation x-coordinates `[x₀, …, x_{m-1}]`. -/
  pts : List ℕ

/-- Canonical encoding for `OPEReceiverPrepIn`. -/
enc_structure encOPEReceiverPrepIn (F : PrimeOrderGroupFamily) : OPEReceiverPrepIn F where
  secParam : encUnary,
  desc : F.encDesc,
  rowWidth : encUnary,
  curveDeg : encUnary,
  secret : encNat,
  pts : (encList encNat)

/-- Receiver query preparation for 1-out-of-`t` OT: sample hiding curve tail `sTail`, `t - 1`
chaff values per row in `chaffRows`, and slot indices `choices` via `sampleModIndex (n + t) t`,
returning `(choices, chaffTable)`. -/
@[expose] noncomputable def opeReceiverPrepare (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (t k α : ℕ) (pts : List ℕ) : ProbComp (List ℕ × List (List ℕ)) := do
  let sTail ← OracleComp.replicate k (F.sampleExp n d)
  let chaffRows ← OracleComp.replicate pts.length
    (OracleComp.replicate (t - 1) (F.sampleExp n d))
  let choices ← OracleComp.replicate pts.length (ProbComp.sampleModIndex (n + t) t)
  return (choices, opeBuildChaffRows (F.order d) α sTail pts chaffRows choices)

/-- `opeReceiverPrepare` is uniform strict PPT on `encOPEReceiverPrepIn`. -/
@[program_certificate]
theorem isPPTOn_opeReceiverPrepare (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPEReceiverPrepIn F) (encProd encOPEChoices encOPENatRows)
      (fun x => opeReceiverPrepare F x.secParam x.desc x.rowWidth x.curveDeg x.secret x.pts) := by
  have hrow : IsPPTOn (encOPEReceiverPrepIn F) (encList encNat)
      (fun x => OracleComp.replicate (x.rowWidth - 1) (F.sampleExp x.secParam x.desc)) := by
    realize_ppt
  have hchaff : IsPPTOn (encOPEReceiverPrepIn F) encOPENatRows
      (fun x => OracleComp.replicate x.pts.length
        (OracleComp.replicate (x.rowWidth - 1) (F.sampleExp x.secParam x.desc))) :=
    hrow.replicate (by realize_ppt)
  have hchoice : IsPPTOn (encOPEReceiverPrepIn F) encUnary
      (fun x => ProbComp.sampleModIndex (x.secParam + x.rowWidth) x.rowWidth) :=
    isPPTOn_sampleModIndex (by realize_ppt) (by realize_ppt)
  have hchoices : IsPPTOn (encOPEReceiverPrepIn F) encOPEChoices
      (fun x => OracleComp.replicate x.pts.length
        (ProbComp.sampleModIndex (x.secParam + x.rowWidth) x.rowWidth)) :=
    hchoice.replicate (by realize_ppt)
  realize_ppt [opeReceiverPrepare]

/-- Evaluate `Q(xᵢ, y_{i,j})` across all slots of every row in `rows`. -/
@[expose] def opeSenderEvalRows (q : ℕ) (pCoeffs rTail pts : List ℕ)
    (rows : List (List ℕ)) : List (List ℕ) :=
  (pts.zip rows).map fun (x, row) =>
    row.map fun y => opeEvalPointNat q pCoeffs rTail x y

/-- `opeSenderEvalRows` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeSenderEvalRows {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pCoeffs rTail pts : α → List ℕ}
    {rows : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hP : ComputableInPolyTime pCoeffs enc (encList encNat))
    (hR : ComputableInPolyTime rTail enc (encList encNat))
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hrows : ComputableInPolyTime rows enc encOPENatRows) :
    ComputableInPolyTime
      (fun a => opeSenderEvalRows (F.order (d a)) (pCoeffs a) (rTail a) (pts a) (rows a))
      enc encOPENatRows := by
  realize_ppt [opeSenderEvalRows]

/-- Input record for `opeSenderRespond`. -/
structure OPESenderRespIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description supplying prime modulus `q = F.order desc`. -/
  desc : F.Desc
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Sender's polynomial coefficients `[p₀, …, p_{dP}]`. -/
  pCoeffs : List ℕ
  /-- Public evaluation x-coordinates. -/
  pts : List ℕ
  /-- Receiver's chaff rows `y_{i,0}, …, y_{i,t-1}`. -/
  rows : List (List ℕ)

/-- Canonical encoding for `OPESenderRespIn`. -/
enc_structure encOPESenderRespIn (F : PrimeOrderGroupFamily) : OPESenderRespIn F where
  secParam : encUnary,
  desc : F.encDesc,
  maskDeg : encUnary,
  pCoeffs : (encList encNat),
  pts : (encList encNat),
  rows : encOPENatRows

/-- Sender evaluation response: draw `rTail ← OracleComp.replicate dR (F.sampleExp n d)` and
evaluate `Q` on every entry of every chaff row. -/
@[expose] noncomputable def opeSenderRespond (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) (pCoeffs pts : List ℕ) (rows : List (List ℕ)) : ProbComp (List (List ℕ)) := do
  let rTail ← OracleComp.replicate dR (F.sampleExp n d)
  return opeSenderEvalRows (F.order d) pCoeffs rTail pts rows

/-- `opeSenderRespond` is uniform strict PPT on `encOPESenderRespIn`. -/
@[program_certificate]
theorem isPPTOn_opeSenderRespond (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPESenderRespIn F) encOPENatRows
      (fun x => opeSenderRespond F x.secParam x.desc x.maskDeg x.pCoeffs x.pts x.rows) := by
  realize_ppt [opeSenderRespond]

/-- Ideal 1-out-of-`t` batch OT selection: given choice indices `choices` and sender evaluation
rows `evalRows`, select `row.getD idx 0` from each row. -/
@[expose] def opeSelectOT (choices : List ℕ) (evalRows : List (List ℕ)) : List ℕ :=
  (choices.zip evalRows).map fun (idx, row) => row.getD idx 0

/-- `opeSelectOT` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeSelectOT {α : Type} {enc : α ↪ List Bool}
    {choices : α → List ℕ} {evalRows : α → List (List ℕ)}
    (hchoices : ComputableInPolyTime choices enc encOPEChoices)
    (hrows : ComputableInPolyTime evalRows enc encOPENatRows) :
    ComputableInPolyTime (fun a => opeSelectOT (choices a) (evalRows a)) enc (encList encNat) := by
  realize_ppt [opeSelectOT]

/-- Input record for the keyless OT-hybrid sender-privacy simulator `opeSimEvalView`. -/
structure OPESimViewIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description supplying prime modulus `q = F.order desc`. -/
  desc : F.Desc
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Public evaluation x-coordinates. -/
  pts : List ℕ
  /-- Ideal functionality output `y = P(α) mod q`. -/
  evalVal : ℕ

/-- Canonical encoding for `OPESimViewIn`. -/
enc_structure encOPESimViewIn (F : PrimeOrderGroupFamily) : OPESimViewIn F where
  secParam : encUnary,
  desc : F.encDesc,
  maskDeg : encUnary,
  pts : (encList encNat),
  evalVal : encNat

/-- Keyless strict-PPT simulator for the OT-hybrid receiver evaluation view: samples `dR` random
tail coefficients via `F.sampleExp n d` and evaluates `y + X * tail(uTail)` on `pts`. -/
@[expose] noncomputable def opeSimEvalView (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) (pts : List ℕ) (y : ℕ) : ProbComp (List ℕ) := do
  let uTail ← OracleComp.replicate dR (F.sampleExp n d)
  return pts.map fun x => opePolyEvalNat (F.order d) (y :: uTail) x

/-- `opeSimEvalView` is uniform strict PPT on `encOPESimViewIn`. -/
@[program_certificate]
theorem isPPTOn_opeSimEvalView (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPESimViewIn F) (encList encNat)
      (fun x => opeSimEvalView F x.secParam x.desc x.maskDeg x.pts x.evalVal) := by
  realize_ppt [opeSimEvalView]

/-! ### Algebraic correspondence and completeness of scalar OT-hybrid OPE -/

/-- Selecting the receiver's chosen slot from `opeSenderEvalRows` on `opeBuildChaffRows` cancels
the chaff and slot indices identically, yielding pointwise `opeEvalPointNat` along `S(xᵢ)`. -/
theorem opeSelectOT_senderEvalRows_chaffRows (q α : ℕ) (pCoeffs rTail sTail pts : List ℕ)
    (chaffRows : List (List ℕ)) (choices : List ℕ) (hchaff : pts.length ≤ chaffRows.length)
    (hchoices : pts.length ≤ choices.length)
    (hchoice_le : ∀ (i : ℕ) (hi : i < pts.length),
      choices[i]'(by omega) ≤ (chaffRows[i]'(by omega)).length) :
    opeSelectOT choices
      (opeSenderEvalRows q pCoeffs rTail pts (opeBuildChaffRows q α sTail pts chaffRows choices)) =
      pts.map fun x => opeEvalPointNat q pCoeffs rTail x (opePolyEvalNat q (α :: sTail) x) := by
  unfold opeSelectOT opeSenderEvalRows opeBuildChaffRows
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
  have hi : i < pts.length := by simpa using hi₂
  have hci : choices[i]'(by omega) ≤ ((chaffRows[i]'(by omega)).map (· % q)).length := by
    simpa using hchoice_le i hi
  simp only [List.getElem_map, List.getElem_zip]
  rw [← List.insertIdx_eq_take_append_cons_drop _ hci, List.map_insertIdx,
    List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by
      rw [List.length_insertIdx_of_le_length (by simpa using hci)]
      simpa using Nat.lt_succ_of_le (hchoice_le i hi)),
    Option.getD_some, List.getElem_insertIdx_self]

private theorem maskedCurve_opePolyOfList_spec {q dP k dR α : ℕ}
    {pCoeffs rTail sTail pts : List ℕ} (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k)
    (hR : rTail.length ≤ dR) (hdeg : dP * k ≤ dR) (hcard : dR + 1 ≤ pts.length) :
    let M := maskedCurve (opePolyOfList q pCoeffs) (opePolyOfList q (0 :: rTail))
      (opePolyOfList q (α :: sTail))
    M.degree < pts.length ∧ M.eval 0 = (opePolyOfList q pCoeffs).eval (α : ZMod q) ∧
      ∀ x, (opeEvalPointNat q pCoeffs rTail x (opePolyEvalNat q (α :: sTail) x) : ZMod q) =
        M.eval (x : ZMod q) :=
  ⟨(degree_maskedCurve_lt_succ ((natDegree_opePolyOfList_le q pCoeffs).trans (by omega))
      ((natDegree_opePolyOfList_le q (α :: sTail)).trans (by simp; omega))
      ((natDegree_opePolyOfList_le q (0 :: rTail)).trans (by simp; omega)) hdeg).trans_le
      (WithBot.coe_le_coe.mpr hcard),
    by simp [evalPoint, opePolyOfList],
    fun _ => by simp [opeEvalPointNat_cast_eq, opePolyEvalNat_cast_eq]⟩

/-- **Deterministic completeness of word-level scalar OPE:** whenever `pCoeffs.length ≤ dP + 1`,
`sTail.length ≤ k`, `rTail.length ≤ dR`, `dP * k ≤ dR`, `pts` has distinct residues modulo prime
`q` with `dR + 1 ≤ pts.length`, and `chaffRows`/`choices` have length at least `pts.length` with
each slot index `choices[i] ≤ chaffRows[i].length`, receiver reconstruction recovers
`(opePolyOfList q pCoeffs).eval (α : ZMod q)` modulo `q` (and equals `opePolyEvalNat q pCoeffs α`
as a natural number). -/
theorem ope_complete {q : ℕ} [Fact q.Prime] {dP k dR α : ℕ}
    {pCoeffs rTail sTail pts : List ℕ} {chaffRows : List (List ℕ)} {choices : List ℕ}
    (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k) (hR : rTail.length ≤ dR)
    (hdeg : dP * k ≤ dR) (hpts : (pts.map (Nat.cast : ℕ → ZMod q)).Nodup)
    (hcard : dR + 1 ≤ pts.length) (hchaff : pts.length ≤ chaffRows.length)
    (hchoices : pts.length ≤ choices.length)
    (hchoice_le : ∀ (i : ℕ) (hi : i < pts.length),
      choices[i]'(by omega) ≤ (chaffRows[i]'(by omega)).length) :
    opeInterpolateZeroNat q pts
      (opeSelectOT choices
        (opeSenderEvalRows q pCoeffs rTail pts
          (opeBuildChaffRows q α sTail pts chaffRows choices))) =
      opePolyEvalNat q pCoeffs α := by
  obtain ⟨hMlt, hM0, hMeval⟩ := maskedCurve_opePolyOfList_spec (q := q) hP hS hR hdeg hcard
  rw [opeSelectOT_senderEvalRows_chaffRows q α pCoeffs rTail sTail pts chaffRows choices hchaff
      hchoices hchoice_le,
    ← Nat.mod_eq_of_lt (opeInterpolateZeroNat_lt (Fact.out : q.Prime).pos _ _),
    ← Nat.mod_eq_of_lt (opePolyEvalNat_lt (Fact.out : q.Prime).pos _ _),
    ← ZMod.natCast_eq_natCast_iff', opePolyEvalNat_cast_eq, ← hM0]
  exact opeInterpolateZeroNat_cast_eq_eval_zero hpts (by simp) hMlt fun i _ => by simp [hMeval]

/-- **Probabilistic OT-hybrid completeness:** for any positive row width `0 < t`, every output in
the support of honest `opeReceiverPrepare` followed by `opeSenderRespond`, `opeSelectOT`, and
`opeInterpolateZeroNat` equals `opePolyEvalNat (F.order d) pCoeffs α`. -/
theorem ope_otHybrid_complete (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {t dP k dR α : ℕ} {pCoeffs pts : List ℕ} (ht : 0 < t)
    (hP : pCoeffs.length ≤ dP + 1) (hdeg : dP * k ≤ dR)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) (hcard : dR + 1 ≤ pts.length) :
    ProbComp.eval (do
      let (choices, rows) ← opeReceiverPrepare F n d t k α pts
      let evalRows ← opeSenderRespond F n d dR pCoeffs pts rows
      return opeInterpolateZeroNat (F.order d) pts (opeSelectOT choices evalRows)) =
      PMF.pure (opePolyEvalNat (F.order d) pCoeffs α) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (PMF.map_id _).symm.trans (PMF.map_eq_pure_iff.mpr fun z hz => ?_)
  simp only [opeReceiverPrepare, opeSenderRespond, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, ProbComp.eval_replicate_iid,
    PMF.mem_support_map_iff, PMF.mem_support_iid_iff, ProbComp.sampleModIndex_eq_sampleModNat _ ht]
    at hz
  rcases hz with ⟨_, ⟨_, ⟨_, _, rfl⟩, _, ⟨chaffFn, hchaffSup, rfl⟩,
    _, ⟨choiceFn, hchoiceSup, rfl⟩, rfl⟩, _, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
  refine ope_complete hP (by simp) (by simp) hdeg hpts hcard (by simp) (by simp) fun i hi => ?_
  have hrow : (chaffFn ⟨i, hi⟩).length = t - 1 := by
    obtain ⟨v, _, hv⟩ := hchaffSup ⟨i, hi⟩
    simp [← hv]
  have hlt : choiceFn ⟨i, hi⟩ < t :=
    ProbComp.lt_of_mem_support_sampleModNat ht (hchoiceSup ⟨i, hi⟩)
  simp only [List.getElem_ofFn, hrow]
  omega

/-! ### Plain-model exponent-domain OPE via parallel 1-out-of-`t` ElGamal/DDH-OT -/

/-- Encoded ElGamal ciphertext `(ephem, body)` over a `PrimeOrderGroupFamily`. -/
@[ext] structure OPEExpOTCiphertext where
  /-- Encoded ephemeral group element `t • g`. -/
  ephem : List Bool
  /-- Encoded masked payload `m + t • pk`. -/
  body : List Bool
deriving DecidableEq

/-- Canonical encoding for `OPEExpOTCiphertext`. -/
enc_structure encOPEExpOTCiphertext : OPEExpOTCiphertext where
  ephem : encBits,
  body : encBits

/-- Canonical encoding for a list of 1-out-of-`t` DDH-OT ciphertext rows. -/
abbrev encOPEExpOTRows : List (List OPEExpOTCiphertext) ↪ List Bool :=
  encList (encList encOPEExpOTCiphertext)

/-- Build the receiver's `m` Round-2 base public keys `pk_{i,0}` given sender base `uWord`, choice
indices `choices`, and receiver exponents `recvCoins`: returns `some` with
`pk_{i,0} = rᵢ • g - cᵢ • uWord` when `uWord` is a canonical non-identity group element
(`F.isElem (d, uWord) && (uWord != F.encode d 0)`), and `none` otherwise. -/
@[expose] def opeExpReceiverKeys (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (uWord : List Bool) (choices : List ℕ) (recvCoins : List ℕ) : Option (List (List Bool)) :=
  if F.isElem (d, uWord) && (uWord != F.encode d 0) then
    let gW := F.encode d (F.generator d)
    some <| (choices.zip recvCoins).map fun (c, r) =>
      F.wordSub d (F.smul (d, r, gW)) (F.smul (d, c, uWord))
  else
    none

/-- `opeExpReceiverKeys` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpReceiverKeys {F : DecodablePrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {uWord : α → List Bool}
    {choices : α → List ℕ} {recvCoins : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hchoices : ComputableInPolyTime choices enc encOPEChoices)
    (hcoins : ComputableInPolyTime recvCoins enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => opeExpReceiverKeys F (d a) (uWord a) (choices a) (recvCoins a)) enc
      (encSilentOption (encList encBits)) := by
  realize_ppt [opeExpReceiverKeys]

/-- Word-level ElGamal encryption of scalar `val • g` under branch public key `pkWord` with
randomness `t`: returns `some` ciphertext when `F.isElem (d, pkWord)` holds, and `none`
otherwise. -/
@[expose] def opeExpEncryptBranch (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (val t : ℕ) : Option OPEExpOTCiphertext :=
  if F.isElem (d, pkWord) then
    let gW := F.encode d (F.generator d)
    some ⟨F.smul (d, t, gW), F.add (d, F.smul (d, val, gW), F.smul (d, t, pkWord))⟩
  else
    none

/-- Word-level ElGamal decryption of `ct` using receiver secret exponent `r`: returns
`some (body - r • ephem)` when both `ct.ephem` and `ct.body` satisfy `F.isElem`, and `none`
otherwise. -/
@[expose] def opeExpDecryptBranch (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (r : ℕ)
    (ct : OPEExpOTCiphertext) : Option (List Bool) :=
  if F.isElem (d, ct.ephem) && F.isElem (d, ct.body) then
    some (F.wordSub d ct.body (F.smul (d, r, ct.ephem)))
  else
    none

/-- Algebraic correctness of `opeExpDecryptBranch` on `opeExpEncryptBranch` under `pk = r • g`. -/
theorem opeExpDecryptBranch_encrypt (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r val t : ℕ) :
    (opeExpEncryptBranch F d (F.encode d ((r : ZMod (F.order d)) • F.generator d)) val t).bind
        (opeExpDecryptBranch F d r) =
      some (F.encode d ((val : ZMod (F.order d)) • F.generator d)) := by
  simp only [opeExpEncryptBranch, opeExpDecryptBranch, F.isElem_encode, ↓reduceIte,
    Option.bind_some, F.smul_encode, F.add_encode, Bool.and_self, F.wordSub_encode,
    smul_smul, mul_comm (t : ZMod (F.order d)), add_sub_cancel_right]

/-- Pure assembly of the sender's `m` ciphertext rows from sampled `rTail` and per-slot randomness
`randRows : List (List ℕ)`: rejects (`none`) unless `uWord` is a canonical non-identity group
element and every base key in `pk0s` (and derived slot key `pk_{i,j} = pk0 + j • uWord`) satisfies
`F.isElem`; otherwise encrypts slot `j` of row `i` under `pk_{i,j}`. -/
@[expose] def opeExpSenderReplyWithCoins (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pCoeffs rTail pts : List ℕ) (rows : List (List ℕ)) (uWord : List Bool)
    (pk0s : List (List Bool)) (randRows : List (List ℕ)) :
    Option (List (List OPEExpOTCiphertext)) :=
  if F.isElem (d, uWord) && (uWord != F.encode d 0) &&
      pk0s.all (fun pk0 => F.isElem (d, pk0)) then
    let evalRows := opeSenderEvalRows (F.order d) pCoeffs rTail pts rows
    (evalRows.zip (pk0s.zip randRows)).mapM fun (evalRow, pk0, randRow) =>
      (evalRow.zip randRow).zipIdx.mapM fun ((qVal, tVal), j) =>
        let pkj := F.add (d, pk0, F.smul (d, j, uWord))
        opeExpEncryptBranch F d pkj qVal tVal
  else
    none

/-- Explicit `if`-characterization of `opeExpSenderReplyWithCoins`: whenever `uWord` is a canonical
non-identity group element and every key in `pk0s` satisfies `F.isElem`, all derived slot keys
`pk0 + j • uWord` are canonical group elements and `opeExpSenderReplyWithCoins` returns `some`
ciphertext rows. -/
theorem opeExpSenderReplyWithCoins_eq_ite (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pCoeffs rTail pts : List ℕ) (rows : List (List ℕ)) (uWord : List Bool)
    (pk0s : List (List Bool)) (randRows : List (List ℕ)) :
    opeExpSenderReplyWithCoins F d pCoeffs rTail pts rows uWord pk0s randRows =
      if F.isElem (d, uWord) && (uWord != F.encode d 0) &&
          pk0s.all (fun pk0 => F.isElem (d, pk0)) then
        let evalRows := opeSenderEvalRows (F.order d) pCoeffs rTail pts rows
        let gW := F.encode d (F.generator d)
        some <| (evalRows.zip (pk0s.zip randRows)).map fun (evalRow, pk0, randRow) =>
          (evalRow.zip randRow).zipIdx.map fun ((qVal, tVal), j) =>
            let pkj := F.add (d, pk0, F.smul (d, j, uWord))
            ⟨F.smul (d, tVal, gW), F.add (d, F.smul (d, qVal, gW), F.smul (d, tVal, pkj))⟩
      else
        none := by
  unfold opeExpSenderReplyWithCoins
  split_ifs with hvalid
  · simp only [Bool.and_eq_true, List.all_eq_true] at hvalid
    obtain ⟨⟨hu, _⟩, hpk0s⟩ := hvalid
    obtain ⟨u, _, huEnc⟩ := F.exists_decode_eq_some_of_isElem hu
    refine List.mapM_eq_some_iff_forall₂.mpr (List.forall₂_iff_get.mpr ⟨by simp, fun i hi _ => ?_⟩)
    obtain ⟨x, _, hxEnc⟩ := F.exists_decode_eq_some_of_isElem
      (hpk0s (pk0s[i]'(by simp only [List.length_zip] at hi; omega)) (List.getElem_mem _))
    simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_map]
    refine List.mapM_eq_some_iff_forall₂.mpr (List.forall₂_iff_get.mpr ⟨by simp, fun j hj _ => ?_⟩)
    simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_zip, List.getElem_map,
      opeExpEncryptBranch, ← hxEnc, ← huEnc, F.smul_encode, F.add_encode, F.isElem_encode,
      ↓reduceIte]
  · rfl

/-- `opeExpSenderReplyWithCoins` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpSenderReplyWithCoins {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {pCoeffs rTail pts : α → List ℕ}
    {rows : α → List (List ℕ)} {uWord : α → List Bool} {pk0s : α → List (List Bool)}
    {randRows : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hP : ComputableInPolyTime pCoeffs enc (encList encNat))
    (hR : ComputableInPolyTime rTail enc (encList encNat))
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hrows : ComputableInPolyTime rows enc encOPENatRows)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hpk0s : ComputableInPolyTime pk0s enc (encList encBits))
    (hrand : ComputableInPolyTime randRows enc encOPENatRows) :
    ComputableInPolyTime
      (fun a => opeExpSenderReplyWithCoins F (d a) (pCoeffs a) (rTail a) (pts a) (rows a)
        (uWord a) (pk0s a) (randRows a))
      enc (encSilentOption encOPEExpOTRows) := by
  have hall : ComputableInPolyTime
      (fun a => (pk0s a).all fun pk0 => F.isElem (d a, pk0)) enc encBool :=
    ComputableInPolyTime.allWithInput hpk0s (by realize_ppt)
  refine ComputableInPolyTime.of_enc_eq (f := fun a =>
    if F.isElem (d a, uWord a) && (uWord a != F.encode (d a) 0) &&
        (pk0s a).all (fun pk0 => F.isElem (d a, pk0)) then
      let evalRows := opeSenderEvalRows (F.order (d a)) (pCoeffs a) (rTail a) (pts a) (rows a)
      let gW := F.encode (d a) (F.generator (d a))
      some <| (evalRows.zip ((pk0s a).zip (randRows a))).map fun (evalRow, pk0, randRow) =>
        (evalRow.zip randRow).zipIdx.map fun ((qVal, tVal), j) =>
          let pkj := F.add (d a, pk0, F.smul (d a, j, uWord a))
          ⟨F.smul (d a, tVal, gW), F.add (d a, F.smul (d a, qVal, gW), F.smul (d a, tVal, pkj))⟩
    else
      none) ?_ fun a =>
    congrArg (encSilentOption encOPEExpOTRows)
      (opeExpSenderReplyWithCoins_eq_ite F (d a) (pCoeffs a) (rTail a) (pts a) (rows a)
        (uWord a) (pk0s a) (randRows a))
  realize_ppt

/-- Input record for `opeExpSenderReply`. -/
structure OPEExpSenderReplyIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Chaff row width `t` for 1-out-of-`t` OT (encoded in unary). -/
  rowWidth : ℕ
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Sender polynomial coefficients. -/
  pCoeffs : List ℕ
  /-- Public x-coordinates. -/
  pts : List ℕ
  /-- Receiver chaff rows. -/
  rows : List (List ℕ)
  /-- Sender's Round-1 base `u = a • g`. -/
  senderKey : List Bool
  /-- Receiver's Round-2 base keys `pk_{i,0}`. -/
  recvKeys : List (List Bool)

/-- Canonical encoding for `OPEExpSenderReplyIn`. -/
enc_structure encOPEExpSenderReplyIn (F : PrimeOrderGroupFamily) : OPEExpSenderReplyIn F where
  secParam : encUnary,
  desc : F.encDesc,
  rowWidth : encUnary,
  maskDeg : encUnary,
  pCoeffs : (encList encNat),
  pts : (encList encNat),
  rows : encOPENatRows,
  senderKey : encBits,
  recvKeys : (encList encBits)

/-- Plain-model sender Round-3 reply: validates `uWord` and `pk0s`, samples `rTail` and `t`
ElGamal exponents per row, and returns `some` ciphertext rows of width `t` (or `none` on invalid
group elements). -/
@[expose] noncomputable def opeExpSenderReply (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (t dR : ℕ) (pCoeffs pts : List ℕ) (rows : List (List ℕ)) (uWord : List Bool)
    (pk0s : List (List Bool)) : ProbComp (Option (List (List OPEExpOTCiphertext))) := do
  let rTail ← OracleComp.replicate dR (F.sampleExp n d)
  let randRows ← OracleComp.replicate pts.length (OracleComp.replicate t (F.sampleExp n d))
  return opeExpSenderReplyWithCoins F d pCoeffs rTail pts rows uWord pk0s randRows

/-- `opeExpSenderReply` is uniform strict PPT on `encOPEExpSenderReplyIn`. -/
@[program_certificate]
theorem isPPTOn_opeExpSenderReply (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encOPEExpSenderReplyIn F.toPrimeOrderGroupFamily) (encSilentOption encOPEExpOTRows)
      (fun x => opeExpSenderReply F x.secParam x.desc x.rowWidth x.maskDeg x.pCoeffs x.pts x.rows
        x.senderKey x.recvKeys) := by
  have hrow : IsPPTOn (encOPEExpSenderReplyIn F.toPrimeOrderGroupFamily) (encList encNat)
      (fun x => OracleComp.replicate x.rowWidth (F.sampleExp x.secParam x.desc)) := by
    realize_ppt
  have hrand : IsPPTOn (encOPEExpSenderReplyIn F.toPrimeOrderGroupFamily) encOPENatRows
      (fun x => OracleComp.replicate x.pts.length
        (OracleComp.replicate x.rowWidth (F.sampleExp x.secParam x.desc))) :=
    hrow.replicate (by realize_ppt)
  realize_ppt [opeExpSenderReply]

/-- Receiver decrypts its chosen slot `choices[i]` of each ciphertext row using `recvCoins[i]`,
returning `none` if any choice index is out of bounds (`ctRow.length ≤ c`) or any selected
ciphertext component fails `F.isElem`. -/
@[expose] def opeExpDecryptSelected (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (choices : List ℕ) (recvCoins : List ℕ) (ctRows : List (List OPEExpOTCiphertext)) :
    Option (List (List Bool)) :=
  ((choices.zip recvCoins).zip ctRows).mapM fun ((c, r), ctRow) =>
    (ctRow[c]?).bind (opeExpDecryptBranch F d r)

private theorem opeExpDecryptSelected_eq_ite (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (choices recvCoins : List ℕ) (ctRows : List (List OPEExpOTCiphertext)) :
    opeExpDecryptSelected F d choices recvCoins ctRows =
      if ((choices.zip recvCoins).zip ctRows).all (fun ((c, _), ctRow) =>
          decide (c < ctRow.length) &&
            let ct := ctRow.getD c ⟨[], []⟩
            F.isElem (d, ct.ephem) && F.isElem (d, ct.body)) then
        some <| ((choices.zip recvCoins).zip ctRows).map fun ((c, r), ctRow) =>
          let ct := ctRow.getD c ⟨[], []⟩
          F.wordSub d ct.body (F.smul (d, r, ct.ephem))
      else
        none := by
  have hstep : ∀ (c r : ℕ) (ctRow : List OPEExpOTCiphertext),
      (ctRow[c]?).bind (opeExpDecryptBranch F d r) =
        if decide (c < ctRow.length) &&
            (let ct := ctRow.getD c ⟨[], []⟩
             F.isElem (d, ct.ephem) && F.isElem (d, ct.body)) then
          some (let ct := ctRow.getD c ⟨[], []⟩
            F.wordSub d ct.body (F.smul (d, r, ct.ephem)))
        else none := fun c r ctRow => by
    by_cases hc : c < ctRow.length
    · simp [opeExpDecryptBranch, List.getD_eq_getElem?_getD, hc]
    · simp [hc]
  unfold opeExpDecryptSelected
  split_ifs with hall
  · refine List.mapM_eq_some_iff_forall₂.mpr <| List.forall₂_map_right_iff.mpr <|
      List.forall₂_same.mpr fun ⟨⟨c, r⟩, ctRow⟩ hx => ?_
    have hrow := List.all_eq_true.mp hall (⟨⟨c, r⟩, ctRow⟩) hx
    dsimp only at hrow ⊢
    simp only [hstep, hrow, ↓reduceIte]
  · refine Option.eq_none_iff_forall_ne_some.mpr fun ys hsome =>
      hall (List.all_eq_true.mpr fun ⟨⟨c, r⟩, ctRow⟩ hx => ?_)
    obtain ⟨_, hy⟩ := List.exists_mapM_eq_some_iff.mp ⟨ys, hsome⟩ (⟨⟨c, r⟩, ctRow⟩) hx
    dsimp only at hy ⊢
    rw [hstep] at hy
    by_contra hnp
    simp only [hnp, ↓reduceIte, reduceCtorEq] at hy

/-- `opeExpDecryptSelected` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpDecryptSelected {F : DecodablePrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {choices : α → List ℕ} {recvCoins : α → List ℕ}
    {ctRows : α → List (List OPEExpOTCiphertext)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hchoices : ComputableInPolyTime choices enc encOPEChoices)
    (hcoins : ComputableInPolyTime recvCoins enc (encList encNat))
    (hcts : ComputableInPolyTime ctRows enc encOPEExpOTRows) :
    ComputableInPolyTime
      (fun a => opeExpDecryptSelected F (d a) (choices a) (recvCoins a) (ctRows a)) enc
      (encSilentOption (encList encBits)) := by
  have hall : ComputableInPolyTime
      (fun a => (((choices a).zip (recvCoins a)).zip (ctRows a)).all fun ((c, _), ctRow) =>
        decide (c < ctRow.length) &&
          let ct := ctRow.getD c ⟨[], []⟩
          F.isElem (d a, ct.ephem) && F.isElem (d a, ct.body)) enc encBool :=
    ComputableInPolyTime.allWithInput (by realize_ppt) (by realize_ppt)
  refine ComputableInPolyTime.of_enc_eq (f := fun a =>
    if (((choices a).zip (recvCoins a)).zip (ctRows a)).all (fun ((c, _), ctRow) =>
        decide (c < ctRow.length) &&
          let ct := ctRow.getD c ⟨[], []⟩
          F.isElem (d a, ct.ephem) && F.isElem (d a, ct.body)) then
      some <| (((choices a).zip (recvCoins a)).zip (ctRows a)).map fun ((c, r), ctRow) =>
        let ct := ctRow.getD c ⟨[], []⟩
        F.wordSub (d a) ct.body (F.smul (d a, r, ct.ephem))
    else
      none) ?_ fun a =>
    congrArg (encSilentOption (encList encBits))
      (opeExpDecryptSelected_eq_ite F (d a) (choices a) (recvCoins a) (ctRows a))
  realize_ppt

/-- Receiver exponent-domain reconstruction via `F.lagrangeCombine d 0`. -/
@[expose] def opeExpReceiverReconstruct (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pts : List ℕ) (elems : List (F.Carrier d)) : F.Carrier d :=
  F.lagrangeCombine d 0 (pts.zip elems)

/-- **Exact completeness of plain-model exponent-domain OPE:** for any non-identity sender base
`u ≠ 0`, chaining `opeExpReceiverKeys`, `opeExpSenderReplyWithCoins`, and `opeExpDecryptSelected`
succeeds (`some`) and recovers `F.encode d (Q(xᵢ, S(xᵢ)) • g)` at every row `i`, and
`opeExpReceiverReconstruct` recovers `(opePolyOfList (F.order d) pCoeffs).eval α • g` via
`PrimeOrderGroupFamily.lagrangeCombine_eval_smul`. -/
theorem opeExp_complete (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {dP k dR α : ℕ}
    {pCoeffs rTail sTail pts recvCoins : List ℕ} {chaffRows randRows : List (List ℕ)}
    {choices : List ℕ} (u : F.Carrier d) (hu : u ≠ 0)
    (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k) (hR : rTail.length ≤ dR)
    (hdeg : dP * k ≤ dR) (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hcard : dR + 1 ≤ pts.length) (hchaff : pts.length ≤ chaffRows.length)
    (hchoices : pts.length ≤ choices.length) (hcoins : pts.length ≤ recvCoins.length)
    (hrand : pts.length ≤ randRows.length)
    (hchoice_le : ∀ (i : ℕ) (hi : i < pts.length),
      choices[i]'(by omega) ≤ (chaffRows[i]'(by omega)).length)
    (hrand_row : ∀ (i : ℕ) (hi : i < pts.length),
      choices[i]'(by omega) < (randRows[i]'(by omega)).length) :
    let q := F.order d
    let rows := opeBuildChaffRows q α sTail pts chaffRows choices
    let elems := pts.map fun x =>
      (opeEvalPointNat q pCoeffs rTail x (opePolyEvalNat q (α :: sTail) x) : ZMod q) •
        F.generator d
    ((opeExpReceiverKeys F d (F.encode d u) choices recvCoins).bind fun pk0s =>
        (opeExpSenderReplyWithCoins F d pCoeffs rTail pts rows (F.encode d u) pk0s randRows).bind
          (opeExpDecryptSelected F d choices recvCoins)) =
      some (elems.map (F.encode d)) ∧
      opeExpReceiverReconstruct F.toPrimeOrderGroupFamily d pts elems =
        (opePolyOfList q pCoeffs).eval (α : ZMod q) • F.generator d := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨hMlt, hM0, hMeval⟩ :=
    maskedCurve_opePolyOfList_spec (q := F.order d) (α := α) hP hS hR hdeg hcard
  have huNe : (F.encode d u != F.encode d 0) = true :=
    bne_iff_ne.mpr fun h => hu (F.encode_injective d h)
  have hpk0All : (((choices.zip recvCoins).map fun (c, r) =>
      F.wordSub d (F.smul (d, r, F.encode d (F.generator d)))
        (F.smul (d, c, F.encode d u))).all fun pk0 => F.isElem (d, pk0)) = true :=
    List.all_eq_true.mpr fun _ hmem => by
      obtain ⟨⟨c, r⟩, _, rfl⟩ := List.mem_map.mp hmem
      simp only [F.smul_encode, F.wordSub_encode, F.isElem_encode]
  refine ⟨?_, ?_⟩
  · simp only [opeExpReceiverKeys, F.isElem_encode, huNe, Bool.and_self, ↓reduceIte,
      Option.bind_some, opeExpSenderReplyWithCoins_eq_ite, hpk0All, opeExpDecryptSelected]
    refine List.mapM_eq_some_iff_forall₂.mpr (List.forall₂_iff_get.mpr ⟨by
      simp only [opeSenderEvalRows, opeBuildChaffRows, List.length_map, List.length_zip]
      omega, fun i hi _ => ?_⟩)
    rw [List.get_eq_getElem, List.get_eq_getElem]
    have hi' : i < pts.length := by
      simp only [opeSenderEvalRows, opeBuildChaffRows, List.length_map, List.length_zip] at hi
      omega
    have hci' : choices[i]'(by omega) ≤
        ((chaffRows[i]'(by omega)).map (· % F.order d)).length := by
      simpa using hchoice_le i hi'
    simp only [List.getElem_zip, List.getElem_map, opeSenderEvalRows, opeBuildChaffRows,
      F.smul_encode, F.wordSub_encode, F.add_encode,
      ← List.insertIdx_eq_take_append_cons_drop _ hci']
    rw [List.getElem?_eq_getElem (by
      simp only [List.length_map, List.length_zipIdx, List.length_zip,
        List.length_insertIdx_of_le_length hci']
      exact Nat.lt_min.mpr ⟨Nat.lt_succ_of_le (hchoice_le i hi'), hrand_row i hi'⟩)]
    simp only [Option.bind_some, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
      Nat.zero_add, List.getElem_insertIdx_self, sub_add_cancel]
    simpa only [opeExpEncryptBranch, F.isElem_encode, ↓reduceIte, Option.bind_some, F.smul_encode,
      F.add_encode] using opeExpDecryptBranch_encrypt F d (recvCoins[i]'(by omega))
        (opeEvalPointNat (F.order d) pCoeffs rTail pts[i]
          (opePolyEvalNat (F.order d) (α :: sTail) pts[i]))
        ((randRows[i]'(by omega))[choices[i]'(by omega)]'(hrand_row i hi'))
  · rw [opeExpReceiverReconstruct, ← hM0, ← Nat.cast_zero (R := ZMod (F.order d)),
      ← F.lagrangeCombine_eval_smul d hpts hMlt 0 (F.generator d)]
    exact congrArg _ (List.ext_getElem (by simp) fun _ _ _ => by simp [hMeval])

/-- Input record for the keyless plain-model exponent-domain sender-privacy simulator
`opeExpSimCiphertexts`. -/
structure OPEExpSimIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Chaff row width `t` for 1-out-of-`t` OT (encoded in unary). -/
  rowWidth : ℕ
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Public x-coordinates. -/
  pts : List ℕ
  /-- Encoded ideal functionality output `F.encode d (P(α) • g)`. -/
  targetElem : List Bool
  /-- Receiver choice slot indices `choices`. -/
  choices : List ℕ
  /-- Receiver secret exponents `recvCoins`. -/
  recvCoins : List ℕ

/-- Canonical encoding for `OPEExpSimIn`. -/
enc_structure encOPEExpSimIn (F : PrimeOrderGroupFamily) : OPEExpSimIn F where
  secParam : encUnary,
  desc : F.encDesc,
  rowWidth : encUnary,
  maskDeg : encUnary,
  pts : (encList encNat),
  targetElem : encBits,
  choices : encOPEChoices,
  recvCoins : (encList encNat)

/-- Pure assembly of simulated plain-model ciphertext rows from simulated curve tail `uTail`,
chosen-slot exponents `tChosen`, and per-row unchosen-slot randomness `unchosenRows`. -/
@[expose] def opeExpSimCiphertextsWithCoins (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pts : List ℕ) (targetElem : List Bool) (choices recvCoins uTail tChosen : List ℕ)
    (unchosenRows : List (List (ℕ × ℕ))) : List (List OPEExpOTCiphertext) :=
  let gW := F.encode d (F.generator d)
  ((pts.zip (choices.zip recvCoins)).zip (tChosen.zip unchosenRows)).map
    fun ((x, c, r), tC, uRow) =>
      let hChosen := F.add (d, targetElem,
        F.smul (d, opePolyEvalNat (F.order d) (0 :: uTail) x, gW))
      let pkChosen := F.smul (d, r, gW)
      let ctChosen : OPEExpOTCiphertext :=
        ⟨F.smul (d, tC, gW), F.add (d, hChosen, F.smul (d, tC, pkChosen))⟩
      let ctsUnchosen : List OPEExpOTCiphertext := uRow.map fun (tU, zU) =>
        ⟨F.smul (d, tU, gW), F.smul (d, zU, gW)⟩
      ctsUnchosen.take c ++ ctChosen :: ctsUnchosen.drop c

/-- Keyless strict-PPT plain-model sender-privacy simulator: given only `targetElem =
F.encode d (P(α) • g)`, simulates all `m` ciphertext rows of width `t`. -/
@[expose] noncomputable def opeExpSimCiphertexts (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (t dR : ℕ) (pts : List ℕ) (targetElem : List Bool) (choices recvCoins : List ℕ) :
    ProbComp (List (List OPEExpOTCiphertext)) := do
  let uTail ← OracleComp.replicate dR (F.sampleExp n d)
  let tChosen ← OracleComp.replicate pts.length (F.sampleExp n d)
  let unchosenRows ← OracleComp.replicate pts.length
    (OracleComp.replicate (t - 1) (do
      let tU ← F.sampleExp n d
      let zU ← F.sampleExp n d
      return (tU, zU)))
  return opeExpSimCiphertextsWithCoins F d pts targetElem choices recvCoins uTail tChosen
    unchosenRows

/-- `opeExpSimCiphertexts` is uniform strict PPT on `encOPEExpSimIn`. -/
@[program_certificate]
theorem isPPTOn_opeExpSimCiphertexts (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPEExpSimIn F) encOPEExpOTRows
      (fun x => opeExpSimCiphertexts F x.secParam x.desc x.rowWidth x.maskDeg x.pts x.targetElem
        x.choices x.recvCoins) := by
  have hpair : IsPPTOn (encOPEExpSimIn F) (encProd encNat encNat)
      (fun x => do
        let tU ← F.sampleExp x.secParam x.desc
        let zU ← F.sampleExp x.secParam x.desc
        return (tU, zU)) := by
    realize_ppt
  have hurow : IsPPTOn (encOPEExpSimIn F) (encList (encProd encNat encNat))
      (fun x => OracleComp.replicate (x.rowWidth - 1) (do
        let tU ← F.sampleExp x.secParam x.desc
        let zU ← F.sampleExp x.secParam x.desc
        return (tU, zU))) :=
    hpair.replicate (by realize_ppt)
  have hurows : IsPPTOn (encOPEExpSimIn F) (encList (encList (encProd encNat encNat)))
      (fun x => OracleComp.replicate x.pts.length
        (OracleComp.replicate (x.rowWidth - 1) (do
          let tU ← F.sampleExp x.secParam x.desc
          let zU ← F.sampleExp x.secParam x.desc
          return (tU, zU)))) :=
    hurow.replicate (by realize_ppt)
  realize_ppt [opeExpSimCiphertexts, opeExpSimCiphertextsWithCoins]

end Cslib.Crypto.ObliviousPolyEval
