/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Protocols.ObliviousPolyEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Naor–Pinkas Oblivious Polynomial Evaluation (OPE)

This module defines word-level algorithms, uniform strict-PPT / polynomial-time certificates,
algebraic bridges to `Cslib.Crypto.Protocols.ObliviousPolyEval`, and end-to-end completeness for
Naor–Pinkas oblivious polynomial evaluation (STOC 1999; *SIAM Journal on Computing*, 2006) over
`ZMod (F.order d)` for a `PrimeOrderGroupFamily` `F`, in two complementary layers:

1. **Scalar OT-hybrid Naor–Pinkas OPE (chaff-pair 1-out-of-2 batch OT model):**
   * Polynomial representation `opePolyOfList` and forward left-fold evaluation `opePolyEvalNat`,
     bridging directly to `Shamir.Polynomial.tailPolynomial`, `Shamir.Polynomial.sharingPolynomial`,
     and `Protocols.ObliviousPolyEval.{evalPoint, maskedCurve}`.
   * Receiver query preparation (`opeBuildChaffPairs`, `opeReceiverPrepare`):
     hides `α` as the constant term of a degree-`k` curve `S`, embeds each evaluation `S(xᵢ)` with a
     random chaff point `uᵢ` at a random bit `bᵢ` across `m` rows `pts`.
   * Sender masking and evaluation (`opeSenderEvalPairs`, `opeSenderRespond`):
     draws `dR` mask tail coefficients via `F.sampleExp n d` and evaluates `Q(xᵢ, y) = R(xᵢ) + P(y)`
     on both entries of every row.
   * Ideal 1-out-of-2 batch OT selection (`opeSelectOT`) and receiver Lagrange reconstruction at `0`
     (`opeInterpolateZeroNat`), reusing
     `PrimeOrderGroupFamily.lagrangeWeightNat`.
   * Keyless strict-PPT OT-hybrid sender-privacy simulator (`opeSimEvalView`).
   * Exact completeness (`ope_complete`, `ope_otHybrid_complete`) recovering `P.eval α`.

2. **Plain-model exponent-domain Naor–Pinkas OPE (`P(α) • g ∈ F.Carrier d` via parallel DDH-OT):**
   * Parallel 1-out-of-2 ElGamal/DDH-OT over a shared sender base `u = a • g`
     (`opeExpReceiverKeys`, `opeExpEncryptBranch`, `opeExpDecryptBranch`,
     `opeExpSenderReply`, `opeExpDecryptSelected`, `opeExpReceiverReconstruct`), reconstructing
     `P(α) • g` via `PrimeOrderGroupFamily.lagrangeCombine`.
   * Keyless strict-PPT plain-model sender-privacy simulator (`opeExpSimCiphertexts`), taking only
     the encoded target group element `F.encode d (P(α) • g)`.
   * Exact exponent-domain completeness (`opeExp_complete`).

## Main definitions

* `Cslib.Crypto.ObliviousPolyEval.opePolyOfList`, `Cslib.Crypto.ObliviousPolyEval.opePolyEvalNat`,
  `Cslib.Crypto.ObliviousPolyEval.opeEvalPointNat`,
  `Cslib.Crypto.ObliviousPolyEval.opeInterpolateZeroNat`: polynomial evaluation and Lagrange
  interpolation at `0` modulo `q`.
* `Cslib.Crypto.ObliviousPolyEval.opeBuildChaffPairs`,
  `Cslib.Crypto.ObliviousPolyEval.opeReceiverPrepare`,
  `Cslib.Crypto.ObliviousPolyEval.opeSenderEvalPairs`,
  `Cslib.Crypto.ObliviousPolyEval.opeSenderRespond`,
  `Cslib.Crypto.ObliviousPolyEval.opeSelectOT`,
  `Cslib.Crypto.ObliviousPolyEval.opeSimEvalView`: scalar OT-hybrid OPE party algorithms and
  keyless PPT simulator.
* `Cslib.Crypto.ObliviousPolyEval.OPEExpOTCiphertext`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpOTPair`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverKeys`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpEncryptBranch`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpDecryptBranch`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSenderReply`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpDecryptSelected`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverReconstruct`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSimCiphertexts`: plain-model exponent-domain OPE
  algorithms and keyless PPT simulator.

## Main results

* `Cslib.Crypto.ObliviousPolyEval.opePolyEvalNat_cast_eq`,
  `Cslib.Crypto.ObliviousPolyEval.opePolyOfList_cons_eq_sharingPolynomial`,
  `Cslib.Crypto.ObliviousPolyEval.opeEvalPointNat_cast_eq`,
  `Cslib.Crypto.ObliviousPolyEval.opeInterpolateZeroNat_cast_eq_eval_zero`: algebraic bridges to
  `Shamir.Polynomial` and `Protocols.ObliviousPolyEval`.
* `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opePolyEvalNat`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeEvalPointNat`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeInterpolateZeroNat`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeBuildChaffPairs`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeReceiverPrepare`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeSenderEvalPairs`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeSenderRespond`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeSelectOT`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeSimEvalView`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeExpReceiverKeys`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeExpSenderReply`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeExpDecryptSelected`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeExpSimCiphertexts`: uniform polynomial-time and
  strict-PPT witnesses.
* `Cslib.Crypto.ObliviousPolyEval.ope_complete`,
  `Cslib.Crypto.ObliviousPolyEval.ope_otHybrid_complete`,
  `Cslib.Crypto.ObliviousPolyEval.opeExp_complete`: scalar and exponent-domain OPE completeness.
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

/-- Canonical encoding for a list of natural-number pairs (chaff or evaluation pairs). -/
abbrev encOPENatPairs : List (ℕ × ℕ) ↪ List Bool := encList (encProd encNat encNat)

/-- Build the receiver's `m` chaff pairs `(y_{i,0}, y_{i,1})`: row `i` puts `S(xᵢ)` at slot `bᵢ`
and `chaff[i] % q` at slot `¬bᵢ`. -/
@[expose] def opeBuildChaffPairs (q : ℕ) (α : ℕ) (sTail pts chaff : List ℕ)
    (bits : List Bool) : List (ℕ × ℕ) :=
  (pts.zip (chaff.zip bits)).map fun (x, c, b) =>
    let yReal := opePolyEvalNat q (α :: sTail) x
    let yChaff := c % q
    if b then (yChaff, yReal) else (yReal, yChaff)

/-- `opeBuildChaffPairs` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeBuildChaffPairs {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {sec : α → ℕ}
    {sTail pts chaff : α → List ℕ} {bits : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsec : ComputableInPolyTime sec enc encNat)
    (hsTail : ComputableInPolyTime sTail enc (encList encNat))
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hchaff : ComputableInPolyTime chaff enc (encList encNat))
    (hbits : ComputableInPolyTime bits enc (encList encBool)) :
    ComputableInPolyTime
      (fun a => opeBuildChaffPairs (F.order (d a)) (sec a) (sTail a) (pts a) (chaff a) (bits a))
      enc encOPENatPairs := by
  realize_ppt [opeBuildChaffPairs]

/-- Input record for `opeReceiverPrepare`. -/
structure OPEReceiverPrepIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description supplying prime modulus `q = F.order desc`. -/
  desc : F.Desc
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
  curveDeg : encUnary,
  secret : encNat,
  pts : (encList encNat)

/-- Receiver query preparation: sample hiding curve tail `sTail`, chaff values `chaff`, and choice
bits `bits`, returning `(bits, chaffPairs)`. -/
@[expose] noncomputable def opeReceiverPrepare (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ℕ) (α : ℕ) (pts : List ℕ) : ProbComp (List Bool × List (ℕ × ℕ)) := do
  let sTail ← OracleComp.replicate k (F.sampleExp n d)
  let chaff ← OracleComp.replicate pts.length (F.sampleExp n d)
  let bits ← BitString.sampleList pts.length
  return (bits, opeBuildChaffPairs (F.order d) α sTail pts chaff bits)

/-- `opeReceiverPrepare` is uniform strict PPT on `encOPEReceiverPrepIn`. -/
@[program_certificate]
theorem isPPTOn_opeReceiverPrepare (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPEReceiverPrepIn F) (encProd encBits encOPENatPairs)
      (fun x => opeReceiverPrepare F x.secParam x.desc x.curveDeg x.secret x.pts) := by
  realize_ppt [opeReceiverPrepare]

/-- Evaluate `Q(xᵢ, y_{i,0})` and `Q(xᵢ, y_{i,1})` across all rows of `pairs`. -/
@[expose] def opeSenderEvalPairs (q : ℕ) (pCoeffs rTail pts : List ℕ)
    (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (pts.zip pairs).map fun (x, y0, y1) =>
    (opeEvalPointNat q pCoeffs rTail x y0,
     opeEvalPointNat q pCoeffs rTail x y1)

/-- `opeSenderEvalPairs` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeSenderEvalPairs {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pCoeffs rTail pts : α → List ℕ}
    {pairs : α → List (ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hP : ComputableInPolyTime pCoeffs enc (encList encNat))
    (hR : ComputableInPolyTime rTail enc (encList encNat))
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hpairs : ComputableInPolyTime pairs enc encOPENatPairs) :
    ComputableInPolyTime
      (fun a => opeSenderEvalPairs (F.order (d a)) (pCoeffs a) (rTail a) (pts a) (pairs a))
      enc encOPENatPairs := by
  realize_ppt [opeSenderEvalPairs]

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
  /-- Receiver's chaff pairs `(y_{i,0}, y_{i,1})`. -/
  pairs : List (ℕ × ℕ)

/-- Canonical encoding for `OPESenderRespIn`. -/
enc_structure encOPESenderRespIn (F : PrimeOrderGroupFamily) : OPESenderRespIn F where
  secParam : encUnary,
  desc : F.encDesc,
  maskDeg : encUnary,
  pCoeffs : (encList encNat),
  pts : (encList encNat),
  pairs : encOPENatPairs

/-- Sender evaluation response: draw `rTail ← OracleComp.replicate dR (F.sampleExp n d)` and
evaluate `Q` on every chaff pair. -/
@[expose] noncomputable def opeSenderRespond (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) (pCoeffs pts : List ℕ) (pairs : List (ℕ × ℕ)) : ProbComp (List (ℕ × ℕ)) := do
  let rTail ← OracleComp.replicate dR (F.sampleExp n d)
  return opeSenderEvalPairs (F.order d) pCoeffs rTail pts pairs

/-- `opeSenderRespond` is uniform strict PPT on `encOPESenderRespIn`. -/
@[program_certificate]
theorem isPPTOn_opeSenderRespond (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPESenderRespIn F) encOPENatPairs
      (fun x => opeSenderRespond F x.secParam x.desc x.maskDeg x.pCoeffs x.pts x.pairs) := by
  realize_ppt [opeSenderRespond]

/-- Ideal 1-out-of-2 batch OT selection: given choice bits `bits` and sender evaluation pairs
`evalPairs`, select `p.2` when `b = true` and `p.1` when `b = false`. -/
@[expose] def opeSelectOT (bits : List Bool) (evalPairs : List (ℕ × ℕ)) : List ℕ :=
  (bits.zip evalPairs).map fun (b, y0, y1) => if b then y1 else y0

/-- `opeSelectOT` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeSelectOT {α : Type} {enc : α ↪ List Bool}
    {bits : α → List Bool} {evalPairs : α → List (ℕ × ℕ)}
    (hbits : ComputableInPolyTime bits enc (encList encBool))
    (hpairs : ComputableInPolyTime evalPairs enc encOPENatPairs) :
    ComputableInPolyTime (fun a => opeSelectOT (bits a) (evalPairs a)) enc (encList encNat) := by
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

/-- Selecting the receiver's chosen branch from `opeSenderEvalPairs` on `opeBuildChaffPairs`
cancels the chaff and bits identically, yielding pointwise `opeEvalPointNat` along `S(xᵢ)`. -/
theorem opeSelectOT_senderEvalPairs_chaffPairs (q α : ℕ) (pCoeffs rTail sTail pts chaff : List ℕ)
    (bits : List Bool) (hchaff : pts.length ≤ chaff.length) (hbits : pts.length ≤ bits.length) :
    opeSelectOT bits
      (opeSenderEvalPairs q pCoeffs rTail pts (opeBuildChaffPairs q α sTail pts chaff bits)) =
      pts.map fun x => opeEvalPointNat q pCoeffs rTail x (opePolyEvalNat q (α :: sTail) x) := by
  refine List.ext_getElem (by simp [opeSelectOT, opeSenderEvalPairs, opeBuildChaffPairs]; omega)
    fun i _ hi => ?_
  cases h : bits[i]'(by simp at hi; omega) <;>
    simp [opeSelectOT, opeSenderEvalPairs, opeBuildChaffPairs, h]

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
`q` with `dR + 1 ≤ pts.length`, and `chaff`/`bits` have length at least `pts.length`, receiver
reconstruction recovers `(opePolyOfList q pCoeffs).eval (α : ZMod q)` modulo `q` (and equals
`opePolyEvalNat q pCoeffs α` as a natural number). -/
theorem ope_complete {q : ℕ} [Fact q.Prime] {dP k dR α : ℕ}
    {pCoeffs rTail sTail pts chaff : List ℕ} {bits : List Bool}
    (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k) (hR : rTail.length ≤ dR)
    (hdeg : dP * k ≤ dR) (hpts : (pts.map (Nat.cast : ℕ → ZMod q)).Nodup)
    (hcard : dR + 1 ≤ pts.length) (hchaff : pts.length ≤ chaff.length)
    (hbits : pts.length ≤ bits.length) :
    opeInterpolateZeroNat q pts
      (opeSelectOT bits
        (opeSenderEvalPairs q pCoeffs rTail pts (opeBuildChaffPairs q α sTail pts chaff bits))) =
      opePolyEvalNat q pCoeffs α := by
  obtain ⟨hMlt, hM0, hMeval⟩ := maskedCurve_opePolyOfList_spec (q := q) hP hS hR hdeg hcard
  rw [opeSelectOT_senderEvalPairs_chaffPairs q α pCoeffs rTail sTail pts chaff bits hchaff hbits,
    ← Nat.mod_eq_of_lt (opeInterpolateZeroNat_lt (Fact.out : q.Prime).pos _ _),
    ← Nat.mod_eq_of_lt (opePolyEvalNat_lt (Fact.out : q.Prime).pos _ _),
    ← ZMod.natCast_eq_natCast_iff', opePolyEvalNat_cast_eq, ← hM0]
  exact opeInterpolateZeroNat_cast_eq_eval_zero hpts (by simp) hMlt fun i _ => by simp [hMeval]

/-- **Probabilistic OT-hybrid completeness:** every output in the support of honest
`opeReceiverPrepare` followed by `opeSenderRespond`, `opeSelectOT`, and `opeInterpolateZeroNat`
equals `opePolyEvalNat (F.order d) pCoeffs α`. -/
theorem ope_otHybrid_complete (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR α : ℕ} {pCoeffs pts : List ℕ}
    (hP : pCoeffs.length ≤ dP + 1) (hdeg : dP * k ≤ dR)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) (hcard : dR + 1 ≤ pts.length) :
    ProbComp.eval (do
      let (bits, pairs) ← opeReceiverPrepare F n d k α pts
      let evalPairs ← opeSenderRespond F n d dR pCoeffs pts pairs
      return opeInterpolateZeroNat (F.order d) pts (opeSelectOT bits evalPairs)) =
      PMF.pure (opePolyEvalNat (F.order d) pCoeffs α) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (PMF.map_id _).symm.trans (PMF.map_eq_pure_iff.mpr fun z hz => ?_)
  simp only [opeReceiverPrepare, opeSenderRespond, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, ProbComp.eval_replicate_iid,
    BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff] at hz
  rcases hz with ⟨_, ⟨_, ⟨_, _, rfl⟩, _, ⟨_, _, rfl⟩, _, ⟨_, _, rfl⟩, rfl⟩,
    _, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
  exact ope_complete hP (by simp) (by simp) hdeg hpts hcard (by simp) (by simp)

/-! ### Plain-model exponent-domain OPE via parallel ElGamal/DDH-OT -/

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

/-- Pair of branch ciphertexts `(branch0, branch1)` for one 1-out-of-2 DDH-OT row. -/
@[ext] structure OPEExpOTPair where
  /-- Ciphertext for branch `false`. -/
  branch0 : OPEExpOTCiphertext
  /-- Ciphertext for branch `true`. -/
  branch1 : OPEExpOTCiphertext
deriving DecidableEq

/-- Canonical encoding for `OPEExpOTPair`. -/
enc_structure encOPEExpOTPair : OPEExpOTPair where
  branch0 : encOPEExpOTCiphertext,
  branch1 : encOPEExpOTCiphertext

/-- Build the receiver's `m` Round-2 branch-0 public keys `pk_{i,0}` given sender base `u`, choice
bits `bits`, and receiver exponents `recvCoins`: `pk_{i, bᵢ} = rᵢ • g` and
`pk_{i, ¬bᵢ} = u - rᵢ • g`, so `pk_{i,0} = if bᵢ then u - rᵢ • g else rᵢ • g`. -/
@[expose] def opeExpReceiverKeys (F : PrimeOrderGroupFamily) (d : F.Desc) (uWord : List Bool)
    (bits : List Bool) (recvCoins : List ℕ) : List (List Bool) :=
  let gW := F.encode d (F.generator d)
  (bits.zip recvCoins).map fun p =>
    let vW := F.smul (d, p.2, gW)
    if p.1 then F.wordSub d uWord vW else vW

/-- `opeExpReceiverKeys` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpReceiverKeys {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {uWord : α → List Bool}
    {bits : α → List Bool} {recvCoins : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hbits : ComputableInPolyTime bits enc (encList encBool))
    (hcoins : ComputableInPolyTime recvCoins enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => opeExpReceiverKeys F (d a) (uWord a) (bits a) (recvCoins a)) enc
      (encList encBits) := by
  realize_ppt [opeExpReceiverKeys]

/-- Word-level ElGamal encryption of scalar `val • g` under branch public key `pkWord` with
randomness `t`. -/
@[expose] def opeExpEncryptBranch (F : PrimeOrderGroupFamily) (d : F.Desc) (pkWord : List Bool)
    (val t : ℕ) : OPEExpOTCiphertext :=
  let gW := F.encode d (F.generator d)
  ⟨F.smul (d, t, gW), F.add (d, F.smul (d, val, gW), F.smul (d, t, pkWord))⟩

/-- Word-level ElGamal decryption of `ct` using receiver secret exponent `r`: `body - r • ephem`. -/
@[expose] def opeExpDecryptBranch (F : PrimeOrderGroupFamily) (d : F.Desc) (r : ℕ)
    (ct : OPEExpOTCiphertext) : List Bool :=
  F.wordSub d ct.body (F.smul (d, r, ct.ephem))

/-- Algebraic correctness of `opeExpDecryptBranch` on `opeExpEncryptBranch` under `pk = r • g`. -/
theorem opeExpDecryptBranch_encrypt (F : PrimeOrderGroupFamily) (d : F.Desc) (r val t : ℕ) :
    opeExpDecryptBranch F d r
      (opeExpEncryptBranch F d (F.encode d ((r : ZMod (F.order d)) • F.generator d)) val t) =
      F.encode d ((val : ZMod (F.order d)) • F.generator d) := by
  simp only [opeExpDecryptBranch, opeExpEncryptBranch, F.smul_encode, F.add_encode,
    F.wordSub_encode, smul_smul, mul_comm (t : ZMod (F.order d)), add_sub_cancel_right]

/-- Pure assembly of the sender's `m` branch-ciphertext pairs from sampled `rTail` and branch
randomness `randPairs : List (ℕ × ℕ)`. -/
@[expose] def opeExpSenderReplyWithCoins (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pCoeffs rTail pts : List ℕ) (pairs : List (ℕ × ℕ)) (uWord : List Bool)
    (pk0s : List (List Bool)) (randPairs : List (ℕ × ℕ)) : List OPEExpOTPair :=
  let evalPairs := opeSenderEvalPairs (F.order d) pCoeffs rTail pts pairs
  (evalPairs.zip (pk0s.zip randPairs)).map fun ((q0, q1), pk0, t0, t1) =>
    let pk1 := F.wordSub d uWord pk0
    ⟨opeExpEncryptBranch F d pk0 q0 t0,
     opeExpEncryptBranch F d pk1 q1 t1⟩

/-- `opeExpSenderReplyWithCoins` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpSenderReplyWithCoins {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pCoeffs rTail pts : α → List ℕ}
    {pairs : α → List (ℕ × ℕ)} {uWord : α → List Bool} {pk0s : α → List (List Bool)}
    {randPairs : α → List (ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hP : ComputableInPolyTime pCoeffs enc (encList encNat))
    (hR : ComputableInPolyTime rTail enc (encList encNat))
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hpairs : ComputableInPolyTime pairs enc encOPENatPairs)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hpk0s : ComputableInPolyTime pk0s enc (encList encBits))
    (hrand : ComputableInPolyTime randPairs enc encOPENatPairs) :
    ComputableInPolyTime
      (fun a => opeExpSenderReplyWithCoins F (d a) (pCoeffs a) (rTail a) (pts a) (pairs a)
        (uWord a) (pk0s a) (randPairs a))
      enc (encList encOPEExpOTPair) := by
  realize_ppt [opeExpSenderReplyWithCoins, opeExpEncryptBranch]

/-- Input record for `opeExpSenderReply`. -/
structure OPEExpSenderReplyIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Sender polynomial coefficients. -/
  pCoeffs : List ℕ
  /-- Public x-coordinates. -/
  pts : List ℕ
  /-- Receiver chaff pairs. -/
  pairs : List (ℕ × ℕ)
  /-- Sender's Round-1 base `u = a • g`. -/
  senderKey : List Bool
  /-- Receiver's Round-2 branch-0 keys `pk_{i,0}`. -/
  recvKeys : List (List Bool)

/-- Canonical encoding for `OPEExpSenderReplyIn`. -/
enc_structure encOPEExpSenderReplyIn (F : PrimeOrderGroupFamily) : OPEExpSenderReplyIn F where
  secParam : encUnary,
  desc : F.encDesc,
  maskDeg : encUnary,
  pCoeffs : (encList encNat),
  pts : (encList encNat),
  pairs : encOPENatPairs,
  senderKey : encBits,
  recvKeys : (encList encBits)

/-- Plain-model sender Round-3 reply: sample `rTail` and two ElGamal exponents per row, returning
`m` pairs of branch ciphertexts. -/
@[expose] noncomputable def opeExpSenderReply (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) (pCoeffs pts : List ℕ) (pairs : List (ℕ × ℕ)) (uWord : List Bool)
    (pk0s : List (List Bool)) : ProbComp (List OPEExpOTPair) := do
  let rTail ← OracleComp.replicate dR (F.sampleExp n d)
  let randPairs ← OracleComp.replicate pts.length (do
    let t0 ← F.sampleExp n d
    let t1 ← F.sampleExp n d
    return (t0, t1))
  return opeExpSenderReplyWithCoins F d pCoeffs rTail pts pairs uWord pk0s randPairs

/-- `opeExpSenderReply` is uniform strict PPT on `encOPEExpSenderReplyIn`. -/
@[program_certificate]
theorem isPPTOn_opeExpSenderReply (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPEExpSenderReplyIn F) (encList encOPEExpOTPair)
      (fun x => opeExpSenderReply F x.secParam x.desc x.maskDeg x.pCoeffs x.pts x.pairs
        x.senderKey x.recvKeys) := by
  realize_ppt [opeExpSenderReply]

/-- Receiver decrypts its chosen branch `bᵢ` of each ciphertext pair using `rᵢ`. -/
@[expose] def opeExpDecryptSelected (F : PrimeOrderGroupFamily) (d : F.Desc) (bits : List Bool)
    (recvCoins : List ℕ) (ctPairs : List OPEExpOTPair) : List (List Bool) :=
  ((bits.zip recvCoins).zip ctPairs).map fun ((b, r), pair) =>
    let ct := if b then pair.branch1 else pair.branch0
    opeExpDecryptBranch F d r ct

/-- `opeExpDecryptSelected` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpDecryptSelected {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {bits : α → List Bool} {recvCoins : α → List ℕ}
    {ctPairs : α → List OPEExpOTPair}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hbits : ComputableInPolyTime bits enc (encList encBool))
    (hcoins : ComputableInPolyTime recvCoins enc (encList encNat))
    (hcts : ComputableInPolyTime ctPairs enc (encList encOPEExpOTPair)) :
    ComputableInPolyTime
      (fun a => opeExpDecryptSelected F (d a) (bits a) (recvCoins a) (ctPairs a)) enc
      (encList encBits) := by
  realize_ppt [opeExpDecryptSelected, opeExpDecryptBranch]

/-- Receiver exponent-domain reconstruction via `F.lagrangeCombine d 0`. -/
@[expose] def opeExpReceiverReconstruct (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pts : List ℕ) (elems : List (F.Carrier d)) : F.Carrier d :=
  F.lagrangeCombine d 0 (pts.zip elems)

/-- **Exact completeness of plain-model exponent-domain OPE:** decrypting the receiver's chosen
branches from `opeExpSenderReplyWithCoins` recovers `F.encode d (Q(xᵢ, S(xᵢ)) • g)` at every row
`i`, and `opeExpReceiverReconstruct` recovers `(opePolyOfList (F.order d) pCoeffs).eval α • g`
via `PrimeOrderGroupFamily.lagrangeCombine_eval_smul`. -/
theorem opeExp_complete (F : PrimeOrderGroupFamily) (d : F.Desc) {dP k dR α : ℕ}
    {pCoeffs rTail sTail pts chaff recvCoins : List ℕ} {bits : List Bool}
    {randPairs : List (ℕ × ℕ)} (u : F.Carrier d)
    (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k) (hR : rTail.length ≤ dR)
    (hdeg : dP * k ≤ dR) (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hcard : dR + 1 ≤ pts.length) (hchaff : pts.length ≤ chaff.length)
    (hbits : pts.length ≤ bits.length) (hcoins : pts.length ≤ recvCoins.length)
    (hrand : pts.length ≤ randPairs.length) :
    let q := F.order d
    let pairs := opeBuildChaffPairs q α sTail pts chaff bits
    let pk0s := opeExpReceiverKeys F d (F.encode d u) bits recvCoins
    let ctPairs := opeExpSenderReplyWithCoins F d pCoeffs rTail pts pairs (F.encode d u)
      pk0s randPairs
    let elems := pts.map fun x =>
      (opeEvalPointNat q pCoeffs rTail x (opePolyEvalNat q (α :: sTail) x) : ZMod q) •
        F.generator d
    opeExpDecryptSelected F d bits recvCoins ctPairs = elems.map (F.encode d) ∧
      opeExpReceiverReconstruct F d pts elems =
        (opePolyOfList q pCoeffs).eval (α : ZMod q) • F.generator d := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨hMlt, hM0, hMeval⟩ :=
    maskedCurve_opePolyOfList_spec (q := F.order d) hP hS hR hdeg hcard
  refine ⟨List.ext_getElem (by simp [opeExpDecryptSelected, opeExpSenderReplyWithCoins,
      opeSenderEvalPairs, opeBuildChaffPairs, opeExpReceiverKeys]; omega) fun i _ hi => ?_, ?_⟩
  · simp only [opeExpDecryptSelected, opeExpSenderReplyWithCoins, opeSenderEvalPairs,
      opeBuildChaffPairs, opeExpReceiverKeys, List.getElem_map, List.getElem_zip]
    cases bits[i]'(by simp at hi; omega) <;>
      simpa [F.smul_encode, F.wordSub_encode] using
        opeExpDecryptBranch_encrypt F d (recvCoins[i]'(by simp at hi; omega)) _ _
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
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Public x-coordinates. -/
  pts : List ℕ
  /-- Encoded ideal functionality output `F.encode d (P(α) • g)`. -/
  targetElem : List Bool
  /-- Receiver choice bits `bits`. -/
  bits : List Bool
  /-- Receiver secret exponents `recvCoins`. -/
  recvCoins : List ℕ

/-- Canonical encoding for `OPEExpSimIn`. -/
enc_structure encOPEExpSimIn (F : PrimeOrderGroupFamily) : OPEExpSimIn F where
  secParam : encUnary,
  desc : F.encDesc,
  maskDeg : encUnary,
  pts : (encList encNat),
  targetElem : encBits,
  bits : (encList encBool),
  recvCoins : (encList encNat)

/-- Pure assembly of simulated plain-model branch ciphertexts from simulated curve tail `uTail`
and per-row randomness `(tChosen, tUnchosen, zUnchosen)`. -/
@[expose] def opeExpSimCiphertextsWithCoins (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pts : List ℕ) (targetElem : List Bool) (bits : List Bool) (recvCoins : List ℕ)
    (uTail : List ℕ) (randTriples : List (ℕ × (ℕ × ℕ))) : List OPEExpOTPair :=
  let gW := F.encode d (F.generator d)
  ((pts.zip (bits.zip recvCoins)).zip randTriples).map fun ((x, b, r), tC, tU, zU) =>
    let hChosen := F.add (d, targetElem,
      F.smul (d, opePolyEvalNat (F.order d) (0 :: uTail) x, gW))
    let pkChosen := F.smul (d, r, gW)
    let ctChosen : OPEExpOTCiphertext :=
      ⟨F.smul (d, tC, gW), F.add (d, hChosen, F.smul (d, tC, pkChosen))⟩
    let ctUnchosen : OPEExpOTCiphertext :=
      ⟨F.smul (d, tU, gW), F.smul (d, zU, gW)⟩
    if b then ⟨ctUnchosen, ctChosen⟩ else ⟨ctChosen, ctUnchosen⟩

/-- Keyless strict-PPT plain-model sender-privacy simulator: given only `targetElem =
F.encode d (P(α) • g)`, simulates all `m` branch-ciphertext pairs. -/
@[expose] noncomputable def opeExpSimCiphertexts (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) (pts : List ℕ) (targetElem : List Bool) (bits : List Bool)
    (recvCoins : List ℕ) : ProbComp (List OPEExpOTPair) := do
  let uTail ← OracleComp.replicate dR (F.sampleExp n d)
  let randTriples ← OracleComp.replicate pts.length (do
    let tC ← F.sampleExp n d
    let tU ← F.sampleExp n d
    let zU ← F.sampleExp n d
    return (tC, (tU, zU)))
  return opeExpSimCiphertextsWithCoins F d pts targetElem bits recvCoins uTail randTriples

/-- `opeExpSimCiphertexts` is uniform strict PPT on `encOPEExpSimIn`. -/
@[program_certificate]
theorem isPPTOn_opeExpSimCiphertexts (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPEExpSimIn F) (encList encOPEExpOTPair)
      (fun x => opeExpSimCiphertexts F x.secParam x.desc x.maskDeg x.pts x.targetElem x.bits
        x.recvCoins) := by
  realize_ppt [opeExpSimCiphertexts, opeExpSimCiphertextsWithCoins]

end Cslib.Crypto.ObliviousPolyEval
