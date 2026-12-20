/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing

/-!
# Beaver Squaring Triples, One-Opening Squaring, SPDZ Lifting, and Odd-Prime Random Bits

This module formalizes Beaver squaring preprocessing pairs `(r, r²)` and their online MPC and
random-bit applications over `ZMod p` ([Beaver1991]; [DamgardPastroSmartZakarias2012]):

1. **Squaring Triple Share Structure and Ideal Preprocessing (`SquareShare`, `sampleSquareShares`,
   `squareTripleFunctionality`, `squareTripleSpec`, `squareTripleWorld`):** per-party additive
   shares `(r_i, s_i)` over `ZMod p` conditioned on `∑ i, s_i = (∑ i, r_i) * (∑ i, r_i)`, with
   proper-coalition marginal uniformity (`eval_restrict_sampleSquareShares`).
2. **One-Opening Online Squaring (`localMaskedSquareOpening`, `beaverSquareShare`,
   `sum_beaverSquareShare_eq_sq`, `eval_maskedSquareOpening_eq_uniform`):** opening the single
   masked difference `d = x - r` (half the broadcast cost of general multiplication triples) lets
   each party locally compute an additive share of `x² = d² + 2 * d * r + r²`. We prove exact
   correctness over any `[CommRing R]` and exact marginal uniformity of `d` over `ZMod p`.
3. **Synchronous `m`-Party Online Squaring Protocol (`beaverSquareProtocol`,
   `sharedSquareFunctionality`, `beaverSquareSim`, `perfectSemiHonestPrivateProper_beaverSquare`):**
   protocol over `CslibFrontier.Crypto.Protocols.MPC.Basic` in the `squareTripleSpec`-hybrid
   model, proved `PerfectSemiHonestPrivateProper` against every proper static coalition
   `I ≠ Finset.univ`.
4. **SPDZ Authenticated Squaring and Pair-against-Pair Sacrifice Check (`AuthSquare`,
   `authSquareOnline`, `authSquareSacrificePair`, `squareSacrificePairGame`):** lifting
   [DamgardPastroSmartZakarias2012] `AuthShare` linearity to one-opening squaring (preserving
   `AuthShare.Valid`), plus the degree-2 pair-against-pair sacrifice check (`≤ 2 / q` over prime
   fields `ZMod q`; [DamgardKellerLarraiaPastroSchollSmart2013]). Sacrificing a squaring pair
   against a multiplication triple is the `a = b = r` special case of
   `Cslib.Crypto.Protocols.MPC.Sacrifice`.
5. **Odd-Prime Random-Bit Generation (`canonicalSqrt`, `randBitOfSquare`, `randBitShare`,
   `randBitAuthShare`, `eval_unitSquare_and_randBit_eq`):** given nonzero `r ∈ (ZMod q)ˣ` and
   opened `s = r²` in an odd prime field `ZMod q`, choosing a square root `c` with `c² = s` yields
   `b = (c⁻¹ * r + 1) * 2⁻¹ ∈ {0, 1}` whose joint distribution with `s` factors as an exact
   product `(SquareRooted q) × Bool`, so `b` is uniform in `{0, 1}` even conditioned on `s = r²`.

## Scope

* `[Beaver1991]`, `[DamgardPastroSmartZakarias2012]`, and
  `[DamgardKellerLarraiaPastroSchollSmart2013]` are background references rather than formalized
  numbered source endpoints.
* `perfectSemiHonestPrivateProper_beaverSquare` proves information-theoretic exact privacy with an
  unrestricted `ProbComp` simulator (no PPT certificate).
* `squareSacrificePairGame` is a standalone non-interactive algebraic game over prime `ZMod q` (no
  `MACCheck` composition or opening privacy); sacrificing a squaring pair against a multiplication
  triple is the `a = b = r` special case of `Cslib.Crypto.Protocols.MPC.Sacrifice`.
* Section 5 models bit extraction conditioned on uniform `r ∈ (ZMod q)ˣ` (omitting the `r = 0`
  abort/restart step).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.SquareShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sampleSquareShares`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.squareTripleFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.squareTripleSpec`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.squareTripleWorld`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.localMaskedSquareOpening`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.beaverSquareShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sharedSquareFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.beaverSquareSchedule`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.beaverSquareProtocol`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.beaverSquareSim`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.AuthSquare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.AuthSquare.Valid`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.AuthSquare.IsSquare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.authSquareOnline`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.authSquareSacrificePair`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.squareSacrificePairGame`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.canonicalSqrt`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitOfSquare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.SquareRooted`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitAuthShare`

## Main results

* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.mem_support_sampleSquareShares_iff`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_restrict_sampleSquareShares`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sum_beaverSquareShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sum_beaverSquareShare_eq_sq`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_maskedSquareOpening_eq_uniform`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sum_output_beaverSquareProtocol`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.perfectSemiHonestPrivateProper_beaverSquare`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.Valid.authSquareOnline`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.valShares_authSquareOnline_eq_beaverSquareShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.secret_authSquareOnline_eq_sq`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.Valid.authSquareSacrificePair`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.secret_authSquareSacrificePair_eq`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_squareSacrificePairGame_le`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.probability_squareSacrificePairGame_le`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_squareSacrificePairGame_one_eq`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.canonicalSqrt_sq`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitOfSquare_mem_zero_one`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitOfSquare_eq_one_iff`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitOfSquare_eq_zero_iff`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_unitSquare_and_randBit_eq`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_randBitOfSquare_uniform`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sum_randBitShare_eq`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.Valid.randBitAuthShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.secret_randBitAuthShare_eq`

## References

* [D. Beaver, *Efficient Multiparty Protocols Using Circuit Randomization*][Beaver1991].
* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BeaverSquaring

open Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal NNReal

/-! ### 1. Squaring share structure and ideal preprocessing -/

/-- One party's additive share `(r, s)` of a Beaver squaring pair `s = r * r` over `R`. -/
@[ext] structure SquareShare (R : Type) where
  /-- Additive share of the random mask `r`. -/
  r : R
  /-- Additive share of the squared mask `s = r * r`. -/
  s : R
  deriving DecidableEq, Fintype, Inhabited, Repr

/-- Sample `m`-party additive shares `([r], [r²])` over `ZMod p`. -/
@[expose] noncomputable def sampleSquareShares (p m : ℕ) [NeZero p] :
    ProbComp (Fin m → SquareShare (ZMod p)) := do
  let r ← ProbComp.uniform (Fin m → ZMod p)
  let s ← ProbComp.sampleAdditiveShares m ((∑ i : Fin m, r i) * (∑ i : Fin m, r i))
  return fun i => ⟨r i, s i⟩

/-- Randomized `m`-party Beaver squaring pair preprocessing functionality over `ZMod p`. -/
@[expose] noncomputable def squareTripleFunctionality (p m : ℕ) [NeZero p] :
    Functionality m (fun _ => Unit) (fun _ => SquareShare (ZMod p)) := fun _ =>
  sampleSquareShares p m

/-- `m`-ary oracle specification for Beaver squaring preprocessing over `ZMod p`. -/
@[expose, reducible] def squareTripleSpec (p m : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := m
  Query _ _ := Unit
  Answer _ _ := SquareShare (ZMod p)

/-- Ideal memoryless world for `squareTripleSpec p m` backed by `squareTripleFunctionality p m`. -/
@[expose] noncomputable def squareTripleWorld (p m : ℕ) [NeZero p] :
    MultiOracleWorld (squareTripleSpec p m) :=
  fun _ q => squareTripleFunctionality p m q

/-- Support characterization for `sampleSquareShares`: an `m`-tuple lies in the support if and
only if `∑ i, (t i).s = (∑ i, (t i).r) * (∑ i, (t i).r)`. -/
theorem mem_support_sampleSquareShares_iff {p m : ℕ} [NeZero p] [NeZero m]
    (t : Fin m → SquareShare (ZMod p)) :
    t ∈ (ProbComp.eval (sampleSquareShares p m)).support ↔
      (∑ i : Fin m, (t i).s) = (∑ i : Fin m, (t i).r) * (∑ i : Fin m, (t i).r) := by
  simp only [sampleSquareShares, bind_pure_comp, pmf_norm, ProbComp.eval_uniform,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    ProbComp.mem_support_sampleAdditiveShares_iff]
  exact ⟨fun ⟨_, _, _, hs, h⟩ => h ▸ hs,
    fun hs => ⟨fun i => (t i).r, by simp [PMF.mem_support_iff], fun i => (t i).s, hs, rfl⟩⟩

/-- For every proper coalition `I ≠ Finset.univ`, the marginal distribution of `I`'s squaring
shares in `sampleSquareShares p m` is uniform on `(i : I) → SquareShare (ZMod p)`. -/
theorem eval_restrict_sampleSquareShares {p m : ℕ} [NeZero p]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) :
    (ProbComp.eval (sampleSquareShares p m)).map I.restrict =
      PMF.uniformOfFintype ((i : I) → SquareShare (ZMod p)) := by
  simpa only [sampleSquareShares, bind_pure_comp, pmf_norm, ProbComp.eval_uniform,
    Equiv.coe_fn_mk] using
    ProbComp.eval_restrict_maskedAdditiveShares I hI
      (fun r => (∑ i : Fin m, r i) * (∑ i : Fin m, r i))
      ({ toFun := fun ⟨r, s⟩ => ⟨r, s⟩, invFun := fun t => (t.r, t.s),
         left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl } :
        ZMod p × ZMod p ≃ SquareShare (ZMod p))

/-! ### 2. One-opening Beaver squaring formula and opening uniformity -/

/-- Party `i`'s single masked opening share `x_i - r_i` for Beaver squaring. -/
@[expose] def localMaskedSquareOpening {R : Type} [Sub R] (x : R) (t : SquareShare R) : R :=
  x - t.r

/-- Party `i`'s local Beaver squaring output share given the single public reconstructed opening
`d = ∑ j, (x_j - r_j)` and party `i`'s squaring share `t = (r_i, s_i)`: party `0` adds `d * d`
to `2 * d * r_i + s_i`. -/
@[expose] def beaverSquareShare {R : Type} [CommRing R] {m : ℕ}
    (i : Fin m) (d : R) (t : SquareShare R) : R :=
  (if i.val = 0 then d * d else 0) + 2 * d * t.r + t.s

/-- Sum of `beaverSquareShare` across all `m` parties (`m > 0`). -/
theorem sum_beaverSquareShare {R : Type} [CommRing R] {m : ℕ} [NeZero m]
    (d : R) (t : Fin m → SquareShare R) :
    (∑ i : Fin m, beaverSquareShare i d (t i)) =
      d * d + 2 * d * (∑ i : Fin m, (t i).r) + ∑ i : Fin m, (t i).s := by
  sum_ring [beaverSquareShare, Fin.val_eq_zero_iff, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Exact one-opening squaring correctness over any commutative ring `R`: when
`d = ∑ j, localMaskedSquareOpening (x j) (t j)` and
`∑ i, (t i).s = (∑ i, (t i).r) * (∑ i, (t i).r)`, the output shares sum to
`(∑ i, x i) * (∑ i, x i)`. -/
theorem sum_beaverSquareShare_eq_sq {R : Type} [CommRing R] {m : ℕ} [NeZero m]
    (x : Fin m → R) (t : Fin m → SquareShare R)
    (hs : (∑ i : Fin m, (t i).s) = (∑ i : Fin m, (t i).r) * (∑ i : Fin m, (t i).r)) :
    (∑ i : Fin m, beaverSquareShare i (∑ j : Fin m, localMaskedSquareOpening (x j) (t j)) (t i)) =
      (∑ i : Fin m, x i) * (∑ i : Fin m, x i) := by
  simp only [sum_beaverSquareShare, hs, localMaskedSquareOpening, Finset.sum_sub_distrib]
  ring

/-- Exact uniformity of the public masked opening `d = ∑ j, (x_j - r_j)` over `ZMod p` for any
input vector `x : Fin m → ZMod p` (`m > 0`, `p > 0`). -/
theorem eval_maskedSquareOpening_eq_uniform {p m : ℕ} [NeZero p] [NeZero m]
    (x : Fin m → ZMod p) :
    (ProbComp.eval do
      let t ← sampleSquareShares p m
      pure (∑ j : Fin m, localMaskedSquareOpening (x j) (t j))) =
      PMF.uniformOfFintype (ZMod p) := by
  rw [← PMF.uniformOfFintype_map_sub_left (∑ j : Fin m, x j),
    ← PMF.uniformOfFintype_map_sum (Finset.univ : Finset (Fin m)) Finset.univ_nonempty]
  simp only [sampleSquareShares, pmf_norm, ProbComp.eval_uniform, localMaskedSquareOpening,
    Finset.sum_sub_distrib, PMF.bind_const, PMF.map]

/-! ### 3. Synchronous $m$-party online squaring protocol and coalition privacy -/

/-- Randomized `m`-party shared-squaring functionality over `R`: outputs uniform additive shares
summing to `(∑ i, x i) * (∑ i, x i)`. -/
@[expose] noncomputable def sharedSquareFunctionality (m : ℕ) {R : Type} [CommRing R] [Fintype R] :
    Functionality m (fun _ => R) (fun _ => R) := fun x =>
  ProbComp.sampleAdditiveShares m ((∑ i : Fin m, x i) * (∑ i : Fin m, x i))

/-- Schedule for `beaverSquareProtocol p m`: one joint `squareTripleSpec p m` preprocessing call
followed by an all-to-all broadcast of `ZMod p`. -/
@[expose, reducible] def beaverSquareSchedule (p m : ℕ) : Schedule m (squareTripleSpec p m) :=
  .oracle () (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := squareTripleSpec p m) (ZMod p)

/-- Synchronous `m`-party Beaver online squaring protocol in the `squareTripleSpec p m`-hybrid
model:
1. All `m` parties invoke `squareTripleSpec p m` to receive `t_i = (r_i, s_i)`.
2. Each party `i` broadcasts the single scalar `localMaskedSquareOpening x_i t_i = x_i - r_i`.
3. Each party `i` sums `d = ∑ j, msgs j` and outputs `beaverSquareShare i d t_i`. -/
@[expose] def beaverSquareProtocol (p m : ℕ) :
    Protocol m (squareTripleSpec p m) (beaverSquareSchedule p m)
      (fun _ => ZMod p) (fun _ => Unit) (fun _ => ZMod p) :=
  oracleBroadcastProtocol (spec := squareTripleSpec p m) ()
    (fun _ _ => ())
    (fun _ => localMaskedSquareOpening)
    (fun i msgs ti => beaverSquareShare i (∑ j : Fin m, msgs j) ti)

/-- Output correctness of `beaverSquareProtocol` (`m > 0`): on every execution in the support of
`squareTripleWorld p m`, the parties' outputs sum to `(∑ i, x i) * (∑ i, x i)`. -/
theorem sum_output_beaverSquareProtocol {p m : ℕ} [NeZero p] [NeZero m]
    (x : Fin m → ZMod p)
    {res : ((i : Fin m) → PartyView (fun _ => ZMod p) (fun _ => Unit)
        (beaverSquareSchedule p m) i) × ((i : Fin m) → ZMod p)}
    (hres : res ∈ ((beaverSquareProtocol p m).evalWith (squareTripleWorld p m) x).support) :
    (∑ i : Fin m, res.snd i) = (∑ i : Fin m, x i) * (∑ i : Fin m, x i) := by
  rw [beaverSquareProtocol, evalWith_oracleBroadcastProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨t, ht, rfl⟩ := hres
  exact sum_beaverSquareShare_eq_sq x t ((mem_support_sampleSquareShares_iff t).mp ht)

/-- Proper-coalition simulator for `beaverSquareProtocol p m`: samples uniform masks `rI` for
corrupted parties `i ∈ I` and independent uniform masked openings `msgsCompl` for honest parties
`j ∈ Iᶜ`, computes the public opening `d = ∑ j, msgs j`, and reconstructs each corrupted party's
`s_i` share so that `beaverSquareShare i d t_i = zI i`. -/
@[expose] noncomputable def beaverSquareSim (p m : ℕ) [NeZero p] (I : Finset (Fin m)) :
    CoalitionSimulator (beaverSquareSchedule p m)
      (fun _ => ZMod p) (fun _ => Unit) (fun _ => ZMod p) I :=
  fun xI zI => do
    let rI ← ProbComp.uniform ((i : I) → ZMod p)
    let msgsCompl ← ProbComp.uniform ((j : (Iᶜ : Finset (Fin m))) → ZMod p)
    let msgs : Fin m → ZMod p := fun j =>
      if hj : j ∈ I then xI ⟨j, hj⟩ - rI ⟨j, hj⟩
      else msgsCompl ⟨j, Finset.mem_compl.mpr hj⟩
    let d : ZMod p := ∑ j : Fin m, msgs j
    return fun i =>
      oracleBroadcastView (spec := squareTripleSpec p m) () i.val (xI i)
        { r := rI i
          s := zI i - ((if i.val.val = 0 then d * d else 0) + 2 * d * rI i) }
        msgs

/-- Perfect semi-honest privacy of `beaverSquareProtocol p m` in `squareTripleWorld p m` against
every proper static coalition `I ≠ Finset.univ`, realizing `sharedSquareFunctionality m` over
`ZMod p`. -/
theorem perfectSemiHonestPrivateProper_beaverSquare (p m : ℕ) [NeZero p] :
    PerfectSemiHonestPrivateProper (beaverSquareProtocol p m) (squareTripleWorld p m)
      (sharedSquareFunctionality m) (beaverSquareSim p m) := by
  intro I hI x
  have : NeZero m := ⟨fun hm => hI (Finset.eq_univ_iff_forall.mpr fun j => (hm ▸ j).elim0)⟩
  simp only [pmf_norm, Protocol.realJoint, beaverSquareProtocol,
    evalWith_oracleBroadcastProtocol, squareTripleWorld, squareTripleFunctionality,
    sampleSquareShares, idealJoint, sharedSquareFunctionality, beaverSquareSim, bind_pure_comp,
    ProbComp.eval_uniform]
  exact Beaver.idealJoint_eq_realJoint_maskedOpening (G := ZMod p) I x _ _
    (fun i d ri => (if i.val = 0 then d * d else 0) + 2 * d * ri)
    (fun i ri si msgs =>
      oracleBroadcastView (spec := squareTripleSpec p m) () i (x i) ⟨ri, si⟩ msgs)
    (fun r s hs => sum_beaverSquareShare_eq_sq x (fun i => ⟨r i, s i⟩) hs)

/-! ### 4. SPDZ authenticated squaring and sacrifice checks -/

/-- SPDZ authenticated Beaver squaring pair `(⟨r⟩, ⟨s⟩)` over `ZMod p` among `n` parties
([DamgardPastroSmartZakarias2012]). -/
@[ext] structure AuthSquare (p n : ℕ) where
  /-- Authenticated share `⟨r⟩` of the random mask `r`. -/
  r : AuthShare p n
  /-- Authenticated share `⟨s⟩` of the squared mask `s = r * r`. -/
  s : AuthShare p n
  deriving DecidableEq, Inhabited

/-- Both `sq.r` and `sq.s` satisfy the SPDZ MAC relation `AuthShare.Valid alpha`. -/
@[expose] def AuthSquare.Valid {p n : ℕ} (alpha : ZMod p) (sq : AuthSquare p n) : Prop :=
  sq.r.Valid alpha ∧ sq.s.Valid alpha

/-- Algebraic squaring invariant `sq.s.secret = sq.r.secret * sq.r.secret`. -/
@[expose] def AuthSquare.IsSquare {p n : ℕ} (sq : AuthSquare p n) : Prop :=
  sq.s.secret = sq.r.secret * sq.r.secret

/-- SPDZ one-opening online squaring ([DamgardPastroSmartZakarias2012]): given authenticated
squaring pair `sq = (⟨r⟩, ⟨s⟩)` and public masked difference `d` (claimed `x - r`), computes
`⟨x²⟩ = (2 * d) • ⟨r⟩ + ⟨s⟩ + d * d`. -/
@[expose] def authSquareOnline {p n : ℕ} (sq : AuthSquare p n) (d : ZMod p) : AuthShare p n :=
  AuthShare.addConst (d * d) ((2 * d) • sq.r + sq.s)

/-- `AuthShare.Valid alpha` is preserved by `authSquareOnline` (`n > 0`) for any `d : ZMod p`. -/
theorem Valid.authSquareOnline {p n : ℕ} [NeZero n] {alpha : ZMod p}
    {sq : AuthSquare p n} (d : ZMod p) (hsq : sq.Valid alpha) :
    (authSquareOnline sq d).Valid alpha :=
  AuthShare.Valid.addConst (d * d) ((AuthShare.Valid.smul (2 * d) hsq.left).add hsq.right)

/-- Each party `i`'s value share in `authSquareOnline` agrees with `beaverSquareShare` applied to
`⟨sq.r.valShares i, sq.s.valShares i⟩`. -/
theorem valShares_authSquareOnline_eq_beaverSquareShare {p n : ℕ}
    (sq : AuthSquare p n) (d : ZMod p) (i : Fin n) :
    (authSquareOnline sq d).valShares i =
      beaverSquareShare i d ⟨sq.r.valShares i, sq.s.valShares i⟩ := by
  change (if i.val = 0 then (2 * d * sq.r.valShares i + sq.s.valShares i) + d * d
      else 2 * d * sq.r.valShares i + sq.s.valShares i) =
    (if i.val = 0 then d * d else 0) + 2 * d * sq.r.valShares i + sq.s.valShares i
  split_ifs <;> ring

/-- Exact secret reconstruction for `authSquareOnline`: when `d = sx.secret - sq.r.secret` and
`sq.IsSquare`, `(authSquareOnline sq d).secret = sx.secret * sx.secret`. -/
theorem secret_authSquareOnline_eq_sq {p n : ℕ} [NeZero n]
    (sx : AuthShare p n) (sq : AuthSquare p n) (d : ZMod p)
    (hd : d = sx.secret - sq.r.secret) (hsq : sq.IsSquare) :
    (authSquareOnline sq d).secret = sx.secret * sx.secret := by
  grind [authSquareOnline, AuthSquare.IsSquare, AuthShare.secret_addConst, AuthShare.secret_add,
    AuthShare.secret_smul]

/-- Authenticated squaring check linear combination sacrificing an auxiliary `AuthSquare`
`sqAux = (⟨a⟩, ⟨b⟩)` against `sq = (⟨r⟩, ⟨s⟩)` under random challenge `t` and opened difference
`rho` (claimed `t * r - a`): computes `(t * t) • ⟨s⟩ - ⟨b⟩ - (2 * rho) • ⟨a⟩ - rho²`. -/
@[expose] def authSquareSacrificePair {p n : ℕ}
    (sq sqAux : AuthSquare p n) (t rho : ZMod p) : AuthShare p n :=
  AuthShare.addConst (-(rho * rho)) ((t * t) • sq.s - sqAux.s - (2 * rho) • sqAux.r)

/-- `authSquareSacrificePair` preserves `AuthShare.Valid alpha` (`n > 0`). -/
theorem Valid.authSquareSacrificePair {p n : ℕ} [NeZero n] {alpha : ZMod p}
    {sq sqAux : AuthSquare p n} (t rho : ZMod p)
    (hsq : sq.Valid alpha) (haux : sqAux.Valid alpha) :
    (authSquareSacrificePair sq sqAux t rho).Valid alpha :=
  AuthShare.Valid.addConst (-(rho * rho))
    (((AuthShare.Valid.smul (t * t) hsq.right).sub haux.right).sub
      (AuthShare.Valid.smul (2 * rho) haux.left))

/-- Exact secret algebraic identity for `authSquareSacrificePair`: when
`rho = t * sq.r.secret - sqAux.r.secret`, the reconstructed secret equals
`t² * (sq.s.secret - sq.r.secret²) - (sqAux.s.secret - sqAux.r.secret²)`. -/
theorem secret_authSquareSacrificePair_eq {p n : ℕ} [NeZero n]
    (sq sqAux : AuthSquare p n) (t rho : ZMod p)
    (hrho : rho = t * sq.r.secret - sqAux.r.secret) :
    (authSquareSacrificePair sq sqAux t rho).secret =
      t * t * (sq.s.secret - sq.r.secret * sq.r.secret) -
        (sqAux.s.secret - sqAux.r.secret * sqAux.r.secret) := by
  grind [authSquareSacrificePair, AuthShare.secret_addConst, AuthShare.secret_sub,
    AuthShare.secret_smul]

/-- Standalone cheating game for `authSquareSacrificePair` with errors
`Δ₁ = s - r²` and `Δ₂ = b - a²` under uniform `t : ZMod q`. -/
@[expose] noncomputable def squareSacrificePairGame (q : ℕ) [NeZero q] (Δ₁ Δ₂ : ZMod q) :
    ProbComp Bool := do
  let t ← ProbComp.uniform (ZMod q)
  pure (decide (t * t * Δ₁ = Δ₂))

private theorem eval_squareSacrificePairGame_eq_card {q : ℕ} [NeZero q] (Δ₁ Δ₂ : ZMod q) :
    (ProbComp.eval (squareSacrificePairGame q Δ₁ Δ₂)) true =
      ((Finset.univ.filter fun t : ZMod q => t * t * Δ₁ = Δ₂).card : ℝ≥0∞) /
        (q : ℝ≥0∞) := by
  rw [squareSacrificePairGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.uniformOfFintype_bind_apply, ZMod.card, mul_comm, ← div_eq_mul_inv]
  simp only [ProbComp.eval_pure, PMF.pure_apply, true_eq_decide_iff, Finset.sum_boole]

/-- Concrete `≤ 2 / q` soundness bound in `ℝ≥0∞` for sacrificing a squaring pair against an
auxiliary squaring pair over prime `q` when `Δ₁ ≠ 0`. -/
theorem eval_squareSacrificePairGame_le {q : ℕ} [Fact (Nat.Prime q)]
    {Δ₁ : ZMod q} (hΔ : Δ₁ ≠ 0) (Δ₂ : ZMod q) :
    (ProbComp.eval (squareSacrificePairGame q Δ₁ Δ₂)) true ≤ 2 / (q : ℝ≥0∞) := by
  classical
  rw [eval_squareSacrificePairGame_eq_card]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  rcases (Finset.univ.filter fun t : ZMod q => t * t * Δ₁ = Δ₂).eq_empty_or_nonempty
    with h | ⟨t₀, ht₀⟩
  · simp [h]
  · refine (Finset.card_le_card (t := {t₀, -t₀}) fun t ht => ?_).trans Finset.card_le_two
    have hsq := mul_right_cancel₀ hΔ
      ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht₀).2.symm)
    simpa using mul_self_eq_mul_self_iff.mp hsq

/-- Real-valued `≤ 2 / q` soundness bound for `squareSacrificePairGame` when `Δ₁ ≠ 0`. -/
theorem probability_squareSacrificePairGame_le {q : ℕ} [Fact (Nat.Prime q)]
    {Δ₁ : ZMod q} (hΔ : Δ₁ ≠ 0) (Δ₂ : ZMod q) :
    Pr[squareSacrificePairGame q Δ₁ Δ₂] ≤ 2 / (q : ℝ) := by
  have hp0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  ennreal_to_real using eval_squareSacrificePairGame_le hΔ Δ₂

private theorem two_ne_zero_of_odd_prime {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (2 : ZMod q) ≠ 0 :=
  fun h => hq ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp h))

/-- Exact cheating probability `2 / q` in `squareSacrificePairGame q 1 1` over any odd prime
field `ZMod q` (`q ≠ 2`): both `t = 1` and `t = -1` satisfy `t * t * 1 = 1`, and `1 ≠ -1`. -/
theorem eval_squareSacrificePairGame_one_eq {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (ProbComp.eval (squareSacrificePairGame q 1 1)) true = 2 / (q : ℝ≥0∞) := by
  have hne : (1 : ZMod q) ≠ -1 := fun h => two_ne_zero_of_odd_prime hq (by linear_combination h)
  have hfilter :
      (Finset.univ.filter fun t : ZMod q => t * t * 1 = 1) = ({1, -1} : Finset (ZMod q)) := by
    ext t
    simpa [mul_one] using mul_self_eq_mul_self_iff (a := t) (b := (1 : ZMod q))
  rw [eval_squareSacrificePairGame_eq_card, hfilter, Finset.card_pair hne]
  norm_num

/-! ### 5. Exact odd-prime random-bit generation from `(r, r²)` -/

/-- Computable canonical square root finder in `ZMod q`: returns the least residue `x : Fin q`
satisfying `x² = s`, or `0` if `s` has no square root. -/
@[expose] def canonicalSqrt (q : ℕ) (s : ZMod q) : ZMod q :=
  match (List.finRange q).find?
      (fun x : Fin q => decide ((x.val : ZMod q) * (x.val : ZMod q) = s)) with
  | some x => (x.val : ZMod q)
  | none => 0

/-- Whenever `s : ZMod q` has a square root (`q > 0`), `canonicalSqrt q s` satisfies
`(canonicalSqrt q s)² = s`. -/
theorem canonicalSqrt_sq {q : ℕ} [NeZero q] {s : ZMod q}
    (hs : ∃ x : ZMod q, x * x = s) :
    canonicalSqrt q s * canonicalSqrt q s = s := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp <|
    List.find?_isSome (p := fun y : Fin q => decide ((y.val : ZMod q) * (y.val : ZMod q) = s)).mpr
      ⟨⟨x.val, ZMod.val_lt x⟩, List.mem_finRange _, decide_eq_true (by simpa using hx)⟩
  simpa [canonicalSqrt, hy] using List.find?_some hy

/-- Random-bit extraction formula `b = (c⁻¹ * r + 1) * 2⁻¹` from nonzero `r : ZMod q` and a
square root `c` satisfying `c² = r²`. -/
@[expose] def randBitOfSquare (q : ℕ) (c r : ZMod q) : ZMod q :=
  (c⁻¹ * r + 1) * (2 : ZMod q)⁻¹

/-- Over an odd prime field `ZMod q` (`q ≠ 2`), `randBitOfSquare q c r = 1 ↔ c = r` whenever
`r ≠ 0`. -/
theorem randBitOfSquare_eq_one_iff {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {c r : ZMod q} (hr : r ≠ 0) :
    randBitOfSquare q c r = 1 ↔ c = r := by
  have h2 := two_ne_zero_of_odd_prime hq
  by_cases hc : c = 0
  · subst hc
    simp [randBitOfSquare, hr.symm]
    grind
  · simp only [randBitOfSquare]
    field_simp
    grind

/-- Over an odd prime field `ZMod q` (`q ≠ 2`), `randBitOfSquare q c r = 0 ↔ c = -r` whenever
`r ≠ 0`. -/
theorem randBitOfSquare_eq_zero_iff {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {c r : ZMod q} (hr : r ≠ 0) :
    randBitOfSquare q c r = 0 ↔ c = -r := by
  have h2 := two_ne_zero_of_odd_prime hq
  by_cases hc : c = 0
  · subst hc
    simp [randBitOfSquare, hr, h2]
  · simp only [randBitOfSquare]
    field_simp
    grind

/-- Over an odd prime field `ZMod q` (`q ≠ 2`), if `r ≠ 0` and `c * c = r * r`, then
`randBitOfSquare q c r ∈ {0, 1}`. -/
theorem randBitOfSquare_mem_zero_one {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {c r : ZMod q} (hr : r ≠ 0) (hc : c * c = r * r) :
    randBitOfSquare q c r = 0 ∨ randBitOfSquare q c r = 1 := by
  rcases mul_self_eq_mul_self_iff.mp hc with hcr | hcr
  · exact Or.inr ((randBitOfSquare_eq_one_iff hq hr).mpr hcr)
  · exact Or.inl ((randBitOfSquare_eq_zero_iff hq hr).mpr hcr)

/-- Nonzero quadratic residues `{ s : ZMod q // ∃ u : (ZMod q)ˣ, (u : ZMod q) * u = s }`. -/
abbrev SquareRooted (q : ℕ) :=
  { s : ZMod q // ∃ u : (ZMod q)ˣ, (u : ZMod q) * u = s }

instance {q : ℕ} [Fact (Nat.Prime q)] : Nonempty (SquareRooted q) :=
  ⟨⟨1, 1, mul_one 1⟩⟩

private theorem canonicalSqrt_sq_of_mem {q : ℕ} [NeZero q] (s : SquareRooted q) :
    canonicalSqrt q s.val * canonicalSqrt q s.val = s.val :=
  canonicalSqrt_sq (by obtain ⟨u, hu⟩ := s.property; exact ⟨u, hu⟩)

private theorem canonicalSqrt_ne_zero_of_mem {q : ℕ} [Fact (Nat.Prime q)] (s : SquareRooted q) :
    canonicalSqrt q s.val ≠ 0 := by
  obtain ⟨u, hu⟩ := s.property
  intro h0
  exact u.ne_zero (mul_self_eq_zero.mp (by rw [hu, ← canonicalSqrt_sq_of_mem s, h0, zero_mul]))

private noncomputable def unitSquareRootEquiv {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (ZMod q)ˣ ≃ SquareRooted q × Bool :=
  letI : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  { toFun := fun u =>
      (⟨(u : ZMod q) * u, u, rfl⟩,
       decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1))
    invFun := fun p =>
      let c := canonicalSqrt q p.fst.val
      Units.mk0 (if p.snd then c else -c)
        (by split_ifs <;> simp [c, canonicalSqrt_ne_zero_of_mem p.fst])
    left_inv := fun u => by
      have hiff := randBitOfSquare_eq_one_iff hq (c := canonicalSqrt q ((u : ZMod q) * u)) u.ne_zero
      ext
      by_cases h : randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1
      · simp only [h, decide_true, ↓reduceIte, Units.val_mk0]
        exact hiff.mp h
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Units.val_mk0]
        have hu2 := canonicalSqrt_sq ⟨(u : ZMod q), rfl⟩
        rcases randBitOfSquare_mem_zero_one hq u.ne_zero hu2 with h0 | h1
        · rw [(randBitOfSquare_eq_zero_iff hq u.ne_zero).mp h0, neg_neg]
        · exact absurd h1 h
    right_inv := fun ⟨s, b⟩ => by
      let c := canonicalSqrt q s.val
      have hc2 : c * c = s.val := canonicalSqrt_sq_of_mem s
      have hc0 : c ≠ 0 := canonicalSqrt_ne_zero_of_mem s
      cases b
      · have hmul : (-c) * (-c) = s.val := by rw [neg_mul_neg, hc2]
        have hbit := (randBitOfSquare_eq_zero_iff hq (c := c) (neg_ne_zero.mpr hc0)).mpr
          (neg_neg c).symm
        refine Prod.ext (Subtype.ext ?_) ?_
        · exact hmul
        · change decide (randBitOfSquare q (canonicalSqrt q ((-c) * (-c))) (-c) = 1) = false
          rw [hmul, show canonicalSqrt q s.val = c from rfl, hbit, decide_eq_false_iff_not]
          exact zero_ne_one
      · have hbit := (randBitOfSquare_eq_one_iff hq hc0 (c := c)).mpr rfl
        refine Prod.ext (Subtype.ext ?_) ?_
        · exact hc2
        · change decide (randBitOfSquare q (canonicalSqrt q (c * c)) c = 1) = true
          rw [hc2, show canonicalSqrt q s.val = c from rfl, hbit]
          exact decide_eq_true rfl }

/-- Exact joint product uniformity for odd-prime random-bit generation: when `r` is uniform in
`(ZMod q)ˣ` (`q` odd prime), the pair `(s = r², b)` has exact distribution
`PMF.uniformOfFintype (SquareRooted q × Bool)`. Consequently `b` is independent of `s` and
uniform over `{false, true}` conditioned on every `s = r²`. -/
theorem eval_unitSquare_and_randBit_eq {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (PMF.uniformOfFintype (ZMod q)ˣ).map (fun u : (ZMod q)ˣ =>
      (⟨(u : ZMod q) * u, u, rfl⟩,
       decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1))) =
      PMF.uniformOfFintype (SquareRooted q × Bool) :=
  PMF.uniformOfFintype_map_equiv (unitSquareRootEquiv hq)

/-- Marginal uniformity of the extracted field bit `randBitOfSquare q (canonicalSqrt q (r²)) r`
over `{0, 1} ⊆ ZMod q` when `r ← uniform (ZMod q)ˣ` (`q` odd prime). -/
theorem eval_randBitOfSquare_uniform {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (PMF.uniformOfFintype (ZMod q)ˣ).map
      (fun u : (ZMod q)ˣ => randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u) =
      (PMF.uniformOfFintype Bool).map fun b => if b then (1 : ZMod q) else 0 := by
  have hcomp :
      (fun u : (ZMod q)ˣ => randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u) =
        (fun b : Bool => if b then (1 : ZMod q) else 0) ∘ Prod.snd ∘ unitSquareRootEquiv hq := by
    ext u
    rcases randBitOfSquare_mem_zero_one hq u.ne_zero
        (canonicalSqrt_sq ⟨(u : ZMod q), rfl⟩) with h | h <;>
      simp [unitSquareRootEquiv, h]
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
    PMF.uniformOfFintype_map_equiv (unitSquareRootEquiv hq), PMF.uniformOfFintype_prod_map_snd]

/-- Party `i`'s local additive share of the extracted random bit `b = (c⁻¹ * r + 1) * 2⁻¹`. -/
@[expose] def randBitShare {q m : ℕ} (i : Fin m) (c r_i : ZMod q) : ZMod q :=
  (if i.val = 0 then (2 : ZMod q)⁻¹ else 0) + (c⁻¹ * (2 : ZMod q)⁻¹) * r_i

/-- Additive reconstruction of `randBitShare` (`m > 0`): the shares sum to
`randBitOfSquare q c (∑ i, r i)`. -/
theorem sum_randBitShare_eq {q m : ℕ} [NeZero m]
    (c : ZMod q) (r : Fin m → ZMod q) :
    (∑ i : Fin m, randBitShare i c (r i)) = randBitOfSquare q c (∑ i : Fin m, r i) := by
  sum_ring [randBitShare, randBitOfSquare, Fin.val_eq_zero_iff, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- SPDZ authenticated share lifting of random-bit extraction: given `⟨r⟩` and canonical square
root `c` of `r²`, computes `⟨b⟩ = (c⁻¹ * 2⁻¹) • ⟨r⟩ + 2⁻¹`. -/
@[expose] def randBitAuthShare {q n : ℕ} (c : ZMod q) (sr : AuthShare q n) : AuthShare q n :=
  AuthShare.addConst (2 : ZMod q)⁻¹ ((c⁻¹ * (2 : ZMod q)⁻¹) • sr)

/-- `randBitAuthShare` preserves `AuthShare.Valid alpha` (`n > 0`). -/
theorem Valid.randBitAuthShare {q n : ℕ} [NeZero n] {alpha : ZMod q}
    (c : ZMod q) {sr : AuthShare q n} (hsr : sr.Valid alpha) :
    (randBitAuthShare c sr).Valid alpha :=
  AuthShare.Valid.addConst (2 : ZMod q)⁻¹ (AuthShare.Valid.smul (c⁻¹ * (2 : ZMod q)⁻¹) hsr)

/-- Reconstructed secret of `randBitAuthShare c sr` equals `randBitOfSquare q c sr.secret`. -/
theorem secret_randBitAuthShare_eq {q n : ℕ} [NeZero n]
    (c : ZMod q) (sr : AuthShare q n) :
    (randBitAuthShare c sr).secret = randBitOfSquare q c sr.secret := by
  simp only [randBitAuthShare, randBitOfSquare, AuthShare.secret_addConst, AuthShare.secret_smul]
  ring

end Cslib.Crypto.Protocols.MPC.BeaverSquaring
