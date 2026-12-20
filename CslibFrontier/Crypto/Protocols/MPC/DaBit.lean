/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Languages.Probabilistic.Sharing
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Doubly-Authenticated Bits (daBits), `B2A` Protocol, and Extended daBits (`edaBits`)

This module formalizes doubly-authenticated bits (daBits, Rotaru and Wood 2019), an `m`-party
Boolean-to-Arithmetic (`B2A`) conversion protocol in the `daBit` hybrid world, and extended daBit
(`edaBit`, Escudero, Ghosh, Keller, Rachuri, and Scholl, CRYPTO 2020) correlations together with
plaintext `A2B` masked-decomposition and statistical flooding lemmas over `ZMod q`:

1. **daBit Correlation (`DaBit`, `sampleDaBit`):** consistent additive sharings `([b]_q, [b]_2)`
   of a uniform secret bit `b : Bool`, support characterization (`mem_support_sampleDaBit_iff`),
   proper-coalition marginal uniformity (`eval_restrict_sampleDaBit`), and joint secret independence
   (`eval_bit_restrict_sampleDaBit`).
2. **Exact Boolean-to-Arithmetic (`B2A`) Shares (`b2aLocalShare`, `b2aAuthShare`):** masking an
   input bit `[x]_2` by `[b]_2`, opening `c = x ⊕ b`, and computing
   `[x]_q = if c then 1 - [b]_q else [b]_q`, including lifting to SPDZ `AuthShare`
   ([DamgardPastroSmartZakarias2012]) preserving `AuthShare.Valid alpha`.
3. **`MPC.Basic` `b2aProtocol`:** `m`-party protocol in `daBitWorld q m` realizing
   `b2aFunctionality` with additive output correctness (`sum_output_b2aProtocol`) and exact
   proper-coalition perfect semi-honest privacy (`perfectSemiHonestPrivateProper_b2aProtocol`).
4. **Extended daBits (`EdaBit`, `sampleEdaBit`, `bitsToZMod`, `a2bMasked`):** consistent pairs
   `([r]_q, ([r_0]_2, …, [r_{k-1}]_2))` with `r = ∑ j, r_j * 2^j`, proper-coalition marginal
   uniformity (`eval_restrict_sampleEdaBit`) and joint secret independence
   (`eval_bits_restrict_sampleEdaBit`), masked binary extraction (`a2bMasked_add_zmod_pow_two`,
   `a2bMasked_add_pow_two`), modular-wrap identities (`val_sub_bitsToZMod_wrap_int`,
   `val_add_bitsToZMod_wrap_int`), exact `ZMod (2 ^ k)` masking (`eval_map_add_bitsToZMod_pow_two`),
   and statistical flooding bounds over `ZMod q` (`dist_add_bitsToZMod_le`,
   `dist_add_bitsToZMod_lt_inv_pow`).

## Scope

* `b2aProtocol` establishes exact joint coalition-view-and-output `PerfectSemiHonestPrivateProper`
  in the ideal `daBitWorld` hybrid model with an unrestricted `ProbComp` simulator `b2aSim`; no
  polynomial-time simulator certificate, active/malicious security, or offline `daBit` generation
  protocol is formalized.
* Section 4 formalizes the ideal `sampleEdaBit` correlation sampler, plaintext `ZMod q` bit-string
  masking/unmasking (`bitsToZMod`, `a2bMasked`) and wrap identities, and single-value statistical
  flooding privacy bounds rather than a multi-party secret-shared `A2B` MPC protocol (offline
  `edaBit` verification and a shared `A2B` online protocol remain out of scope).
* Citations to Rotaru and Wood (INDOCRYPT 2019), Escudero et al. (CRYPTO 2020), and
  [DamgardPastroSmartZakarias2012] provide background context only; no theorem, page, or section
  locators are claimed or registered in `CslibFrontierResults/`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.DaBit`,
  `Cslib.Crypto.Protocols.MPC.DaBit.arithSecret`,
  `Cslib.Crypto.Protocols.MPC.DaBit.boolSecret`,
  `Cslib.Crypto.Protocols.MPC.DaBit.bit`,
  `Cslib.Crypto.Protocols.MPC.DaBit.Consistent`,
  `Cslib.Crypto.Protocols.MPC.sampleDaBit`: `daBit` share record, secrets, consistency invariant,
  and ideal `daBit` sampler.
* `Cslib.Crypto.Protocols.MPC.b2aLocalShare`,
  `Cslib.Crypto.Protocols.MPC.b2aAuthShare`: local additive and SPDZ-authenticated `B2A` shares.
* `Cslib.Crypto.Protocols.MPC.daBitSpec`,
  `Cslib.Crypto.Protocols.MPC.daBitWorld`,
  `Cslib.Crypto.Protocols.MPC.b2aSchedule`,
  `Cslib.Crypto.Protocols.MPC.b2aProtocol`,
  `Cslib.Crypto.Protocols.MPC.b2aFunctionality`,
  `Cslib.Crypto.Protocols.MPC.b2aSim`: hybrid oracle specification, `B2A` protocol, ideal
  functionality, and proper-coalition simulator.
* `Cslib.Crypto.Protocols.MPC.bitsToZMod`,
  `Cslib.Crypto.Protocols.MPC.EdaBit`,
  `Cslib.Crypto.Protocols.MPC.EdaBit.arithSecret`,
  `Cslib.Crypto.Protocols.MPC.EdaBit.bits`,
  `Cslib.Crypto.Protocols.MPC.EdaBit.Consistent`,
  `Cslib.Crypto.Protocols.MPC.sampleEdaBit`,
  `Cslib.Crypto.Protocols.MPC.a2bMasked`: `edaBit` share record, consistency invariant, ideal
  `edaBit` sampler, and plaintext masked `A2B` extractor.

## Main results

* `Cslib.Crypto.Protocols.MPC.DaBit.consistent_iff`,
  `Cslib.Crypto.Protocols.MPC.mem_support_sampleDaBit_iff`,
  `Cslib.Crypto.Protocols.MPC.eval_restrict_sampleDaBit`,
  `Cslib.Crypto.Protocols.MPC.eval_bit_restrict_sampleDaBit`: support characterization, marginal
  share uniformity, and joint bit-and-share secret independence of `sampleDaBit`.
* `Cslib.Crypto.Protocols.MPC.sum_b2aLocalShare_eq`,
  `Cslib.Crypto.Protocols.MPC.valid_b2aAuthShare`,
  `Cslib.Crypto.Protocols.MPC.valShares_b2aAuthShare_eq`,
  `Cslib.Crypto.Protocols.MPC.secret_b2aAuthShare_eq`: algebraic `B2A` correctness and SPDZ MAC
  preservation.
* `Cslib.Crypto.Protocols.MPC.sum_output_b2aProtocol`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivateProper_b2aProtocol`: output correctness and
  proper-coalition perfect semi-honest privacy for `b2aProtocol`.
* `Cslib.Crypto.Protocols.MPC.bitsToZMod_eq_sum`,
  `Cslib.Crypto.Protocols.MPC.consistent_of_mem_support_sampleEdaBit`,
  `Cslib.Crypto.Protocols.MPC.eval_restrict_sampleEdaBit`,
  `Cslib.Crypto.Protocols.MPC.eval_bits_restrict_sampleEdaBit`: `edaBit` consistency, marginal
  share uniformity, and joint bit-string-and-share secret independence.
* `Cslib.Crypto.Protocols.MPC.a2bMasked_add_zmod_pow_two`,
  `Cslib.Crypto.Protocols.MPC.a2bMasked_add_pow_two`,
  `Cslib.Crypto.Protocols.MPC.val_sub_bitsToZMod_wrap_int`,
  `Cslib.Crypto.Protocols.MPC.val_add_bitsToZMod_wrap_int`,
  `Cslib.Crypto.Protocols.MPC.eval_map_add_bitsToZMod_pow_two`,
  `Cslib.Crypto.Protocols.MPC.dist_add_bitsToZMod_le`,
  `Cslib.Crypto.Protocols.MPC.dist_add_bitsToZMod_lt_inv_pow`: plaintext `A2B` wrap/recovery
  identities, exact `ZMod (2 ^ k)` uniformity, and `s`-bit flooding bounds over `ZMod q`.

## References

* Dragos Rotaru and Tim Wood, "Marbled Circuits: Mixing Arithmetic and Boolean Circuits with
  Active Security", INDOCRYPT 2019.
* Daniel Escudero, Satrajit Ghosh, Marcel Keller, Rahul Rachuri, and Peter Scholl, "Improved
  Primitives for MPC over Mixed Arithmetic-Binary Circuits", CRYPTO 2020.
* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp
open Cslib.BitString
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped Cslib.Probability.PMF

private theorem bind_decode_prod_uniform {S α β γ δ : Type*}
    [Fintype S] [Nonempty S] [Fintype γ] [Nonempty γ] [Fintype δ] [Nonempty δ]
    {pA : S → PMF α} {pB : S → PMF β} {decode : α → β → S} {gA : α → γ} {gB : β → δ}
    (hdec : ∀ r, ∀ a ∈ (pA r).support, ∀ u ∈ (pB r).support, decode a u = r)
    (hA : ∀ r, (pA r).map gA = PMF.uniformOfFintype γ)
    (hB : ∀ r, (pB r).map gB = PMF.uniformOfFintype δ) :
    ((PMF.uniformOfFintype S).bind fun r =>
      (pA r).bind fun a => (pB r).bind fun u => PMF.pure (decode a u, gA a, gB u)) =
      PMF.uniformOfFintype (S × γ × δ) := by
  have hstep (r : S) :
      ((pA r).bind fun a => (pB r).bind fun u => PMF.pure (decode a u, gA a, gB u)) =
        (PMF.uniformOfFintype (γ × δ)).map (r, ·) := by
    calc _ = (pA r).bind fun a => (pB r).bind fun u => PMF.pure (r, gA a, gB u) :=
          PMF.bind_congr_on_support _ _ _ fun a ha =>
            PMF.bind_congr_on_support _ _ _ fun u hu => by rw [hdec r a ha u hu]
      _ = ((pA r).map gA).bind fun c => ((pB r).map gB).map (r, c, ·) := by
          simp only [pmf_norm, PMF.map]
      _ = (PMF.uniformOfFintype (γ × δ)).map (r, ·) := by
          rw [hA r, hB r, Cslib.Probability.PMF.uniformOfFintype_bind_map]
  simp_rw [hstep, Cslib.Probability.PMF.uniformOfFintype_bind_map]
  exact PMF.map_id _

/-! ### 1. Doubly-Authenticated Bits (`DaBit`) -/

/-- A doubly-authenticated bit correlation among `m` parties over arithmetic modulus `q`:
additive shares of the same secret bit `b` in `ZMod q` and `ZMod 2`. -/
@[ext] structure DaBit (q m : ℕ) where
  /-- Party `i`'s additive share of `b` in `ZMod q`. -/
  arithShares : Fin m → ZMod q
  /-- Party `i`'s additive share of `b` in `ZMod 2`. -/
  boolShares : Fin m → ZMod 2
  deriving DecidableEq, Inhabited

namespace DaBit

/-- Reconstructed arithmetic secret `∑ i, d.arithShares i : ZMod q`. -/
@[expose] def arithSecret {q m : ℕ} (d : DaBit q m) : ZMod q :=
  ∑ i : Fin m, d.arithShares i

/-- Reconstructed Boolean secret `∑ i, d.boolShares i : ZMod 2`. -/
@[expose] def boolSecret {q m : ℕ} (d : DaBit q m) : ZMod 2 :=
  ∑ i : Fin m, d.boolShares i

/-- Reconstructed Boolean value of `d` as a `Bool`. -/
@[expose] def bit {q m : ℕ} (d : DaBit q m) : Bool :=
  bitEquiv d.boolSecret

/-- Consistency invariant: there exists a bit `b : Bool` shared identically in `ZMod q` and
`ZMod 2`. -/
@[expose] def Consistent {q m : ℕ} (d : DaBit q m) : Prop :=
  ∃ b : Bool, d.arithSecret = (b.toNat : ZMod q) ∧ d.boolSecret = bitEquiv.symm b

/-- A `DaBit` is consistent iff its arithmetic sum equals `(d.bit.toNat : ZMod q)`. -/
theorem consistent_iff {q m : ℕ} (d : DaBit q m) :
    d.Consistent ↔ d.arithSecret = ((d.bit).toNat : ZMod q) :=
  ⟨fun ⟨_, ha, hb⟩ => by simp [bit, hb, ha],
   fun ha => ⟨d.bit, ha, (bitEquiv.symm_apply_apply d.boolSecret).symm⟩⟩

end DaBit

/-- Ideal correlated `daBit` sampler: draws `b ← uniform Bool`, then independent uniform additive
`m`-party shares of `(b.toNat : ZMod q)` and `bitEquiv.symm b : ZMod 2`. -/
@[expose] noncomputable def sampleDaBit (q m : ℕ) [NeZero q] : ProbComp (DaBit q m) := do
  let b ← ProbComp.uniform Bool
  let arith ← ProbComp.sampleAdditiveShares m (b.toNat : ZMod q)
  let bool ← ProbComp.sampleAdditiveShares m (bitEquiv.symm b)
  return ⟨arith, bool⟩

/-- Evaluation of `sampleDaBit q m` as uniform sampling of the secret bit followed by independent
arithmetic and Boolean additive shares. -/
theorem eval_sampleDaBit (q m : ℕ) [NeZero q] :
    ProbComp.eval (sampleDaBit q m) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (b.toNat : ZMod q))).bind fun arith =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitEquiv.symm b))).bind fun bool =>
            PMF.pure (⟨arith, bool⟩ : DaBit q m) := by
  simp only [sampleDaBit, pmf_norm, ProbComp.eval_uniform]

/-- Exact support characterization of `sampleDaBit`: `d` is supported iff `d.Consistent`. -/
theorem mem_support_sampleDaBit_iff {q m : ℕ} [NeZero m] [NeZero q] (d : DaBit q m) :
    d ∈ (ProbComp.eval (sampleDaBit q m)).support ↔ d.Consistent := by
  simp only [sampleDaBit, DaBit.Consistent, DaBit.arithSecret, DaBit.boolSecret, pmf_norm,
    ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    ProbComp.mem_support_sampleAdditiveShares_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and]
  exact ⟨fun ⟨b, _, ha, _, hu, h⟩ => h ▸ ⟨b, ha, hu⟩,
    fun ⟨b, ha, hu⟩ => ⟨b, d.arithShares, ha, d.boolShares, hu, rfl⟩⟩

/-- For any proper coalition `I ≠ Finset.univ`, the secret bit `d.bit` and the corrupted parties'
`daBit` shares `(I.restrict d.arithShares, I.restrict d.boolShares)` are jointly uniformly
distributed on `Bool × (I → ZMod q) × (I → ZMod 2)`, proving exact secret independence. -/
theorem eval_bit_restrict_sampleDaBit {q m : ℕ} [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) :
    (ProbComp.eval (sampleDaBit q m)).map (fun d =>
        (d.bit, I.restrict d.arithShares, I.restrict d.boolShares)) =
      PMF.uniformOfFintype (Bool × ((i : I) → ZMod q) × ((i : I) → ZMod 2)) := by
  have : NeZero m := ⟨fun hm => hI (Finset.eq_univ_iff_forall.mpr fun j => (hm ▸ j).elim0)⟩
  simp only [sampleDaBit, pmf_norm, ProbComp.eval_uniform]
  refine bind_decode_prod_uniform
    (fun b _ _ u hu => by
      simp only [DaBit.bit, DaBit.boolSecret, ProbComp.sum_sampleAdditiveShares _ hu,
        RingEquiv.apply_symm_apply])
    (fun _ => ProbComp.eval_restrict_sampleAdditiveShares I hI _)
    (fun _ => ProbComp.eval_restrict_sampleAdditiveShares I hI _)

/-- For any proper coalition `I ≠ Finset.univ`, the corrupted parties' `daBit` shares
`(I.restrict d.arithShares, I.restrict d.boolShares)` are marginally uniformly distributed on
`(I → ZMod q) × (I → ZMod 2)`. Corollary of `eval_bit_restrict_sampleDaBit`. -/
theorem eval_restrict_sampleDaBit {q m : ℕ} [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) :
    (ProbComp.eval (sampleDaBit q m)).map (fun d => (I.restrict d.arithShares,
        I.restrict d.boolShares)) =
      PMF.uniformOfFintype (((i : I) → ZMod q) × ((i : I) → ZMod 2)) := by
  simpa only [PMF.map_comp, Function.comp_def,
    Cslib.Probability.PMF.uniformOfFintype_prod_map_snd] using
    congrArg (·.map Prod.snd) (eval_bit_restrict_sampleDaBit (q := q) I hI)

/-! ### 2. Boolean-to-Arithmetic (`B2A`) Conversion and SPDZ `AuthShare` Lifting -/

/-- Local `B2A` arithmetic conversion share for party `i`: given opened masked bit `c = x ⊕ b`
and party `i`'s arithmetic `daBit` share `b_i` of `b`, output party `i`'s share of `x`:
`if c then (if i.val = 0 then 1 else 0) - b_i else b_i`. -/
@[expose] def b2aLocalShare {q m : ℕ} (c : Bool) (i : Fin m) (b_i : ZMod q) : ZMod q :=
  if c then (if i.val = 0 then 1 else 0) - b_i else b_i

private theorem b2aLocalShare_involutive {q m : ℕ} (c : Bool) (i : Fin m) (u : ZMod q) :
    b2aLocalShare c i (b2aLocalShare c i u) = u := by
  cases c <;> simp [b2aLocalShare]

/-- Exact additive reconstruction of `B2A` from a consistent `daBit`:
if `∑ i, b_i = (b.toNat : ZMod q)`, then
`∑ i, b2aLocalShare (xor x b) i b_i = (x.toNat : ZMod q)`. -/
theorem sum_b2aLocalShare_eq {q m : ℕ} [NeZero m]
    (x b : Bool) (bShares : Fin m → ZMod q)
    (hb : ∑ i : Fin m, bShares i = (b.toNat : ZMod q)) :
    ∑ i : Fin m, b2aLocalShare (xor x b) i (bShares i) = (x.toNat : ZMod q) := by
  cases x <;> cases b <;> simp [b2aLocalShare, Finset.sum_sub_distrib, hb]

/-- SPDZ authenticated `B2A` conversion: given opened masked bit `c = x ⊕ b` and authenticated
arithmetic `daBit` share `⟨b⟩`, return `AuthShare.addConst 1 (-sb)` if `c` else `sb`
([DamgardPastroSmartZakarias2012]). -/
@[expose] def b2aAuthShare {q m : ℕ} (c : Bool) (sb : AuthShare q m) : AuthShare q m :=
  if c then AuthShare.addConst 1 (-sb) else sb

/-- `b2aAuthShare` preserves the SPDZ global MAC invariant `AuthShare.Valid alpha`. -/
theorem valid_b2aAuthShare {q m : ℕ} [NeZero m] {alpha : ZMod q} (c : Bool) {sb : AuthShare q m}
    (hsb : sb.Valid alpha) : (b2aAuthShare c sb).Valid alpha :=
  match c with
  | false => hsb
  | true => AuthShare.Valid.addConst 1 (AuthShare.Valid.neg hsb)

/-- Each party's value share in `b2aAuthShare c sb` agrees pointwise with `b2aLocalShare c`. -/
theorem valShares_b2aAuthShare_eq {q m : ℕ} (c : Bool) (sb : AuthShare q m) (i : Fin m) :
    (b2aAuthShare c sb).valShares i = b2aLocalShare c i (sb.valShares i) := by
  cases c
  · rfl
  · change (if i.val = 0 then -sb.valShares i + 1 else -sb.valShares i) =
      (if i.val = 0 then 1 else 0) - sb.valShares i
    split_ifs <;> ring

/-- Exact secret recovery for `b2aAuthShare`: when `c = x ^^ b` and `sb.secret = (b.toNat : ZMod q)`
with `[NeZero m]`, `(b2aAuthShare c sb).secret = (x.toNat : ZMod q)`. -/
theorem secret_b2aAuthShare_eq {q m : ℕ} [NeZero m] (x b : Bool) {sb : AuthShare q m}
    (hsb : sb.secret = (b.toNat : ZMod q)) :
    (b2aAuthShare (xor x b) sb).secret = (x.toNat : ZMod q) := by
  simpa only [AuthShare.secret, valShares_b2aAuthShare_eq] using
    sum_b2aLocalShare_eq x b sb.valShares hsb

/-! ### 3. `MPC.Basic` `B2A` Conversion Protocol in the `daBit` Hybrid World -/

/-- Hybrid oracle specification providing `m`-party `daBit` shares `(b_i^A, b_i^B)`. -/
@[expose, reducible] def daBitSpec (q m : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := m
  Query _ _ := Unit
  Answer _ _ := ZMod q × ZMod 2

/-- Ideal memoryless world answering `.oracle ()` queries via `sampleDaBit q m`. -/
@[expose] noncomputable def daBitWorld (q m : ℕ) [NeZero q] : MultiOracleWorld (daBitSpec q m) :=
  fun () _ => (fun d => fun i => (d.arithShares i, d.boolShares i)) <$> sampleDaBit q m

/-- Evaluation of `daBitWorld q m` as pushing `sampleDaBit q m` forward to per-party
`(arith, bool)` share pairs. -/
theorem eval_daBitWorld {q m : ℕ} [NeZero q] (u : Unit)
    (q_ : (i : Fin m) → (daBitSpec q m).Query u i) :
    ProbComp.eval (daBitWorld q m u q_) =
      (ProbComp.eval (sampleDaBit q m)).map fun d i => (d.arithShares i, d.boolShares i) := by
  simp only [daBitWorld, ProbComp.eval_map]

/-- Schedule for `b2aProtocol q m`: one `daBit` oracle round followed by one all-to-all broadcast
round in `ZMod 2`. -/
@[expose, reducible] def b2aSchedule (q m : ℕ) : Schedule m (daBitSpec q m) :=
  .oracle () (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := daBitSpec q m) (ZMod 2)

/-- `m`-party `B2A` conversion protocol in `daBitWorld q m`:
1. Query `daBitSpec` for shares `(b_i^A, b_i^B)` of a random bit `b`.
2. Broadcast `c_i = x_i + b_i^B : ZMod 2`.
3. Reconstruct `c = bitEquiv (∑ j, c_j)` and output `b2aLocalShare c i b_i^A : ZMod q`. -/
@[expose] def b2aProtocol (q m : ℕ) :
    Protocol m (daBitSpec q m) (b2aSchedule q m)
      (fun _ => ZMod 2) (fun _ => Unit) (fun _ => ZMod q) :=
  oracleBroadcastProtocol (spec := daBitSpec q m) ()
    (fun _ _ => ())
    (fun _ x_i pair => x_i + pair.snd)
    (fun i msgs pair => b2aLocalShare (bitEquiv (∑ j : Fin m, msgs j)) i pair.fst)

/-- Exact joint view-and-output evaluation of `b2aProtocol q m` in `daBitWorld q m`. -/
theorem evalWith_b2aProtocol {q m : ℕ} [NeZero q] (x : Fin m → ZMod 2) :
    (b2aProtocol q m).evalWith (daBitWorld q m) x =
      (ProbComp.eval (sampleDaBit q m)).map fun d =>
        (fun i => oracleBroadcastView (spec := daBitSpec q m) () i (x i)
          (d.arithShares i, d.boolShares i) (fun j => x j + d.boolShares j),
         fun i => b2aLocalShare (bitEquiv (∑ j : Fin m, (x j + d.boolShares j)))
           i (d.arithShares i)) := by
  rw [b2aProtocol, evalWith_oracleBroadcastProtocol, daBitWorld, ProbComp.eval_map,
    PMF.map_comp]
  rfl

/-- Output correctness of `b2aProtocol`: every supported execution outputs additive `ZMod q`
shares summing to `((bitEquiv (∑ i, x i)).toNat : ZMod q)`. -/
theorem sum_output_b2aProtocol {q m : ℕ} [NeZero m] [NeZero q] (x : Fin m → ZMod 2)
    {res : ((i : Fin m) → PartyView (fun _ => ZMod 2) (fun _ => Unit) (b2aSchedule q m) i) ×
      ((i : Fin m) → ZMod q)}
    (hres : res ∈ ((b2aProtocol q m).evalWith (daBitWorld q m) x).support) :
    (∑ i : Fin m, res.snd i) = ((bitEquiv (∑ i : Fin m, x i)).toNat : ZMod q) := by
  supp_cases hres [b2aProtocol, evalWith_oracleBroadcastProtocol, daBitWorld, PMF.map_comp] with
    ⟨d, hd, rfl⟩
  obtain ⟨b, ha, hb⟩ := (mem_support_sampleDaBit_iff d).mp hd
  have hc : bitEquiv (∑ j : Fin m, (x j + d.boolShares j)) =
      xor (bitEquiv (∑ j : Fin m, x j)) b := by
    rw [Finset.sum_add_distrib, map_add, show ∑ j, d.boolShares j = d.boolSecret from rfl,
      hb, RingEquiv.apply_symm_apply]
    rfl
  dsimp only [Function.comp_def]
  rw [hc]
  exact sum_b2aLocalShare_eq (bitEquiv (∑ j : Fin m, x j)) b d.arithShares ha

/-- Ideal randomized `B2A` functionality: outputs uniform additive `ZMod q` shares of
`((bitEquiv (∑ i, x i)).toNat : ZMod q)`. -/
@[expose] noncomputable def b2aFunctionality (q m : ℕ) [NeZero q] :
    Functionality m (fun _ => ZMod 2) (fun _ => ZMod q) :=
  fun x => ProbComp.sampleAdditiveShares m ((bitEquiv (∑ i : Fin m, x i)).toNat : ZMod q)

/-- Proper-coalition simulator for `b2aProtocol` in `daBitWorld q m`:
samples a uniform public masked bit `c : Bool` and uniform broadcast shares `cE` on
`Finset.univ.erase j₀` (for an honest party `j₀ ∉ I`) summing to `bitEquiv.symm c`, recovers each
corrupted party `i ∈ I`'s Boolean share as `msgs i.val + xI i` and its arithmetic `daBit` share via
the involution `b2aLocalShare c i.val (outI i)`. -/
@[expose] noncomputable def b2aSim (q m : ℕ) (I : Finset (Fin m)) :
    CoalitionSimulator (b2aSchedule q m) (fun _ => ZMod 2) (fun _ => Unit) (fun _ => ZMod q) I :=
  fun xI outI => do
    let c ← ProbComp.uniform Bool
    if hIc : (Iᶜ : Finset (Fin m)).Nonempty then
      let j₀ : Fin m := hIc.choose
      let cE ← ProbComp.uniform ((k : (Finset.univ.erase j₀ : Finset (Fin m))) → ZMod 2)
      let msgs : Fin m → ZMod 2 := ProbComp.completeSharesErase j₀ (bitEquiv.symm c) cE
      return fun i =>
        oracleBroadcastView (spec := daBitSpec q m) () i.val (xI i)
          (b2aLocalShare c i.val (outI i), msgs i.val + xI i) msgs
    else
      return fun i =>
        oracleBroadcastView (spec := daBitSpec q m) () i.val (xI i)
          (b2aLocalShare c i.val (outI i), xI i) (fun _ => 0)

/-- Evaluation of `b2aSim q m I` for a proper coalition `I ≠ Finset.univ`, expressing the
simulated corrupted view distribution directly as a uniform bind over masked bit `c` and honest
broadcast shares. -/
theorem eval_b2aSim {q m : ℕ} (I : Finset (Fin m))
    (hIc : (Iᶜ : Finset (Fin m)).Nonempty)
    (xI : (i : I) → ZMod 2) (outI : (i : I) → ZMod q) :
    ProbComp.eval (b2aSim q m I xI outI) =
      (PMF.uniformOfFintype Bool).bind fun c =>
        (PMF.uniformOfFintype
            ((k : (Finset.univ.erase hIc.choose : Finset (Fin m))) → ZMod 2)).map fun cE =>
          let msgs := ProbComp.completeSharesErase hIc.choose (bitEquiv.symm c) cE
          fun i => oracleBroadcastView (spec := daBitSpec q m) () i.val (xI i)
            (b2aLocalShare c i.val (outI i), msgs i.val + xI i) msgs := by
  simp only [b2aSim, hIc, ↓reduceDIte, pmf_norm, ProbComp.eval_uniform]
  rfl

private def b2aCoinsEquiv {q m : ℕ} (jSim : Fin m) (x : Fin m → ZMod 2) :
    (Bool × (Finset.univ.erase jSim → ZMod q) × (Finset.univ.erase jSim → ZMod 2)) ≃
    ((Finset.univ.erase jSim → ZMod q) × Bool × (Finset.univ.erase jSim → ZMod 2)) where
  toFun := fun ⟨b, aE, uE⟩ =>
    let c := xor (bitEquiv (∑ j : Fin m, x j)) b
    (fun k => b2aLocalShare c k.val (aE k), c, fun k => x k.val + uE k)
  invFun := fun ⟨zE, c, cE⟩ =>
    let b := xor (bitEquiv (∑ j : Fin m, x j)) c
    (b, fun k => b2aLocalShare c k.val (zE k), fun k => x k.val + cE k)
  left_inv := fun ⟨b, aE, uE⟩ => by
    have hc : xor (bitEquiv (∑ j : Fin m, x j)) (xor (bitEquiv (∑ j : Fin m, x j)) b) = b := by
      cases bitEquiv (∑ j : Fin m, x j) <;> cases b <;> rfl
    refine Prod.ext hc (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
    · exact b2aLocalShare_involutive _ k.val (aE k)
    · dsimp only
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  right_inv := fun ⟨zE, c, cE⟩ => by
    have hc : xor (bitEquiv (∑ j : Fin m, x j)) (xor (bitEquiv (∑ j : Fin m, x j)) c) = c := by
      cases bitEquiv (∑ j : Fin m, x j) <;> cases c <;> rfl
    refine Prod.ext (funext fun k => ?_) (Prod.ext hc (funext fun k => ?_))
    · dsimp only
      rw [hc]
      exact b2aLocalShare_involutive c k.val (zE k)
    · dsimp only
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private theorem completeSharesErase_comp_of_sum {m : ℕ} {G H : Type}
    [AddCommGroup G] [AddCommGroup H] (jSim : Fin m) {tG : G} {tH : H}
    (f : Fin m → G → H) (uE : Finset.univ.erase jSim → G)
    (hsum : ∑ i : Fin m, f i (ProbComp.completeSharesErase jSim tG uE i) = tH) :
    ProbComp.completeSharesErase jSim tH (fun k => f k.val (uE k)) =
      fun i => f i (ProbComp.completeSharesErase jSim tG uE i) := by
  have hres : (Finset.univ.erase jSim).restrict
      (fun i => f i (ProbComp.completeSharesErase jSim tG uE i)) = fun k => f k.val (uE k) :=
    funext fun k => by
      simp [Finset.restrict, ProbComp.completeSharesErase, (Finset.mem_erase.mp k.property).1]
  exact hres ▸ ProbComp.completeSharesErase_restrict_erase jSim hsum

/-- **Perfect Semi-Honest Privacy for `b2aProtocol`:** `b2aProtocol` perfectly simulates every
proper static coalition `I ≠ Finset.univ` against `b2aFunctionality` in `daBitWorld q m`. -/
theorem perfectSemiHonestPrivateProper_b2aProtocol (q m : ℕ) [NeZero m] [NeZero q] :
    PerfectSemiHonestPrivateProper (b2aProtocol q m) (daBitWorld q m) (b2aFunctionality q m)
      (b2aSim q m) := by
  classical
  intro I hI x
  have hIc : (Iᶜ : Finset (Fin m)).Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (by simpa [Finset.compl_eq_empty_iff] using hI)
  let jSim : Fin m := hIc.choose
  symm
  simp only [Protocol.realJoint, b2aProtocol, evalWith_oracleBroadcastProtocol, daBitWorld,
    sampleDaBit, idealJoint, b2aFunctionality, b2aSim, hIc, ↓reduceDIte, Finset.restrict, pmf_norm,
    ProbComp.eval_uniform, ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jSim]
  relabel_uniform b2aCoinsEquiv jSim x with p
  rcases p with ⟨b, aE, uE⟩
  have hcEq :
      bitEquiv (∑ j : Fin m, (x j + ProbComp.completeSharesErase jSim (bitEquiv.symm b) uE j)) =
        xor (bitEquiv (∑ j : Fin m, x j)) b := by
    rw [Finset.sum_add_distrib, ProbComp.sum_completeSharesErase, map_add,
      RingEquiv.apply_symm_apply]
    rfl
  dsimp only [b2aCoinsEquiv, Equiv.coe_fn_mk]
  rw [hcEq, completeSharesErase_comp_of_sum jSim (fun j u => x j + u) uE (by
      simpa only [RingEquiv.symm_apply_apply] using congrArg bitEquiv.symm hcEq),
    completeSharesErase_comp_of_sum jSim (b2aLocalShare (xor (bitEquiv (∑ j, x j)) b)) aE
      (sum_b2aLocalShare_eq (bitEquiv (∑ j, x j)) b _
        (ProbComp.sum_completeSharesErase jSim _ aE))]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
  simp only [jSim, Prod.map_apply, Finset.restrict, oracleBroadcastView, b2aLocalShare_involutive,
    add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-! ### 4. Extended daBits (`EdaBit`) and Plaintext `A2B` Masked Decomposition -/

/-- Interpret a `k`-bit word `r : BitString k` (LSB first, via `BitString.equivFin`) in `ZMod q`.
-/
@[expose] def bitsToZMod (q : ℕ) {k : ℕ} (r : BitString k) : ZMod q :=
  ((equivFin k r : ℕ) : ZMod q)

/-- `bitsToZMod q r` equals the weighted binary digit sum `∑ j, (r j).toNat * 2 ^ j` in `ZMod q`.
-/
theorem bitsToZMod_eq_sum (q : ℕ) {k : ℕ} (r : BitString k) :
    bitsToZMod q r = ∑ j : Fin k, ((r j).toNat : ZMod q) * (2 : ZMod q) ^ (j : ℕ) := by
  simp only [bitsToZMod, val_equivFin_eq_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- An extended daBit (`edaBit`) of bit-length `k` among `m` parties over arithmetic modulus `q`:
additive shares of `r ∈ [0, 2 ^ k)` in `ZMod q` together with additive `ZMod 2`-shares of each
bit `r_j` (`j : Fin k`). -/
@[ext] structure EdaBit (q k m : ℕ) where
  /-- Party `i`'s additive share of `r = ∑ j, r_j * 2^j` in `ZMod q`. -/
  arithShares : Fin m → ZMod q
  /-- Party `i`'s additive `ZMod 2`-share of the `j`-th bit `r_j`. -/
  bitShares : Fin k → Fin m → ZMod 2
  deriving DecidableEq, Inhabited

namespace EdaBit

/-- Reconstructed arithmetic secret `∑ i, e.arithShares i : ZMod q`. -/
@[expose] def arithSecret {q k m : ℕ} (e : EdaBit q k m) : ZMod q :=
  ∑ i : Fin m, e.arithShares i

/-- Reconstructed `k`-bit string of `e`. -/
@[expose] def bits {q k m : ℕ} (e : EdaBit q k m) : BitString k :=
  fun j => bitEquiv (∑ i : Fin m, e.bitShares j i)

/-- Consistency invariant: `e.arithSecret = bitsToZMod q e.bits`. -/
@[expose] def Consistent {q k m : ℕ} (e : EdaBit q k m) : Prop :=
  e.arithSecret = bitsToZMod q e.bits

end EdaBit

/-- Ideal correlated `edaBit` sampler: draws uniform `r : BitString k`, then independent uniform
additive `m`-party shares of `bitsToZMod q r` in `ZMod q` and of each `r j` in `ZMod 2`. -/
@[expose] noncomputable def sampleEdaBit (q k m : ℕ) [NeZero q] : ProbComp (EdaBit q k m) := do
  let r ← ProbComp.uniform (BitString k)
  let arith ← ProbComp.sampleAdditiveShares m (bitsToZMod q r)
  let bits ← OracleComp.pi (fun j : Fin k =>
    ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j)))
  return ⟨arith, bits⟩

/-- Evaluation of `sampleEdaBit q k m` as uniform sampling of `r : BitString k` followed by
independent arithmetic and bitwise Boolean additive shares. -/
theorem eval_sampleEdaBit (q k m : ℕ) [NeZero q] :
    ProbComp.eval (sampleEdaBit q k m) =
      (PMF.uniformOfFintype (BitString k)).bind fun r =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (bitsToZMod q r))).bind fun arith =>
          (ProbComp.eval (OracleComp.pi fun j : Fin k =>
              ProbComp.sampleAdditiveShares m (bitEquiv.symm (r j)))).bind fun bits =>
            PMF.pure (⟨arith, bits⟩ : EdaBit q k m) := by
  simp only [sampleEdaBit, pmf_norm, ProbComp.eval_uniform]

/-- Every `e` in the support of `sampleEdaBit q k m` satisfies `e.Consistent`. -/
theorem consistent_of_mem_support_sampleEdaBit {q k m : ℕ} [NeZero m] [NeZero q]
    {e : EdaBit q k m} (he : e ∈ (ProbComp.eval (sampleEdaBit q k m)).support) :
    e.Consistent := by
  supp_cases he [sampleEdaBit] with ⟨r, arith, harith, bitSh, hbitSh, rfl⟩
  rw [EdaBit.Consistent, EdaBit.arithSecret, ProbComp.sum_sampleAdditiveShares _ harith]
  congr 1
  ext j
  simp only [EdaBit.bits,
    ProbComp.sum_sampleAdditiveShares _ ((ProbComp.mem_support_pi_iff _ _).mp hbitSh j),
    RingEquiv.apply_symm_apply]

/-- For every proper coalition `I ≠ Finset.univ`, the shared bit string `e.bits` and the corrupted
parties' `edaBit` shares `(I.restrict e.arithShares, fun j => I.restrict (e.bitShares j))` are
jointly uniformly distributed on `BitString k × (I → ZMod q) × (Fin k → I → ZMod 2)`, proving exact
secret independence. -/
theorem eval_bits_restrict_sampleEdaBit {q k m : ℕ} [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) :
    (ProbComp.eval (sampleEdaBit q k m)).map (fun e =>
        (e.bits, I.restrict e.arithShares, fun j => I.restrict (e.bitShares j))) =
      PMF.uniformOfFintype (BitString k × ((i : I) → ZMod q) × (Fin k → (i : I) → ZMod 2)) := by
  have : NeZero m := ⟨fun hm => hI (Finset.eq_univ_iff_forall.mpr fun j => (hm ▸ j).elim0)⟩
  simp only [sampleEdaBit, pmf_norm, ProbComp.eval_uniform]
  refine bind_decode_prod_uniform
    (fun r _ _ bitSh hbitSh => funext fun j => by
      simp only [EdaBit.bits,
        ProbComp.sum_sampleAdditiveShares _ ((ProbComp.mem_support_pi_iff _ _).mp hbitSh j),
        RingEquiv.apply_symm_apply])
    (fun _ => ProbComp.eval_restrict_sampleAdditiveShares I hI _)
    (fun _ => ?_)
  rw [← ProbComp.eval_pi_map,
    ProbComp.eval_pi_congr (q := fun _ => ProbComp.uniform (I → ZMod 2)) fun _ => by
      rw [ProbComp.eval_map, ProbComp.eval_restrict_sampleAdditiveShares I hI,
        ProbComp.eval_uniform],
    ProbComp.eval_pi]
  simp only [ProbComp.eval_uniform, Cslib.Probability.PMF.pi_uniformOfFintype]

/-- For every proper coalition `I ≠ Finset.univ`, the corrupted parties' `edaBit` shares
`(I.restrict e.arithShares, fun j => I.restrict (e.bitShares j))` are marginally uniformly
distributed on `(I → ZMod q) × (Fin k → I → ZMod 2)`. Corollary of
`eval_bits_restrict_sampleEdaBit`. -/
theorem eval_restrict_sampleEdaBit {q k m : ℕ} [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) :
    (ProbComp.eval (sampleEdaBit q k m)).map (fun e =>
        (I.restrict e.arithShares, fun j => I.restrict (e.bitShares j))) =
      PMF.uniformOfFintype (((i : I) → ZMod q) × (Fin k → (i : I) → ZMod 2)) := by
  simpa only [PMF.map_comp, Function.comp_def,
    Cslib.Probability.PMF.uniformOfFintype_prod_map_snd] using
    congrArg (·.map Prod.snd) (eval_bits_restrict_sampleEdaBit (q := q) (k := k) I hI)

/-- Masked `A2B` bit-string reconstruction from public `c : ZMod q` and `edaBit` bits
`r : BitString k`, computing `(c - r) mod 2^k` as a `BitString k` (recovering `x mod 2^k` when
`c = x + r` without modular wrap, or unconditionally when `q = 2 ^ k`). -/
@[expose] def a2bMasked {q k : ℕ} (c : ZMod q) (r : BitString k) : BitString k :=
  (equivFin k).symm ⟨(c.val + (2 ^ k - (equivFin k r : ℕ))) % 2 ^ k,
    Nat.mod_lt _ (pow_pos (by decide) k)⟩

/-- Exact `ZMod (2 ^ k)` recovery for `a2bMasked`: if `c = (x : ZMod q) + bitsToZMod q r`
without modular wrap (`x + equivFin k r < q`, e.g. `x, r < 2 ^ (k - 1)` and `2 ^ k ≤ q`), then
`a2bMasked c r` represents `x` modulo `2 ^ k`. -/
theorem a2bMasked_add_zmod_pow_two {q k : ℕ} {x : ℕ} (r : BitString k)
    (hxq : x + (equivFin k r : ℕ) < q) :
    ((equivFin k (a2bMasked ((x : ZMod q) + bitsToZMod q r) r) : ℕ) : ZMod (2 ^ k)) =
      (x : ZMod (2 ^ k)) := by
  have hval : (((x : ZMod q) + bitsToZMod q r : ZMod q).val) = x + (equivFin k r : ℕ) := by
    rw [bitsToZMod, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hxq]
  rw [a2bMasked, Equiv.apply_symm_apply, Fin.val_mk, hval, Nat.add_assoc,
    Nat.add_sub_of_le (equivFin k r).isLt.le, Nat.add_mod_right, ZMod.natCast_mod]

/-- Unconditional `ZMod (2 ^ k)` recovery for `a2bMasked` when `q = 2 ^ k` (including inputs where
`x + r ≥ 2 ^ k`). -/
theorem a2bMasked_add_pow_two {k : ℕ} (x : ZMod (2 ^ k)) (r : BitString k) :
    ((equivFin k (a2bMasked (x + bitsToZMod (2 ^ k) r) r) : ℕ) : ZMod (2 ^ k)) = x := by
  simp only [a2bMasked, Equiv.apply_symm_apply, Fin.val_mk, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_zmod_val, Nat.cast_sub (equivFin k r).isLt.le, ZMod.natCast_self, zero_sub,
    bitsToZMod]
  ring

/-- Exact integer `ZMod q` subtraction identity with wrap-around carry bit (`x, r < q`):
`(((x : ZMod q) - bitsToZMod q r).val : ℤ) + (equivFin k r : ℤ) -
  (if x < equivFin k r then (q : ℤ) else 0) = (x : ℤ)`. -/
theorem val_sub_bitsToZMod_wrap_int {q k : ℕ} {x : ℕ} (r : BitString k)
    (hxq : x < q) (hrq : (equivFin k r : ℕ) < q) :
    (((x : ZMod q) - bitsToZMod q r).val : ℤ) + (equivFin k r : ℕ) -
      (if x < (equivFin k r : ℕ) then (q : ℤ) else 0) = x := by
  by_cases hxr : x < (equivFin k r : ℕ)
  · have hsub : (x : ZMod q) - bitsToZMod q r = ((x + q - (equivFin k r : ℕ) : ℕ) : ZMod q) := by
      rw [bitsToZMod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ite_eq_left hxr]
    omega
  · have hsub : (x : ZMod q) - bitsToZMod q r = ((x - (equivFin k r : ℕ) : ℕ) : ZMod q) := by
      rw [bitsToZMod, Nat.cast_sub (by omega)]
    rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ite_eq_right hxr]
    omega

/-- Exact integer `ZMod q` addition identity with wrap-around carry bit (`x, r < q`):
for `c = (x : ZMod q) + bitsToZMod q r`, `c.val < equivFin k r` detects wrap modulo `q` and
`(c.val : ℤ) + (if c.val < equivFin k r then (q : ℤ) else 0) - equivFin k r = x`. -/
theorem val_add_bitsToZMod_wrap_int {q k : ℕ} {x : ℕ} (r : BitString k)
    (hxq : x < q) (hrq : (equivFin k r : ℕ) < q) :
    let c : ZMod q := (x : ZMod q) + bitsToZMod q r
    (c.val : ℤ) + (if c.val < (equivFin k r : ℕ) then (q : ℤ) else 0) -
      (equivFin k r : ℕ) = x := by
  intro c
  have hval : c.val = (x + (equivFin k r : ℕ)) % q := by
    rw [show c = ((x + (equivFin k r : ℕ) : ℕ) : ZMod q) by simp [c, bitsToZMod], ZMod.val_natCast]
  by_cases hwrap : x + (equivFin k r : ℕ) < q
  · rw [Nat.mod_eq_of_lt hwrap] at hval
    rw [ite_eq_right (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    rw [ite_eq_left (by omega)]
    omega

private def bitsToZModPowTwoEquiv (k : ℕ) (x : ZMod (2 ^ k)) : BitString k ≃ ZMod (2 ^ k) where
  toFun r := x + bitsToZMod (2 ^ k) r
  invFun y := (equivFin k).symm ⟨(y - x).val, ZMod.val_lt (y - x)⟩
  left_inv r := by
    have hlt : (equivFin k r : ℕ) < 2 ^ k := (equivFin k r).isLt
    have hsub : (x + bitsToZMod (2 ^ k) r - x).val = (equivFin k r : ℕ) := by
      rw [add_sub_cancel_left, bitsToZMod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    apply (equivFin k).injective
    ext
    simp only [Equiv.apply_symm_apply, Fin.val_mk]
    exact hsub
  right_inv y := by
    simp only [bitsToZMod, Equiv.apply_symm_apply, Fin.val_mk, ZMod.natCast_val, ZMod.cast_id',
      id_eq, add_sub_cancel]

/-- **Exact Ring Privacy of `c = x + r` over `ZMod (2 ^ k)`:** for any fixed `x : ZMod (2 ^ k)`,
masking `x` with a uniform `k`-bit `edaBit` produces the exact uniform distribution on
`ZMod (2 ^ k)`. -/
theorem eval_map_add_bitsToZMod_pow_two (k : ℕ) (x : ZMod (2 ^ k)) :
    (PMF.uniformOfFintype (BitString k)).map (fun r => x + bitsToZMod (2 ^ k) r) =
      PMF.uniformOfFintype (ZMod (2 ^ k)) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv (bitsToZModPowTwoEquiv k x)

/-- **Statistical Flooding Privacy of `c = x + r` over `ZMod q`:** masking any secret `x : ℕ`
with a uniform `(k + s)`-bit `edaBit` shifts the distribution of `c = x + r : ZMod q` from
`0 + r` by statistical distance at most `x / 2 ^ (k + s)`. -/
theorem dist_add_bitsToZMod_le {q k s x : ℕ} [NeZero q] :
    dist
        ((PMF.uniformOfFintype (BitString (k + s))).map
          (fun r => (x : ZMod q) + bitsToZMod q r))
        ((PMF.uniformOfFintype (BitString (k + s))).map (fun r => bitsToZMod q r)) ≤
      (x : ℝ) / (2 ^ (k + s) : ℝ) := by
  have h1 : (PMF.uniformOfFintype (BitString (k + s))).map
        (fun r => (x : ZMod q) + bitsToZMod q r) =
      (PMF.uniformOfFintype (Fin (2 ^ (k + s)))).map fun m => ((m.val + x : ℕ) : ZMod q) := by
    relabel_uniform (equivFin (k + s)) with r
    simp [bitsToZMod, add_comm]
  have h2 : (PMF.uniformOfFintype (BitString (k + s))).map (fun r => bitsToZMod q r) =
      (PMF.uniformOfFintype (Fin (2 ^ (k + s)))).map fun m => (m.val : ZMod q) := by
    relabel_uniform (equivFin (k + s))
  rw [h1, h2]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    Cslib.Probability.PMF.dist_uniformOfFintype_fin_map_add_le (2 ^ (k + s)) x
      (fun n => (n : ZMod q))

/-- Corollary: under `(k + s)`-bit `edaBit` masking (`x < 2 ^ k`), the statistical distance is
strictly less than `2 ^ (-s)`. -/
theorem dist_add_bitsToZMod_lt_inv_pow {q k s x : ℕ} [NeZero q] (hx : x < 2 ^ k) :
    dist
        ((PMF.uniformOfFintype (BitString (k + s))).map
          (fun r => (x : ZMod q) + bitsToZMod q r))
        ((PMF.uniformOfFintype (BitString (k + s))).map (fun r => bitsToZMod q r)) <
      ((2 ^ s : ℕ) : ℝ)⁻¹ := by
  refine (dist_add_bitsToZMod_le (q := q) (k := k) (s := s) (x := x)).trans_lt ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, div_lt_iff₀ (by positivity), mul_comm, mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]
  exact_mod_cast hx

end Cslib.Crypto.Protocols.MPC
