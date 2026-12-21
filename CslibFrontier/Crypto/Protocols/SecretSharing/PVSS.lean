/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Probability.PMF
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval

/-!
# Interactive algebraic lemmas for Schoenmakers' PVSS construction

This module formalizes interactive algebraic distribution and reconstruction lemmas for the
`(t + 1)`-out-of-`n` publicly verifiable secret sharing construction of Berry Schoenmakers, *A
Simple Publicly Verifiable Secret Sharing Scheme and Its Application to Electronic Voting*
(CRYPTO 1999), written additively in an arbitrary prime-order `ZMod q`-module `G` with two
generators `g, h : G`. It does not establish that the construction is a publicly verifiable secret
sharing scheme: the verification steps are interactive Chaum–Pedersen proofs, and soundness and
reconstruction take the accepted proofs (as rewinding forks) as inputs.

In Schoenmakers' protocol over a group of prime order `q`:
* **Key setup**: each party `i` holds a nonzero secret key `sk i : ZMod q` and publishes
  `pk i = sk i • h`.
* **Distribution**: to share `secret : ZMod q` with tail coefficients
  `r : Shamir.Randomness setup.shamir`, the dealer forms the degree-`≤ t` polynomial
  `a = polyVec setup.shamir r secret`, publishes coefficient commitments `C j = a j • g` and
  encrypted shares `Y i = share i • pk i`, and proves via Chaum–Pedersen
  (`SigmaProtocol.chaumPedersen ι setup.g`) that `(pk i, ∑ j, (α i)^j • C j, Y i)` shares
  discrete logarithm `share i` base `g` and `pk i`.
* **Reconstruction**: each qualified party `i` decrypts `S i = (sk i)⁻¹ • Y i` and proves via
  Chaum–Pedersen (`SigmaProtocol.chaumPedersen ι setup.h`) that `(S i, pk i, Y i)` shares
  discrete logarithm `sk i` base `h` and `S i`. Any `(t + 1)`-subset `s` combines
  `∑ i ∈ s, λ_i • S i = secret • h`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.PVSS.Setup`: PVSS setup parameters (`shamir`, `g`, `h`).
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.Dealing`: public dealer output (`commit`, `encShare`).
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.polyVec`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.evalPoly`: computable sharing polynomial
  coefficient vector and evaluation, matching `Shamir.share`.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.deal`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.evalCommit`: computable distribution and evaluation
  of coefficient commitments at each party's point.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.DleqTranscript`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.DleqFork`: Chaum–Pedersen transcript and rewinding
  fork containers.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.dleqCheck`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.dealCheck`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.decryptCheck`: computable Chaum–Pedersen DLEQ
  verifiers for distribution and decryption.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.decryptShare`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.lagrangeWeight`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.reconstructShares`: computable share decryption,
  Lagrange weights at `0`, and `(t + 1)`-subset reconstruction.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.PVSS.evalPoly_polyVec_eq_share`: computable `evalPoly`
  matches `Shamir.share`.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.deal_verifies`: honest distribution shares satisfy
  completeness of `SigmaProtocol.chaumPedersen ι setup.g`.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.extract_poly_of_dleq`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.extract_poly_unique_of_ne_zero`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.encShare_eq_of_dleq`: from Chaum–Pedersen forks on
  an authorized set `s`, Vandermonde inversion extracts a unique degree-`≤ t` polynomial `a`
  explaining all commitments `C j = a j • g` and all verified encrypted shares
  `Y k = a(α k) • pk k`.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.decrypt_verifies`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.decShare_eq_of_dleq`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.sk_zero_degeneracy`: completeness, special-soundness
  extraction when `pk ≠ 0`, and explicit `sk = 0` degeneracy of share decryption.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.reconstruct_eq_secret_smul`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.reconstruct_verified_eq_secret_smul`: Lagrange
  reconstruction over any `(t + 1)`-subset recovers `secret • h`; given a polynomial `a` explaining
  the commitments and accepted distribution and decryption forks for the subset as proof inputs,
  it recovers `a 0 • h`, whatever the shares outside the subset.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.pvss_algebraic_hiding`: a coalition-share realization
  lemma: for a coalition of at most `t` parties, every secret has tail coefficients
  (`Shamir.interpCoeffs`) that realize any prescribed coalition shares, together with the
  matching share-commitment evaluations and encrypted shares at the coalition's points. Its
  observations omit the published coefficient commitments, which reveal `secret • g`.

## Scope

* No local copy of Schoenmakers (CRYPTO 1999) was checked for page, section, or theorem numbers;
  the formalization follows the standard additive two-generator formulation of the scheme.
* Verification uses the interactive three-move Chaum–Pedersen Sigma protocol
  (`SigmaProtocol.chaumPedersen`). `reconstruct_verified_eq_secret_smul` proves that interpolation
  yields `a 0 • h` given an explaining polynomial and accepted distribution and decryption forks as
  proof inputs.
* Open: independent generators `g` and `h` with unknown discrete-logarithm relation (nothing here
  uses it), the parallel Fiat–Shamir non-interactive proofs that make the scheme publicly
  verifiable, and computational (DDH-based) privacy of the published transcript (the encrypted
  shares `Y i` and the commitments, including `C 0 = secret • g`).
* `h = g` is allowed by `Setup` only as an algebraic boundary case: then `deal` discloses
  `commit 0 = secret • g`, which is the reconstructed value `secret • h`.
* The privacy statements concern the raw coalition shares (and their images at the coalition's
  points), not the published transcript.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.PVSS

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open Finset

/-- Setup parameters for Schoenmakers `(t + 1)`-out-of-`n` PVSS in a prime-order `ZMod q`-module
`G`, consisting of Shamir sharing parameters and generators `g` (commitments) and `h` (public keys
and reconstructed secret `secret • h`). The construction needs `g` and `h` with unknown
discrete-logarithm relation; `h = g` is admitted only as an algebraic boundary case, in which the
published `commit 0 = secret • g` already equals the reconstructed value `secret • h`. -/
structure Setup (q : ℕ) (Party G : Type*)
    [Fintype Party] [AddCommMonoid G] [Module (ZMod q) G] where
  /-- Underlying Shamir `(t + 1)`-out-of-`n` sharing parameters over `ZMod q`. -/
  shamir : Shamir.Params (ZMod q) Party
  /-- Generator used for coefficient commitments `C j = a j • g`. -/
  g : G
  /-- Generator used for party public keys `pk i = sk i • h` and reconstructed value. -/
  h : G

/-- Public dealer output before attaching DLEQ transcripts: coefficient commitments `C j` and
encrypted shares `Y i`. -/
structure Dealing {q : ℕ} {Party G : Type*}
    [Fintype Party] [AddCommMonoid G] [Module (ZMod q) G]
    (setup : Setup q Party G) where
  /-- Commitments `C j = a j • g` to the sharing polynomial coefficients `j : Fin (t + 1)`. -/
  commit : Fin (setup.shamir.threshold + 1) → G
  /-- Encrypted shares `Y i = share i • pk i` under each party's public key. -/
  encShare : Party → G

/-- Transcript `(commit, challenge, response)` of a three-move Chaum–Pedersen proof. -/
structure DleqTranscript (G C : Type*) (q : ℕ) where
  /-- Prover's first-round commitment pair `(t₁, t₂)`. -/
  commit : G × G
  /-- Verifier challenge. -/
  challenge : C
  /-- Prover response in `ZMod q`. -/
  response : ZMod q

/-- Two accepting-candidate Chaum–Pedersen transcripts sharing first-round commitment `commit` and
having distinct challenges `challenge₁ ≠ challenge₂`. -/
structure DleqFork (G C : Type*) (q : ℕ) where
  /-- Shared first-round commitment pair `(t₁, t₂)`. -/
  commit : G × G
  /-- First verifier challenge. -/
  challenge₁ : C
  /-- First prover response. -/
  response₁ : ZMod q
  /-- Second verifier challenge, distinct from `challenge₁`. -/
  challenge₂ : C
  /-- Second prover response. -/
  response₂ : ZMod q
  /-- Challenge distinctness required for special soundness. -/
  challenges_ne : challenge₁ ≠ challenge₂

section Computable

variable {q : ℕ} {Party G : Type*} [Fintype Party] [AddCommMonoid G] [Module (ZMod q) G]

/-- Coefficient vector `(a₀, a₁, ..., a_t)` of the sharing polynomial with constant term `secret`
and tail coefficients `r : Shamir.Randomness shamir`. -/
@[expose]
def polyVec [Fact q.Prime] (shamir : Shamir.Params (ZMod q) Party)
    (r : Shamir.Randomness shamir) (secret : ZMod q) :
    Fin (shamir.threshold + 1) → ZMod q :=
  Fin.cases secret r

/-- Computable evaluation `∑ j, a j * (shamir.point i)^j` of a degree-`≤ t` coefficient vector
at party `i`'s Shamir point. -/
@[expose]
def evalPoly (shamir : Shamir.Params (ZMod q) Party)
    (a : Fin (shamir.threshold + 1) → ZMod q) (i : Party) : ZMod q :=
  ∑ j : Fin (shamir.threshold + 1), a j * shamir.point i ^ j.val

/-- Dealer commitments `C j = a j • setup.g` for `j : Fin (t + 1)`. -/
@[expose]
def dealCommit (setup : Setup q Party G)
    (a : Fin (setup.shamir.threshold + 1) → ZMod q) : Fin (setup.shamir.threshold + 1) → G :=
  fun j => a j • setup.g

/-- Publicly computable commitment `∑ j, (shamir.point i)^j • C j` to party `i`'s share. -/
@[expose]
def evalCommit (setup : Setup q Party G)
    (commit : Fin (setup.shamir.threshold + 1) → G) (i : Party) : G :=
  ∑ j : Fin (setup.shamir.threshold + 1), setup.shamir.point i ^ j.val • commit j

/-- Dealer encrypted shares `Y i = evalPoly setup.shamir a i • pk i`. -/
@[expose]
def dealEncShares (setup : Setup q Party G) (pk : Party → G)
    (a : Fin (setup.shamir.threshold + 1) → ZMod q) : Party → G :=
  fun i => evalPoly setup.shamir a i • pk i

/-- Computable Schoenmakers PVSS dealing for secret `secret` and tail randomness `r`. -/
@[expose]
def deal [Fact q.Prime] (setup : Setup q Party G) (pk : Party → G)
    (r : Shamir.Randomness setup.shamir) (secret : ZMod q) : Dealing setup where
  commit := dealCommit setup (polyVec setup.shamir r secret)
  encShare := dealEncShares setup pk (polyVec setup.shamir r secret)

/-- Chaum–Pedersen DLEQ statement `(pk i, evalCommit setup d.commit i, d.encShare i)` for
distribution verification at party `i` (base `setup.g`, witness `share i`). -/
@[expose]
def dealStatement (setup : Setup q Party G) (pk : Party → G) (d : Dealing setup)
    (i : Party) : G × G × G :=
  (pk i, evalCommit setup d.commit i, d.encShare i)

/-- Chaum–Pedersen DLEQ statement `(decShare, pk, encShare)` for decryption verification
(base `setup.h`, witness `sk`). -/
@[expose]
def decryptStatement (pk encShare decShare : G) : G × G × G :=
  (decShare, pk, encShare)

/-- Party decryption map `S_i = sk⁻¹ • Y_i`. -/
@[expose]
def decryptShare (sk : ZMod q) (encShare : G) : G :=
  sk⁻¹ • encShare

/-- Generic linear combination `∑ i ∈ s, weights i • shares i`. -/
@[expose]
def reconstructSharesWith (weights : Party → ZMod q) (s : Finset Party)
    (shares : Party → G) : G :=
  ∑ i ∈ s, weights i • shares i

/-- Evaluating committed coefficients `dealCommit setup a` at party `i` yields
`evalPoly setup.shamir a i • setup.g`. -/
theorem evalCommit_dealCommit (setup : Setup q Party G)
    (a : Fin (setup.shamir.threshold + 1) → ZMod q) (i : Party) :
    evalCommit setup (dealCommit setup a) i = evalPoly setup.shamir a i • setup.g := by
  simp only [evalCommit, dealCommit, evalPoly, Finset.sum_smul, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- Honest distribution satisfies the Chaum–Pedersen DLEQ relation with base `setup.g` for
every party `i`, with witness `evalPoly setup.shamir (polyVec setup.shamir r secret) i`. -/
theorem deal_dleq_relation [Fact q.Prime] (setup : Setup q Party G) (pk : Party → G)
    (r : Shamir.Randomness setup.shamir) (secret : ZMod q) (i : Party) :
    evalPoly setup.shamir (polyVec setup.shamir r secret) i • setup.g =
        evalCommit setup (deal setup pk r secret).commit i ∧
      evalPoly setup.shamir (polyVec setup.shamir r secret) i • pk i =
        (deal setup pk r secret).encShare i := by
  simp [deal, evalCommit_dealCommit, dealEncShares]

end Computable

section Verifiers

variable {q : ℕ} {Party G C : Type} [Fintype Party] [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] (ι : C ↪ ZMod q)

/-- Computable Chaum–Pedersen verifier equation for transcript `tr` on base `base` and statement
`stmt = (u, v, w)`, checking `z • base = t₁ + ι c • v ∧ z • u = t₂ + ι c • w`. -/
@[expose]
def dleqCheck (base : G) (stmt : G × G × G) (tr : DleqTranscript G C q) : Bool :=
  match stmt, tr.commit with
  | (u, v, w), (t₁, t₂) =>
      decide (tr.response • base = t₁ + ι tr.challenge • v ∧
        tr.response • u = t₂ + ι tr.challenge • w)

/-- Computable distribution DLEQ verifier at party `i`. -/
@[expose]
def dealCheck (setup : Setup q Party G) (pk : Party → G) (d : Dealing setup)
    (i : Party) (tr : DleqTranscript G C q) : Bool :=
  dleqCheck ι setup.g (dealStatement setup pk d i) tr

/-- Computable decryption DLEQ verifier for statement `(decShare, pk, encShare)`. -/
@[expose]
def decryptCheck (setup : Setup q Party G) (pk encShare decShare : G)
    (tr : DleqTranscript G C q) : Bool :=
  dleqCheck ι setup.h (decryptStatement pk encShare decShare) tr

/-- Equivalence between computable `dleqCheck` and
`(SigmaProtocol.chaumPedersen ι base).Accepts`. -/
theorem dleqCheck_eq_accepts [NeZero q] (base : G) (stmt : G × G × G)
    (tr : DleqTranscript G C q) :
    dleqCheck ι base stmt tr = true ↔
      (chaumPedersen ι base).Accepts stmt tr.commit tr.challenge tr.response := by
  rcases stmt with ⟨u, v, w⟩
  rcases tr with ⟨⟨t₁, t₂⟩, c, z⟩
  simp only [dleqCheck, decide_eq_true_eq, chaumPedersen_accepts_iff]

/-- Equivalence between computable `dealCheck` and
`(SigmaProtocol.chaumPedersen ι setup.g).Accepts`. -/
theorem dealCheck_eq_accepts [NeZero q] (setup : Setup q Party G) (pk : Party → G)
    (d : Dealing setup) (i : Party) (tr : DleqTranscript G C q) :
    dealCheck ι setup pk d i tr = true ↔
      (chaumPedersen ι setup.g).Accepts
        (dealStatement setup pk d i) tr.commit tr.challenge tr.response :=
  dleqCheck_eq_accepts ι setup.g (dealStatement setup pk d i) tr

/-- Equivalence between computable `decryptCheck` and
`(SigmaProtocol.chaumPedersen ι setup.h).Accepts`. -/
theorem decryptCheck_eq_accepts [NeZero q] (setup : Setup q Party G)
    (pk encShare decShare : G) (tr : DleqTranscript G C q) :
    decryptCheck ι setup pk encShare decShare tr = true ↔
      (chaumPedersen ι setup.h).Accepts
        (decryptStatement pk encShare decShare) tr.commit tr.challenge tr.response :=
  dleqCheck_eq_accepts ι setup.h (decryptStatement pk encShare decShare) tr

/-- Prop-level validity of a rewinding fork for Chaum–Pedersen with base `base` and statement
`stmt`. -/
@[expose]
def DleqFork.AcceptsOn [NeZero q] (base : G) (stmt : G × G × G)
    (fork : DleqFork G C q) : Prop :=
  (chaumPedersen ι base).Accepts stmt fork.commit fork.challenge₁ fork.response₁ ∧
    (chaumPedersen ι base).Accepts stmt fork.commit fork.challenge₂ fork.response₂

/-- **Distribution DLEQ completeness**: every transcript emitted by the honest Chaum–Pedersen
prover for witness `evalPoly setup.shamir (polyVec setup.shamir r secret) i` is accepted by
`SigmaProtocol.chaumPedersen ι setup.g` on `dealStatement setup pk (deal setup pk r secret) i`. -/
theorem deal_verifies [Fact q.Prime] (setup : Setup q Party G) (pk : Party → G)
    (r : Shamir.Randomness setup.shamir) (secret : ZMod q) (i : Party) (c : C)
    {tz : (G × G) × ZMod q}
    (htz : tz ∈ ((chaumPedersen ι setup.g).transcript
      (evalPoly setup.shamir (polyVec setup.shamir r secret) i)
      (dealStatement setup pk (deal setup pk r secret) i) c).support) :
    (chaumPedersen ι setup.g).Accepts
      (dealStatement setup pk (deal setup pk r secret) i) tz.fst c tz.snd := by
  let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
  exact chaumPedersen_complete _ _ (deal_dleq_relation setup pk r secret i) c tz htz

/-- **Decryption DLEQ completeness**: when `sk ≠ 0` and `pk = sk • setup.h`, every transcript
emitted by the honest Chaum–Pedersen prover for witness `sk` is accepted by
`SigmaProtocol.chaumPedersen ι setup.h` on `(decryptShare sk encShare, pk, encShare)`. -/
theorem decrypt_verifies [Fact q.Prime] (setup : Setup q Party G) {sk : ZMod q} (hsk : sk ≠ 0)
    (pk encShare : G) (hpk : pk = sk • setup.h) (c : C)
    {tz : (G × G) × ZMod q}
    (htz : tz ∈ ((chaumPedersen ι setup.h).transcript sk
      (decryptStatement pk encShare (decryptShare sk encShare)) c).support) :
    (chaumPedersen ι setup.h).Accepts
      (decryptStatement pk encShare (decryptShare sk encShare)) tz.fst c tz.snd := by
  let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
  exact chaumPedersen_complete _ _
    ⟨hpk.symm, by simp [decryptStatement, decryptShare, smul_smul, mul_inv_cancel₀ hsk]⟩ c tz htz

end Verifiers

section FieldResults

variable {q : ℕ} [Fact q.Prime] {Party G : Type*} [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Computable Lagrange interpolation weight at `0` for party `i` inside subset `s`:
`∏ j ∈ s.erase i, (-shamir.point j) / (shamir.point i - shamir.point j)`. -/
@[expose]
def lagrangeWeight (shamir : Shamir.Params (ZMod q) Party) (s : Finset Party)
    (i : Party) : ZMod q :=
  ∏ j ∈ s.erase i, (-shamir.point j) / (shamir.point i - shamir.point j)

/-- Computable `(t + 1)`-subset PVSS reconstruction summing `lagrangeWeight setup.shamir s i • S i`
over `i ∈ s`. -/
@[expose]
def reconstructShares (setup : Setup q Party G) (s : Finset Party) (S : Party → G) : G :=
  reconstructSharesWith (lagrangeWeight setup.shamir s) s S

omit [DecidableEq Party] in
/-- Bridge from computable `polyVec` / `evalPoly` to `Shamir.share`. -/
theorem evalPoly_polyVec_eq_share (shamir : Shamir.Params (ZMod q) Party)
    (r : Shamir.Randomness shamir) (secret : ZMod q) (i : Party) :
    evalPoly shamir (polyVec shamir r secret) i = Shamir.share shamir r secret i := by
  simp only [evalPoly, polyVec, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.val_zero,
    Fin.val_succ, pow_zero, mul_one, pow_succ', Shamir.share, Shamir.Polynomial.sharingPolynomial,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Shamir.Polynomial.eval_tailPolynomial, Finset.mul_sum]
  exact congrArg (secret + ·) (Finset.sum_congr rfl fun _ _ => by ring)

private lemma lagrangeWeight_eq_subtype (shamir : Shamir.Params (ZMod q) Party)
    (s : Finset Party) (i : s) :
    lagrangeWeight shamir s i.val =
      Shamir.Polynomial.lagrangeWeightAtZero (fun x : s => shamir.point x.val) i := by
  rw [Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis, Lagrange.eval_basis, lagrangeWeight,
    ← show (Finset.univ.erase i).image Subtype.val = s.erase i.val from
      Finset.ext fun _ => by simp,
    Finset.prod_image fun _ _ _ _ h => Subtype.ext h]
  simp only [zero_sub]

/-- **Honest-subset PVSS reconstruction**: for any authorized subset `s` (`t + 1 ≤ s.card`),
if `S i = evalPoly setup.shamir (polyVec setup.shamir r secret) i • setup.h` for every `i ∈ s`,
then `reconstructShares setup s S = secret • setup.h`, regardless of arbitrary/malformed values of
`S` outside `s`. -/
theorem reconstruct_eq_secret_smul (setup : Setup q Party G)
    (r : Shamir.Randomness setup.shamir) (secret : ZMod q) {s : Finset Party}
    (hs : Shamir.authorized setup.shamir s) {S : Party → G}
    (hS : ∀ i ∈ s, S i = evalPoly setup.shamir (polyVec setup.shamir r secret) i • setup.h) :
    reconstructShares setup s S = secret • setup.h := by
  rw [reconstructShares, reconstructSharesWith, ← Finset.sum_coe_sort s]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Shamir.sum_lagrangeWeightAtZero_smul_share_smul setup.shamir r secret hs setup.h)
  rw [lagrangeWeight_eq_subtype, hS i.val i.property, evalPoly_polyVec_eq_share]

omit [DecidableEq Party] in
/-- **`sk = 0` degeneracy**: when a party sets `sk = 0`, its public key collapses to `0`, every
encrypted share collapses to `0`, `decryptShare 0 0 = 0`, and the Chaum–Pedersen verifier
with base `setup.h` accepts ANY arbitrary `S_arb : G` for `decryptStatement 0 0 S_arb`. -/
theorem sk_zero_degeneracy {C : Type} {G₀ : Type} [AddCommGroup G₀] [Module (ZMod q) G₀]
    [DecidableEq G₀] {Party₀ : Type*} [Fintype Party₀]
    (ι : C ↪ ZMod q) (setup : Setup q Party₀ G₀) (share : ZMod q) (S_arb : G₀)
    (c : C) {tz : (G₀ × G₀) × ZMod q}
    (htz : tz ∈ ((chaumPedersen ι setup.h).transcript (0 : ZMod q)
      (decryptStatement ((0 : ZMod q) • setup.h) (share • ((0 : ZMod q) • setup.h)) S_arb)
      c).support) :
    (0 : ZMod q) • setup.h = 0 ∧
      share • ((0 : ZMod q) • setup.h) = 0 ∧
      decryptShare (0 : ZMod q) 0 = (0 : G₀) ∧
      (chaumPedersen ι setup.h).Accepts
        (decryptStatement ((0 : ZMod q) • setup.h) (share • ((0 : ZMod q) • setup.h)) S_arb)
        tz.fst c tz.snd := by
  let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
  exact ⟨zero_smul _ _, by simp, by simp [decryptShare],
    chaumPedersen_complete _ _ (by simp [decryptStatement]) c tz htz⟩

omit [DecidableEq Party] in
/-- **Coalition-share realization**: for any set `I` of at most `t` parties, any secret
`secret : ZMod q`, and any prescribed coalition share tuple `σ : I → ZMod q`, the tail coefficients
`r := Shamir.interpCoeffs setup.shamir I hI secret σ` reproduce `σ` on `I`, so the coalition's raw
shares, the share-commitment evaluations `evalCommit` at its points, and its encrypted shares are
realized for every candidate secret. The published coefficient commitments are not among these
observations (they reveal `secret • setup.g`), so this is not a privacy statement about the
transcript. -/
theorem pvss_algebraic_hiding (setup : Setup q Party G) (pk : Party → G) (I : Finset Party)
    (hI : I.card ≤ setup.shamir.threshold) (secret : ZMod q) (σ : I → ZMod q)
    (i : Party) (hi : i ∈ I) :
    evalPoly setup.shamir
        (polyVec setup.shamir (Shamir.interpCoeffs setup.shamir I hI secret σ) secret) i =
        σ ⟨i, hi⟩ ∧
      evalCommit setup
        (deal setup pk (Shamir.interpCoeffs setup.shamir I hI secret σ) secret).commit i =
        σ ⟨i, hi⟩ • setup.g ∧
      (deal setup pk (Shamir.interpCoeffs setup.shamir I hI secret σ) secret).encShare i =
        σ ⟨i, hi⟩ • pk i := by
  simp [deal, evalCommit_dealCommit, dealEncShares, evalPoly_polyVec_eq_share,
    Shamir.share_interpCoeffs setup.shamir I hI secret σ ⟨i, hi⟩]

end FieldResults

section Soundness

variable {q : ℕ} [Fact q.Prime] {Party G C : Type} [Fintype Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- From an accepting Chaum–Pedersen fork for `dealStatement setup pk d i`, extract the witness
`β` satisfying `β • setup.g = evalCommit setup d.commit i ∧ β • pk i = d.encShare i`. -/
theorem deal_fork_witness [DecidableEq G] (ι : C ↪ ZMod q) (setup : Setup q Party G)
    (pk : Party → G) (d : Dealing setup) (i : Party) (fork : DleqFork G C q)
    (hfork : DleqFork.AcceptsOn ι setup.g (dealStatement setup pk d i) fork) :
    ∃ β : ZMod q, β • setup.g = evalCommit setup d.commit i ∧ β • pk i = d.encShare i := by
  let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
  exact ⟨_, chaumPedersen_specialSoundness (dealStatement setup pk d i) fork.commit
    fork.challenge₁ fork.response₁ fork.challenge₂ fork.response₂
    fork.challenges_ne hfork.1 hfork.2⟩

/-- Any party `k : Party` with a valid distribution DLEQ fork on `dealStatement setup pk d k`
when `d.commit j = a j • setup.g` and `setup.g ≠ 0` has encrypted share
`d.encShare k = evalPoly setup.shamir a k • pk k`. -/
theorem encShare_eq_of_dleq [DecidableEq G] (ι : C ↪ ZMod q) (setup : Setup q Party G)
    (hg : setup.g ≠ 0) (pk : Party → G) (d : Dealing setup)
    (a : Fin (setup.shamir.threshold + 1) → ZMod q) (ha : ∀ j, d.commit j = a j • setup.g)
    (k : Party) (fork : DleqFork G C q)
    (hfork : DleqFork.AcceptsOn ι setup.g (dealStatement setup pk d k) fork) :
    d.encShare k = evalPoly setup.shamir a k • pk k := by
  obtain ⟨β, hβg, hβpk⟩ := deal_fork_witness ι setup pk d k fork hfork
  rw [← hβpk, smul_left_injective (ZMod q) hg
    (hβg.trans ((funext ha : d.commit = dealCommit setup a) ▸ evalCommit_dealCommit setup a k))]

/-- **Public distribution soundness (`extract_poly_of_dleq`)**: given valid Chaum–Pedersen forks
for `dealStatement setup pk d i` across any authorized set `s` (`t + 1 ≤ s.card`), Vandermonde
inversion over `s` yields a degree-`≤ t` coefficient vector `a : Fin (t + 1) → ZMod q` such that
`d.commit j = a j • setup.g` for every `j`. Whenever `setup.g ≠ 0`, every party `i ∈ s`
additionally has `d.encShare i = evalPoly setup.shamir a i • pk i`. -/
theorem extract_poly_of_dleq [DecidableEq G] (ι : C ↪ ZMod q) (setup : Setup q Party G)
    (pk : Party → G) (d : Dealing setup) {s : Finset Party} (hs : Shamir.authorized setup.shamir s)
    (forks : s → DleqFork G C q)
    (hforks : ∀ i : s, DleqFork.AcceptsOn ι setup.g (dealStatement setup pk d i.val) (forks i)) :
    ∃ a : Fin (setup.shamir.threshold + 1) → ZMod q,
      (∀ j : Fin (setup.shamir.threshold + 1), d.commit j = a j • setup.g) ∧
      (setup.g ≠ 0 → ∀ i ∈ s, d.encShare i = evalPoly setup.shamir a i • pk i) := by
  classical
  obtain ⟨s₀, hs₀_sub, hs₀_card⟩ := Finset.exists_subset_card_eq hs
  choose β hβ using fun i : s =>
    (deal_fork_witness ι setup pk d i.val (forks i) (hforks i)).imp fun _ h => h.1
  let e : Fin (setup.shamir.threshold + 1) ≃ s₀ :=
    (Fintype.equivFinOfCardEq (by simp [hs₀_card])).symm
  let V := Matrix.vandermonde fun r => setup.shamir.point (e r).val
  have hV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ <| isUnit_iff_ne_zero.mpr <|
    Matrix.det_vandermonde_ne_zero_iff.mpr <|
      setup.shamir.point_injective.comp (Subtype.val_injective.comp e.injective)
  let a (j : Fin (setup.shamir.threshold + 1)) : ZMod q :=
    ∑ r, V⁻¹ j r * β ⟨(e r).val, hs₀_sub (e r).property⟩
  have ha (j) : d.commit j = a j • setup.g := by
    have hsum : ∑ c, ∑ r, V⁻¹ j r • V r c • d.commit c = a j • setup.g := by
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, Finset.sum_smul, ← smul_smul, a]
      refine Finset.sum_congr rfl fun r _ => congrArg (V⁻¹ j r • ·) ?_
      simpa only [V, Matrix.vandermonde_apply, evalCommit] using
        (hβ ⟨(e r).val, hs₀_sub (e r).property⟩).symm
    simpa [← mul_smul, ← Finset.sum_smul, ← Matrix.mul_apply, hV, Matrix.one_apply] using hsum
  exact ⟨a, ha, fun hg i hi =>
    encShare_eq_of_dleq ι setup hg pk d a ha i (forks ⟨i, hi⟩) (hforks ⟨i, hi⟩)⟩

/-- When `setup.g ≠ 0`, the extracted degree-`≤ t` polynomial explaining `d.commit` is unique. -/
theorem extract_poly_unique_of_ne_zero (setup : Setup q Party G) (hg : setup.g ≠ 0)
    (d : Dealing setup) {a a' : Fin (setup.shamir.threshold + 1) → ZMod q}
    (ha : ∀ j, d.commit j = a j • setup.g) (ha' : ∀ j, d.commit j = a' j • setup.g) :
    a = a' :=
  funext fun j => smul_left_injective (ZMod q) hg ((ha j).symm.trans (ha' j))

/-- **Decryption DLEQ soundness**: if `pk ≠ 0`, `encShare = β • pk`, and a Chaum–Pedersen fork
accepts `(decShare, pk, encShare)` under base `setup.h`, then `decShare = β • setup.h`. -/
theorem decShare_eq_of_dleq [DecidableEq G] (ι : C ↪ ZMod q) (setup : Setup q Party G)
    {pk : G} (hpk : pk ≠ 0) (β : ZMod q) (encShare decShare : G)
    (henc : encShare = β • pk) (fork : DleqFork G C q)
    (hfork : DleqFork.AcceptsOn ι setup.h (decryptStatement pk encShare decShare) fork) :
    decShare = β • setup.h := by
  let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
  obtain ⟨sk', hsk'h, hsk'S⟩ : ∃ sk' : ZMod q, sk' • setup.h = pk ∧ sk' • decShare = encShare :=
    ⟨_, chaumPedersen_specialSoundness (decryptStatement pk encShare decShare) fork.commit
      fork.challenge₁ fork.response₁ fork.challenge₂ fork.response₂
      fork.challenges_ne hfork.1 hfork.2⟩
  exact smul_right_injective G (fun h => hpk (by rw [← hsk'h, h, zero_smul])) <|
    show sk' • decShare = sk' • (β • setup.h) by
      rw [hsk'S, henc, ← hsk'h, smul_smul, smul_smul, mul_comm]

/-- **Reconstruction from accepted forks**: if `setup.g ≠ 0`, `a` explains the commitments
`d.commit j = a j • setup.g` (e.g. extracted by `extract_poly_of_dleq`), and every party `i` in
an authorized set `s` has `pk i ≠ 0` together with accepted distribution and decryption DLEQ forks
(taken as proof inputs), then `reconstructShares setup s S = a 0 • setup.h`, regardless of
arbitrary shares outside `s`. -/
theorem reconstruct_verified_eq_secret_smul [DecidableEq Party] [DecidableEq G]
    (ι : C ↪ ZMod q) (setup : Setup q Party G)
    (hg : setup.g ≠ 0) (pk : Party → G) (d : Dealing setup)
    (a : Fin (setup.shamir.threshold + 1) → ZMod q) (ha : ∀ j, d.commit j = a j • setup.g)
    {s : Finset Party} (hs : Shamir.authorized setup.shamir s) (S : Party → G)
    (hpk : ∀ i ∈ s, pk i ≠ 0)
    (dealForks : s → DleqFork G C q)
    (hdeal : ∀ i : s, DleqFork.AcceptsOn ι setup.g
      (dealStatement setup pk d i.val) (dealForks i))
    (decForks : s → DleqFork G C q)
    (hdec : ∀ i : s, DleqFork.AcceptsOn ι setup.h
      (decryptStatement (pk i.val) (d.encShare i.val) (S i.val)) (decForks i)) :
    reconstructShares setup s S = a 0 • setup.h := by
  have hpoly : polyVec setup.shamir (fun k : Fin setup.shamir.threshold => a k.succ) (a 0) = a :=
    funext (Fin.cases rfl fun _ => rfl)
  exact reconstruct_eq_secret_smul setup (fun k => a k.succ) (a 0) hs fun i hi =>
    hpoly.symm ▸ decShare_eq_of_dleq ι setup (hpk i hi) _ _ _
      (encShare_eq_of_dleq ι setup hg pk d a ha i (dealForks ⟨i, hi⟩) (hdeal ⟨i, hi⟩))
      (decForks ⟨i, hi⟩) (hdec ⟨i, hi⟩)

end Soundness

end Cslib.Crypto.Protocols.SecretSharing.PVSS
