/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Module.ZMod
import CslibFrontier.Crypto.Protocols.BatchVerify
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# RFC 9497 batched Chaum–Pedersen DLEQ proof system

This module formalizes the batched Chaum–Pedersen discrete-logarithm equality (`DLEQ`) proof
system used by RFC 9497 `VOPRF` (`mode = 0x01`) and `POPRF` (`mode = 0x02`)
([DavidsonFazHernandezSullivanWood2023], Section 2.2) over an additive `ZMod q`-module
`G` with base generator `g : G`.

Given a public key `pk` and equal-length lists `Cs = [C_0, ..., C_{m-1}]` and
`Ds = [D_0, ..., D_{m-1}]` (`BatchedStatement`), the batching step `computeComposites` forms the
linear combination `M = ∑ d_i • C_i`, `Z = ∑ d_i • D_i` from per-index weights
`d : Fin m → ZMod q` (modeling RFC 9497's `ComputeComposites`). A prover holding `sk : ZMod q`
and a nonzero commitment nonce `r : (ZMod q)ˣ` (`RandomScalar()`) commits to `t2 = r • g`,
`t3 = r • M`, derives the Fiat-Shamir challenge `c = H_chal pk M Z t2 t3`, and outputs
`BatchedProof.mk c s` in RFC 9497's subtraction sign convention `s = r - c * sk`. The verifier
reconstructs `t2 = s • g + c • pk` and `t3 = s • M + c • Z` (`reconstructCommitment`) and checks
`c = H_chal pk M Z t2 t3` (`verifyProof`).

Algebraically, this subtraction sign convention is `SigmaProtocol.chaumPedersen` instantiated with
the negation challenge embedding `(Equiv.neg (ZMod q)).toEmbedding`, so 2-special soundness
(`batchedDLEQ_specialSoundness`) reduces directly to `SigmaProtocol.chaumPedersen_specialSoundness`,
exact honest-verifier zero knowledge (`batchedDLEQ_honestVerifierZK`) over nonzero
`RandomScalar()` nonces `(ZMod q)ˣ` and `t2 ≠ 0`-conditioned simulator responses follows by
uniform nonce relabeling (`relabel_uniform`), and random-weight batching soundness
(`computeComposites_falseBatch_prob_le` and `computeComposites_falseBatch_prob_eq`) reduces
directly to `BatchVerify.eval_batchCheckAdd_le_inv_q` and `BatchVerify.eval_batchCheckAdd_eq_inv_q`.

## Scope

This module models group arithmetic, hash-derived weights/challenges as explicit functions, and
exact finite-`PMF` laws over uniform weights, nonces, and challenges. Note that `BatchedStatement`
currently permits empty element lists (`Cs = Ds = []`), whereas RFC 9497 Sections 2.2.1–2.2.2
require non-empty element lists (`m ≥ 1`); enforcing non-emptiness is deferred to a coordinated
follow-up with `Protocol.lean` and `WordPPT.lean` (tracked under `#17987` and `#21329`).
Random-oracle programming, Fiat–Shamir forking reductions, and strict-PPT word-level realizations
are out of scope here and tracked under `#17987` (Milestones 3–5).

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.RFC9497.BatchedStatement`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.BatchedStatement.singleton`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.BatchedStatement.Valid`: batched DLEQ statements and
  validity relation `pk = sk • g ∧ ∀ i, Ds[i] = sk • Cs[i]`.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.CompositePair`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.BatchedCommitment`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.BatchedProof`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.BatchedTranscript`: composite elements, commitments, proofs,
  and transcripts.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.DLEQHashes`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.DLEQHashes.weights`: composite-weight and challenge hash
  functions for RFC 9497 proofs.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.computeComposites`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.reconstructCommitment`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.generateProof`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.verifyProof`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.extractWitness`: composite combination, proving,
  verification, and 2-transcript witness extraction.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.honestTranscript`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.simulateTranscript`: honest and simulated uniform-challenge
  transcript distributions.

## Main results

* `Cslib.Crypto.Protocols.OPRF.RFC9497.computeComposites_Z_eq_smul_M`: on valid batches,
  `Z = sk • M` (justifying RFC 9497's `ComputeCompositesFast` optimization).
* `Cslib.Crypto.Protocols.OPRF.RFC9497.verifyProof_generateProof`: completeness of batched DLEQ
  proofs for all valid statements and weights.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.batchedDLEQ_specialSoundness`: 2-special soundness on the
  composite statement `(pk, M, Z)` for prime `q`.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.computeComposites_falseBatch_prob_le`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.computeComposites_falseBatch_prob_eq`: random-weight
  batching soundness (`≤ 1 / q` in any `ZMod q`-module; exact `= 1 / q` in a prime-order cyclic
  group `Fintype.card G = q`).
* `Cslib.Crypto.Protocols.OPRF.RFC9497.batchedDLEQ_honestVerifierZK`: exact distribution equality
  between honest uniform-challenge transcripts (with nonzero `RandomScalar()` nonces
  `r : (ZMod q)ˣ`) and simulated transcripts drawing `(c, s)` conditioned on
  `s • g + c • pk ≠ 0`.

## References

* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IRTF RFC 9497][DavidsonFazHernandezSullivanWood2023],
  Sections 2.2.1–2.2.2.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.5.2 (Chaum–Pedersen Sigma protocol).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.RFC9497

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal

/-! ### Statements, proofs, and hash configuration -/

/-- A batched Chaum–Pedersen DLEQ statement over an additive group `G`: a public key `pk`
together with equal-length lists `Cs` and `Ds` claiming a common discrete logarithm `sk`
satisfying `pk = sk • g` and `Ds[i] = sk • Cs[i]` for every index `i`. -/
@[ext] structure BatchedStatement (G : Type) where
  /-- Prover's public key `pk = sk • g`. -/
  pk : G
  /-- Base group elements `C_0, ..., C_{m-1}`. -/
  Cs : List G
  /-- Evaluated group elements `D_0, ..., D_{m-1}`. -/
  Ds : List G
  /-- The base and evaluated element lists have equal length. -/
  length_eq : Cs.length = Ds.length
  deriving DecidableEq

/-- A single-element `BatchedStatement` claiming `pk = sk • g` and `D = sk • C`. -/
@[expose] def BatchedStatement.singleton {G : Type} (pk C D : G) : BatchedStatement G where
  pk := pk
  Cs := [C]
  Ds := [D]
  length_eq := rfl

/-- Composite group elements `(M, Z)` formed by a linear combination of a batch:
`M = ∑ i, d_i • C_i` and `Z = ∑ i, d_i • D_i`. -/
@[ext] structure CompositePair (G : Type) where
  /-- Composite base element `M = ∑ i, d_i • C_i`. -/
  M : G
  /-- Composite evaluated element `Z = ∑ i, d_i • D_i`. -/
  Z : G
  deriving DecidableEq

/-- Commitment pair `(t2, t3)` in RFC 9497's batched Chaum–Pedersen DLEQ proof:
`t2 = r • g = s • g + c • pk` and `t3 = r • M = s • M + c • Z`. -/
@[ext] structure BatchedCommitment (G : Type) where
  /-- Generator commitment `t2 = r • g`. -/
  t2 : G
  /-- Composite commitment `t3 = r • M`. -/
  t3 : G
  deriving DecidableEq

/-- A non-interactive batched Chaum–Pedersen DLEQ proof `(c, s)` in RFC 9497's subtraction sign
convention `s = r - c * sk`, where verification reconstructs `t2 = s • g + c • pk` and
`t3 = s • M + c • Z` and checks `c = H_chal pk M Z t2 t3`. -/
@[ext] structure BatchedProof (q : ℕ) where
  /-- Challenge scalar `c`. -/
  c : ZMod q
  /-- Response scalar `s = r - c * sk`. -/
  s : ZMod q
  deriving DecidableEq

/-- An interactive transcript pairing a commitment `(t2, t3)` with a challenge and response
`(c, s)`. -/
@[ext] structure BatchedTranscript (q : ℕ) (G : Type) where
  /-- Commitment pair `(t2, t3)`. -/
  commitment : BatchedCommitment G
  /-- Challenge-response pair `(c, s)`. -/
  proof : BatchedProof q
  deriving DecidableEq

/-- Hash functions used by RFC 9497's batched Chaum–Pedersen DLEQ proof: per-index weight
derivation for `ComputeComposites` and challenge derivation for `GenerateProof`/`VerifyProof`
([DavidsonFazHernandezSullivanWood2023], Sections 2.2.1–2.2.2). -/
structure DLEQHashes (q : ℕ) (G : Type) where
  /-- Per-index composite weight `(pk, i, C_i, D_i) ↦ d_i` modeling RFC 9497's
  `ComputeComposites` scalar derivation. -/
  batchWeight : G → ℕ → G → G → ZMod q
  /-- Challenge hash `(pk, M, Z, t2, t3) ↦ c` modeling RFC 9497's Fiat–Shamir challenge. -/
  challenge : G → G → G → G → G → ZMod q

/-- Derive the per-index weight vector `d : Fin stmt.Cs.length → ZMod q` for `stmt` from
`hashes.batchWeight`. -/
@[expose] def DLEQHashes.weights {q : ℕ} {G : Type} (hashes : DLEQHashes q G)
    (stmt : BatchedStatement G) : Fin stmt.Cs.length → ZMod q :=
  fun i => hashes.batchWeight stmt.pk i.val stmt.Cs[i] stmt.Ds[i.cast stmt.length_eq]

/-! ### Composite computation, proving, verification, and extraction -/

section Core

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Validity of a `BatchedStatement` for generator `g` and secret key `sk`:
`stmt.pk = sk • g` and `stmt.Ds[i] = sk • stmt.Cs[i]` for every batch index `i`. -/
@[expose] def BatchedStatement.Valid (g : G) (sk : ZMod q) (stmt : BatchedStatement G) : Prop :=
  stmt.pk = sk • g ∧
    ∀ i : Fin stmt.Cs.length, stmt.Ds[i.cast stmt.length_eq] = sk • stmt.Cs[i]

/-- Validity of a singleton statement reduces to `pk = sk • g ∧ D = sk • C`. -/
@[simp, scoped grind =]
theorem BatchedStatement.valid_singleton_iff (g : G) (sk : ZMod q) (pk C D : G) :
    (BatchedStatement.singleton pk C D).Valid g sk ↔ pk = sk • g ∧ D = sk • C := by
  simp only [Valid, singleton]
  exact and_congr_right fun _ =>
    ⟨fun h => h ⟨0, Nat.zero_lt_one⟩, fun h i => by fin_cases i; exact h⟩

/-- Combine a `BatchedStatement` into its composite pair `(M, Z)` using weights `d`:
`M = ∑ i, d i • C_i` and `Z = ∑ i, d i • D_i` (modeling RFC 9497 `ComputeComposites`,
[DavidsonFazHernandezSullivanWood2023], Section 2.2.2). -/
@[expose] def computeComposites (stmt : BatchedStatement G)
    (d : Fin stmt.Cs.length → ZMod q) : CompositePair G where
  M := ∑ i : Fin stmt.Cs.length, d i • stmt.Cs[i]
  Z := ∑ i : Fin stmt.Cs.length, d i • stmt.Ds[i.cast stmt.length_eq]

/-- On any batch where `Ds[i] = sk • Cs[i]` for every `i`, the composite elements satisfy
`Z = sk • M` (justifying RFC 9497's `ComputeCompositesFast` prover optimization). -/
theorem computeComposites_Z_eq_smul_M {stmt : BatchedStatement G} {sk : ZMod q}
    (hvalid : ∀ i : Fin stmt.Cs.length, stmt.Ds[i.cast stmt.length_eq] = sk • stmt.Cs[i])
    (d : Fin stmt.Cs.length → ZMod q) :
    (computeComposites stmt d).Z = sk • (computeComposites stmt d).M := by
  simp only [computeComposites, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hvalid i, smul_comm]

/-- Reconstruct the verifier's commitment pair `(t2, t3)` from a composite statement and proof
`(c, s)` under RFC 9497's sign convention (`s = r - c * sk`):
`t2 = s • g + c • pk` and `t3 = s • M + c • Z`. -/
@[expose] def reconstructCommitment (g pk : G) (comp : CompositePair G)
    (proof : BatchedProof q) : BatchedCommitment G where
  t2 := proof.s • g + proof.c • pk
  t3 := proof.s • comp.M + proof.c • comp.Z

/-- Generate a batched Chaum-Pedersen DLEQ proof for `stmt` with weights `d`, secret key `sk`, and
explicit commitment nonce `r`, using RFC 9497's sign convention `s = r - c * sk`
([DavidsonFazHernandezSullivanWood2023], Section 2.2.1; RFC 9497 samples `r` via nonzero
`RandomScalar()`, modeled distributionally in `honestTranscript`). Note that `BatchedStatement`
currently permits empty lists (`Cs = Ds = []`), whereas RFC 9497 Section 2.2.1 requires non-empty
element lists (`m ≥ 1`); enforcing non-emptiness is deferred to a coordinated follow-up with
`Protocol.lean` and `WordPPT.lean` (`#17987`, `#21329`). -/
@[expose] def generateProof (g : G) (H_chal : G → G → G → G → G → ZMod q)
    (stmt : BatchedStatement G) (d : Fin stmt.Cs.length → ZMod q) (sk r : ZMod q) :
    BatchedProof q :=
  let comp := computeComposites stmt d
  let c := H_chal stmt.pk comp.M comp.Z (r • g) (r • comp.M)
  ⟨c, r - c * sk⟩

/-- Verify a batched Chaum–Pedersen DLEQ proof against `stmt` and weights `d` under RFC 9497's
sign convention (`t2 = s • g + c • pk`, `t3 = s • M + c • Z`, checking
`c = H_chal pk M Z t2 t3`; [DavidsonFazHernandezSullivanWood2023], Section 2.2.2). Note that
`BatchedStatement` currently permits empty lists (`Cs = Ds = []`), whereas RFC 9497 Section 2.2.2
requires non-empty element lists (`m ≥ 1`); enforcing non-emptiness is deferred to a coordinated
follow-up with `Protocol.lean` and `WordPPT.lean` (`#17987`, `#21329`). -/
@[expose] def verifyProof (g : G) (H_chal : G → G → G → G → G → ZMod q)
    (stmt : BatchedStatement G) (d : Fin stmt.Cs.length → ZMod q) (proof : BatchedProof q) :
    Bool :=
  let comp := computeComposites stmt d
  let comm := reconstructCommitment g stmt.pk comp proof
  decide (proof.c = H_chal stmt.pk comp.M comp.Z comm.t2 comm.t3)

/-- Characterization of `verifyProof` acceptance. -/
@[simp, scoped grind =]
theorem verifyProof_eq_true_iff (g : G) (H_chal : G → G → G → G → G → ZMod q)
    (stmt : BatchedStatement G) (d : Fin stmt.Cs.length → ZMod q) (proof : BatchedProof q) :
    verifyProof g H_chal stmt d proof = true ↔
      let comp := computeComposites stmt d
      let comm := reconstructCommitment g stmt.pk comp proof
      proof.c = H_chal stmt.pk comp.M comp.Z comm.t2 comm.t3 := by
  simp only [verifyProof, decide_eq_true_eq]

/-- **Completeness of RFC 9497 batched Chaum–Pedersen DLEQ**: for every valid batch statement
(`pk = sk • g` and `∀ i, Ds[i] = sk • Cs[i]`), every weight vector `d`, and every commitment
nonce `r`, the proof produced by `generateProof` is accepted by `verifyProof`. -/
theorem verifyProof_generateProof (g : G) (H_chal : G → G → G → G → G → ZMod q)
    {stmt : BatchedStatement G} {sk : ZMod q} (hvalid : stmt.Valid g sk)
    (d : Fin stmt.Cs.length → ZMod q) (r : ZMod q) :
    verifyProof g H_chal stmt d (generateProof g H_chal stmt d sk r) = true := by
  have hZ : (computeComposites stmt d).Z = sk • (computeComposites stmt d).M :=
    computeComposites_Z_eq_smul_M hvalid.2 d
  rw [verifyProof_eq_true_iff]
  dsimp only [generateProof, reconstructCommitment]
  have ht2 : (r - H_chal stmt.pk (computeComposites stmt d).M (computeComposites stmt d).Z
      (r • g) (r • (computeComposites stmt d).M) * sk) • g +
      H_chal stmt.pk (computeComposites stmt d).M (computeComposites stmt d).Z
      (r • g) (r • (computeComposites stmt d).M) • stmt.pk = r • g := by
    rw [hvalid.1, sub_smul, mul_smul, sub_add_cancel]
  have ht3 : (r - H_chal stmt.pk (computeComposites stmt d).M (computeComposites stmt d).Z
      (r • g) (r • (computeComposites stmt d).M) * sk) • (computeComposites stmt d).M +
      H_chal stmt.pk (computeComposites stmt d).M (computeComposites stmt d).Z
      (r • g) (r • (computeComposites stmt d).M) • (computeComposites stmt d).Z =
      r • (computeComposites stmt d).M := by
    rw [hZ, sub_smul, mul_smul, sub_add_cancel]
  rw [ht2, ht3]

/-- Deterministic 2-transcript witness extractor for RFC 9497's subtraction sign convention
(`s = r - c * sk`): given two proofs with distinct challenges `p₁.c ≠ p₂.c` and the same
commitment, extracts `(p₂.c - p₁.c)⁻¹ * (p₁.s - p₂.s)`. -/
@[expose] def extractWitness (p₁ p₂ : BatchedProof q) : ZMod q :=
  (p₂.c - p₁.c)⁻¹ * (p₁.s - p₂.s)

/-- Negation challenge embedding connecting RFC 9497's subtraction convention (`s = r - c * sk`)
to `SigmaProtocol.chaumPedersen`'s addition convention (`z = r + ι c * sk`). -/
private def negChallenge (q : ℕ) : ZMod q ↪ ZMod q :=
  (Equiv.neg (ZMod q)).toEmbedding

private theorem reconstructCommitment_eq_iff_chaumPedersen_accepts [NeZero q] [DecidableEq G]
    (g pk : G) (comp : CompositePair G) (proof : BatchedProof q) (comm : BatchedCommitment G) :
    reconstructCommitment g pk comp proof = comm ↔
      (chaumPedersen (negChallenge q) g).Accepts (comp.M, pk, comp.Z) (comm.t2, comm.t3)
        proof.c proof.s := by
  simp only [BatchedCommitment.ext_iff, reconstructCommitment, chaumPedersen_accepts_iff,
    negChallenge, Equiv.coe_toEmbedding, Equiv.neg_apply, neg_smul, ← sub_eq_add_neg,
    eq_sub_iff_add_eq]

/-- **2-special soundness of RFC 9497 batched Chaum–Pedersen DLEQ on the composite statement**:
for prime `q`, any two accepting transcripts with the same commitment `comm` and distinct
challenges `p₁.c ≠ p₂.c` yield `sk = extractWitness p₁ p₂` satisfying both `sk • g = pk` and
`sk • comp.M = comp.Z`. Proved directly via `SigmaProtocol.chaumPedersen_specialSoundness` under
challenge negation. -/
theorem batchedDLEQ_specialSoundness [Fact q.Prime] (g pk : G) (comp : CompositePair G)
    (comm : BatchedCommitment G) {p₁ p₂ : BatchedProof q}
    (hne : p₁.c ≠ p₂.c)
    (h₁ : reconstructCommitment g pk comp p₁ = comm)
    (h₂ : reconstructCommitment g pk comp p₂ = comm) :
    extractWitness p₁ p₂ • g = pk ∧ extractWitness p₁ p₂ • comp.M = comp.Z := by
  classical
  have hacc₁ := (reconstructCommitment_eq_iff_chaumPedersen_accepts g pk comp p₁ comm).mp h₁
  have hacc₂ := (reconstructCommitment_eq_iff_chaumPedersen_accepts g pk comp p₂ comm).mp h₂
  have hex := chaumPedersen_specialSoundness (ι := negChallenge q) (g := g)
    (comp.M, pk, comp.Z) (comm.t2, comm.t3) p₁.c p₁.s p₂.c p₂.s hne hacc₁ hacc₂
  simpa only [linearExtract, negChallenge, Equiv.coe_toEmbedding, Equiv.neg_apply, sub_neg_eq_add,
    neg_add_eq_sub, smul_eq_mul, extractWitness] using hex

/-! ### Random-weight batching soundness -/

/-- Reformulation of composite equality `comp.Z = sk • comp.M` as `BatchVerify.batchCheckAdd`. -/
private theorem composite_eq_iff_batchCheckAdd (stmt : BatchedStatement G) (sk : ZMod q)
    (d : Fin stmt.Cs.length → ZMod q) :
    (computeComposites stmt d).Z = sk • (computeComposites stmt d).M ↔
      BatchVerify.batchCheckAdd d
        (fun i => stmt.Ds[i.cast stmt.length_eq]) (fun i => sk • stmt.Cs[i]) := by
  simp only [computeComposites, BatchVerify.batchCheckAdd, Finset.smul_sum]
  exact ⟨fun h => h.trans (Finset.sum_congr rfl fun i _ => smul_comm sk (d i) _),
    fun h => h.trans (Finset.sum_congr rfl fun i _ => smul_comm (d i) sk _)⟩

/-- Pointwise equality of the composite-match indicator with `BatchVerify.batchCheckAdd`. -/
private theorem decide_composite_eq_fun [DecidableEq G] (stmt : BatchedStatement G) (sk : ZMod q) :
    (fun d : Fin stmt.Cs.length → ZMod q =>
      decide ((computeComposites stmt d).Z = sk • (computeComposites stmt d).M)) =
      fun d => decide (BatchVerify.batchCheckAdd d
        (fun i => stmt.Ds[i.cast stmt.length_eq]) (fun i => sk • stmt.Cs[i])) :=
  funext fun d => decide_eq_decide.mpr (composite_eq_iff_batchCheckAdd stmt sk d)

/-- **Batching soundness bound (arbitrary `ZMod q`-module)**: for prime `q`, if at least one index
`i` violates `Ds[i] = sk • Cs[i]`, then over independent uniform weights
`d : Fin stmt.Cs.length → ZMod q`, the composite relation `Z = sk • M` holds with probability at
most `1 / q` (independent of the batch size). Reuses `BatchVerify.eval_batchCheckAdd_le_inv_q`. -/
theorem computeComposites_falseBatch_prob_le [Fact q.Prime] [DecidableEq G]
    (stmt : BatchedStatement G) (sk : ZMod q)
    (hbad : ∃ i : Fin stmt.Cs.length, stmt.Ds[i.cast stmt.length_eq] ≠ sk • stmt.Cs[i]) :
    ((PMF.uniformOfFintype (Fin stmt.Cs.length → ZMod q)).map fun d =>
      let comp := computeComposites stmt d
      decide (comp.Z = sk • comp.M)) true ≤ (q : ℝ≥0∞)⁻¹ := by
  rw [decide_composite_eq_fun]
  exact BatchVerify.eval_batchCheckAdd_le_inv_q hbad

/-- **Exact batching soundness law (prime-order cyclic group `Fintype.card G = q`)**: when `G`
has prime order `q` and at least one batch index violates `Ds[i] = sk • Cs[i]`, uniform
independent weights `d : Fin stmt.Cs.length → ZMod q` yield a false composite match `Z = sk • M`
with probability *exactly* `1 / q`. Reuses `BatchVerify.eval_batchCheckAdd_eq_inv_q`. -/
theorem computeComposites_falseBatch_prob_eq [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (stmt : BatchedStatement G) (sk : ZMod q)
    (hbad : ∃ i : Fin stmt.Cs.length, stmt.Ds[i.cast stmt.length_eq] ≠ sk • stmt.Cs[i]) :
    ((PMF.uniformOfFintype (Fin stmt.Cs.length → ZMod q)).map fun d =>
      let comp := computeComposites stmt d
      decide (comp.Z = sk • comp.M)) true = (q : ℝ≥0∞)⁻¹ := by
  rw [decide_composite_eq_fun]
  exact BatchVerify.eval_batchCheckAdd_eq_inv_q hcard hbad

/-! ### Exact honest-verifier zero knowledge -/

/-- For any nonzero generator `g ≠ 0`, public key `pk`, and challenge `c : ZMod q`, at least one
response `s : ZMod q` (among `0` and `1`) yields a nonzero reconstructed generator commitment
`s • g + c • pk ≠ 0`. -/
theorem nonempty_response_t2_ne_zero {g : G} (hg : g ≠ 0) (pk : G) (c : ZMod q) :
    Nonempty {s : ZMod q // s • g + c • pk ≠ 0} := by
  by_cases h0 : (0 : ZMod q) • g + c • pk = 0
  · refine ⟨⟨1, ?_⟩⟩
    rw [zero_smul, zero_add] at h0
    rwa [one_smul, h0, add_zero]
  · exact ⟨⟨0, h0⟩⟩

/-- Honest uniform-challenge transcript distribution for RFC 9497 batched Chaum-Pedersen DLEQ on
composite base `M` with secret key `sk` ([DavidsonFazHernandezSullivanWood2023], Sections 2.1 and
2.2.1): draw an independent uniform nonzero nonce `r : (ZMod q)ˣ` (`RandomScalar()`) and uniform
challenge `c : ZMod q`, and output `commitment = ⟨(r : ZMod q) • g, (r : ZMod q) • M⟩` with
`proof = ⟨c, (r : ZMod q) - c * sk⟩`. -/
@[expose] noncomputable def honestTranscript [NeZero q] (g M : G) (sk : ZMod q) :
    PMF (BatchedTranscript q G) := do
  let r ← PMF.uniformOfFintype (ZMod q)ˣ
  let c ← PMF.uniformOfFintype (ZMod q)
  return ⟨⟨(r : ZMod q) • g, (r : ZMod q) • M⟩, ⟨c, (r : ZMod q) - c * sk⟩⟩

/-- Simulator transcript distribution for RFC 9497 batched Chaum-Pedersen DLEQ on composite
statement `(pk, comp)` with nonzero generator `g ≠ 0` ([DavidsonFazHernandezSullivanWood2023],
Sections 2.1 and 2.2.1): draw uniform `c : ZMod q` and uniform `s : ZMod q` conditioned on nonzero
reconstructed generator commitment `s • g + c • pk ≠ 0` (matching nonzero `RandomScalar()` without
`sk`), and output `commitment = reconstructCommitment g pk comp ⟨c, s.val⟩` with
`proof = ⟨c, s.val⟩`. -/
@[expose] noncomputable def simulateTranscript [NeZero q] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (pk : G) (comp : CompositePair G) : PMF (BatchedTranscript q G) := do
  let c ← PMF.uniformOfFintype (ZMod q)
  let s ← @PMF.uniformOfFintype {s : ZMod q // s • g + c • pk ≠ 0} _
    (nonempty_response_t2_ne_zero hg pk c)
  let proof : BatchedProof q := ⟨c, s.val⟩
  return ⟨reconstructCommitment g pk comp proof, proof⟩

/-- **Exact honest-verifier zero knowledge of RFC 9497 batched Chaum-Pedersen DLEQ**: for prime
`q`, nonzero generator `g ≠ 0`, every valid batch statement (`stmt.Valid g sk`), and every weight
vector `d`, the honest uniform-challenge transcript distribution (with nonzero `RandomScalar()`
nonce `r : (ZMod q)ˣ`) equals `simulateTranscript` (which draws `(c, s)` conditioned on
`s • g + c • stmt.pk ≠ 0` without `sk`). -/
theorem batchedDLEQ_honestVerifierZK [Fact q.Prime] [DecidableEq G] {g : G} (hg : g ≠ 0)
    {stmt : BatchedStatement G} {sk : ZMod q} (hvalid : stmt.Valid g sk)
    (d : Fin stmt.Cs.length → ZMod q) :
    honestTranscript g (computeComposites stmt d).M sk =
      simulateTranscript hg stmt.pk (computeComposites stmt d) := by
  rcases stmt with ⟨pk, Cs, Ds, hlen⟩
  rcases hvalid with ⟨hpk, hDs⟩
  dsimp only at hpk hDs ⊢
  subst hpk
  have hZ : (computeComposites ⟨sk • g, Cs, Ds, hlen⟩ d).Z =
      sk • (computeComposites ⟨sk • g, Cs, Ds, hlen⟩ d).M :=
    computeComposites_Z_eq_smul_M hDs d
  let e (c : ZMod q) : (ZMod q)ˣ ≃ {s : ZMod q // s • g + c • (sk • g) ≠ 0} :=
    { toFun := fun r => ⟨(r : ZMod q) - c * sk, by
        rw [sub_smul, mul_smul, sub_add_cancel]
        exact smul_ne_zero r.ne_zero hg⟩
      invFun := fun s => Units.mk0 (s.val + c * sk) fun h0 => by
        have hsum : s.val • g + c • (sk • g) = (s.val + c * sk) • g := by
          rw [add_smul, mul_smul]
        exact s.property (by rw [hsum, h0, zero_smul])
      left_inv := fun r => Units.ext (by simp only [Units.val_mk0, sub_add_cancel])
      right_inv := fun s => Subtype.ext (by simp only [Units.val_mk0, add_sub_cancel_right]) }
  have hinner (c : ZMod q) :
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
        PMF.pure (⟨⟨(r : ZMod q) • g,
          (r : ZMod q) • (computeComposites ⟨sk • g, Cs, Ds, hlen⟩ d).M⟩,
          ⟨c, (r : ZMod q) - c * sk⟩⟩ : BatchedTranscript q G)) =
      (@PMF.uniformOfFintype {s : ZMod q // s • g + c • (sk • g) ≠ 0} _
        (nonempty_response_t2_ne_zero hg (sk • g) c)).bind fun s =>
        PMF.pure ⟨⟨s.val • g + c • (sk • g),
          s.val • (computeComposites ⟨sk • g, Cs, Ds, hlen⟩ d).M +
            c • (sk • (computeComposites ⟨sk • g, Cs, Ds, hlen⟩ d).M)⟩,
          ⟨c, s.val⟩⟩ := by
    have : Nonempty {s : ZMod q // s • g + c • (sk • g) ≠ 0} :=
      nonempty_response_t2_ne_zero hg (sk • g) c
    relabel_uniform (e c) with r
    simp only [e, Equiv.coe_fn_mk, sub_smul, mul_smul, sub_add_cancel]
  simp only [honestTranscript, simulateTranscript, reconstructCommitment, hZ,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← hinner]
  pmf_swap

end Core

end Cslib.Crypto.Protocols.OPRF.RFC9497
