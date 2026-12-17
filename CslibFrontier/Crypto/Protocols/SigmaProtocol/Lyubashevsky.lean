/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Abort
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Abort.FiatShamir
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import CslibFrontier.Probability.RejectionSampling
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import CslibFrontier.Probability.Guessing.Leakage
import CslibFrontier.Probability.HashFamily.IntegerBox
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Option
import CslibFrontier.Probability.PMF.Option.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Lyubashevsky's identification protocol, commitment bounds, and Fiat–Shamir-with-aborts signatures

Lyubashevsky's lattice-based identification protocol ([Lyubashevsky2009], [Lyubashevsky2012]),
with the uniform-box rejection sampling of Dilithium ([DucasEtAl2018]), as a Sigma protocol with
aborts, together with average-key commitment cache-hit bounds, homogeneous SIS reductions,
Fiat–Shamir-with-aborts signing, hash-uniform failure bounds, and public-key-only fork extraction:

1. **Identification protocol (`lyubashevsky`).** The statement is `(A, T)` over `ZMod q` of sizes
   `n × m` and `n × k`; a witness is an integer matrix `S` with entries in `[-η, η]` and `A S = T`.
   When `k η ≤ β ≤ γ`, this module proves non-abort completeness (`lyubashevsky_nonAbortComplete`),
   the exact abort probability and bound (`lyubashevsky_acceptedTranscript_none`,
   `lyubashevsky_acceptedTranscript_none_le`), special soundness for relaxed `[A | T]` SIS
   (`lyubashevsky_specialSoundness`), and exact zero knowledge up to aborts
   (`lyubashevsky_nonAbortSpecialHVZK`).
2. **Average-key commitment cache-hit bounds (`lyubashevsky_commit_lookup_le`,
   `lyubashevskySimulate_lookup_le`).** For a uniform matrix `A` over a prime modulus `q` and an
   arbitrary history sampled before the fresh mask, bounds the cache-hit probability of honest and
   simulated commitments without conditioning on a realized history or matrix.
3. **Homogeneous SIS reductions and Fiat–Shamir with aborts.** Folds relaxed `[A | T]` kernel
   vectors through the secret key `S` into homogeneous `A`-kernel SIS solutions
   (`isSISSolution_sub_smul_secret`, `isSISSolution_extractSISFromRelaxedWitness`,
   `lyubashevskyForkToSIS`), provides key generation (`lyubashevskyKeyGen`), the concrete
   direct-attack bound (19.18) toward [BonehShoup2023], Theorem 19.14 (`#5293`,
   `lyubashevsky_succProbability_directAttack_le`), and Fiat–Shamir-with-aborts signing,
   verification, retry abort law, and forking (`lyubashevskySignAttempt`, `lyubashevskySignBounded`,
   `lyubashevskyVerifySig`, `lyubashevskySignatureForkToRelaxedSIS`,
   `lyubashevskySignatureForkToSIS`). The generic `FiatShamirWithAborts` API is publicly reexported
   from `Abort.FiatShamir`.
4. **Hash-uniform signing failure bounds (`lyubashevskySignAttempt_none_le`,
   `lyubashevskySignBounded_apply_none_le`).** Every randomness vector in the smaller box of radius
   `γ - 2β` succeeds for every commitment-dependent deterministic hash.
5. **Nonzero SIS extraction from public-key-only lattice forks
   (`lyubashevsky_predict_difference_le`, `lyubashevsky_fork_success_le_sis_add`).** A randomized
   kernel receiving only `T = A S` predicts the secret's response difference at distinct binary
   challenges with probability at most `k * q^n / (2η+1)^m`.

All statements are exact laws or finite-probability bounds over `PMF`. Samplers are not claimed
to be efficient here, and no hardness assumption or random-oracle EUF-CMA security is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky`: the identification protocol.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyRelation`: witnesses with small entries.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyExtract`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySimulate`: extractor and simulator.
* `Cslib.Crypto.Protocols.SigmaProtocol.extractSISFromRelaxedWitness`,
  `Cslib.Crypto.Protocols.SigmaProtocol.extractSISFromTwoTranscripts`: fold relaxed `[A | T]`
  kernel vectors into homogeneous `A`-kernel vectors.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyKeyGen`: key generation.
* `Cslib.Crypto.Protocols.SigmaProtocol.FiatShamirWithAborts`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fsAbortSignStep`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fsAbortSignAttempt`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fsAbortSignBounded`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fsAbortVerify`: generic Fiat–Shamir-with-aborts operations.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttempt`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignBounded`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyVerifySig`: Lyubashevsky signing and
  verification.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_nonAbortComplete`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_acceptedTranscript_none`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_acceptedTranscript_none_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_specialSoundness`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_nonAbortSpecialHVZK`.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_commit_lookup_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySimulate_lookup_le`.
* `Cslib.Crypto.Protocols.SigmaProtocol.isSISSolution_sub_smul_secret`,
  `Cslib.Crypto.Protocols.SigmaProtocol.isSISSolution_sub_secret`,
  `Cslib.Crypto.Protocols.SigmaProtocol.isSISSolution_extractSISFromRelaxedWitness`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyForkToSIS`.
* `Cslib.Crypto.Protocols.SigmaProtocol.fsAbortVerify_of_fsAbortSignAttempt_eq_some`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fsAbortVerify_of_fsAbortSignBounded_eq_some`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fsAbortSignBounded_apply_none`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fsAbortForkExtract`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignatureForkToRelaxedSIS`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignatureForkToSIS`.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttempt_none_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignBounded_apply_none_le`.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_predict_difference_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_fork_success_le_sis_add`.

## Step toward Theorem 19.14

* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_succProbability_directAttack_le`: the
  concrete direct-attack bound (19.18) for one instance of Lyubashevsky identification.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.6, Theorem 19.14, p. 783.
* [V. Lyubashevsky, *Fiat-Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009]
* [V. Lyubashevsky, *Lattice Signatures without Trapdoors*][Lyubashevsky2012], conference version,
  Lemmas 4.2 and 4.4, pp. 748–750.
* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature
  Scheme*][DucasEtAl2018]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

section Core

open Probability Probability.PMF
open scoped ENNReal _root_.Matrix

/-- A bit-string challenge as a `0`-`1` integer vector. -/
def lyubashevskyChallenge {k : ℕ} (c : BitString k) : Fin k → ℤ :=
  fun j => if c j then 1 else 0

/-- Lyubashevsky's identification protocol with box rejection sampling, for statements
`(A, T)` and witnesses `S` with `A S = T`. The prover commits to `A y` for `y` uniform in
`[-γ, γ]^m`, and answers the challenge `c` with `y + S ĉ` if `β ≤ γ` and it lies in
`[-(γ - β), γ - β]^m`, and aborts otherwise (unconditionally when `γ < β`). The verifier checks
that `β ≤ γ`, that the answer `z` lies in that box, and that `A z = w + T ĉ`. -/
noncomputable def lyubashevsky (n m k q γ β : ℕ) :
    SigmaProtocol (Matrix (Fin m) (Fin k) ℤ)
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
      (Fin n → ZMod q) (BitString k) (Option (Fin m → ℤ)) where
  State := Fin m → ℤ
  commit _ y := (uniformOfFinset (intBox (Fin m) γ) (intBox_nonempty γ)).map fun r =>
    (y.1 *ᵥ (Int.cast ∘ r), r)
  respond S _ r c :=
    let z := r + S *ᵥ lyubashevskyChallenge c
    if β ≤ γ ∧ z ∈ intBox (Fin m) (γ - β) then some z else none
  verify y w c
    | none => false
    | some z => decide (β ≤ γ ∧ z ∈ intBox (Fin m) (γ - β) ∧
        y.1 *ᵥ (Int.cast ∘ z) = w + y.2 *ᵥ (Int.cast ∘ lyubashevskyChallenge c))

/-- The witness relation: `A S = T` modulo `q`, and every entry of `S` lies in `[-η, η]`. -/
def lyubashevskyRelation {n m k q : ℕ} (η : ℕ) (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) : Prop :=
  y.1 * S.map Int.cast = y.2 ∧ ∀ i j, |S i j| ≤ η

instance {n m k q : ℕ} (η : ℕ) (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) :
    Decidable (lyubashevskyRelation η S y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The extractor returns `(z - z', ĉ' - ĉ)`, a kernel vector of `[A | T]`. -/
def lyubashevskyExtract (n m k q : ℕ)
    (_ : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (_ : Fin n → ZMod q) (c : BitString k) (z : Option (Fin m → ℤ)) (c' : BitString k)
    (z' : Option (Fin m → ℤ)) : Fin m ⊕ Fin k → ℤ :=
  Sum.elim (z.getD 0 - z'.getD 0) (lyubashevskyChallenge c' - lyubashevskyChallenge c)

/-- The simulator draws `z` by rejection sampling with no shift, uniformly from `[-γ, γ]^m`
and kept only inside `[-(γ - β), γ - β]^m`, and solves the verification equation for the
commitment. -/
noncomputable def lyubashevskySimulate (n m k q γ β : ℕ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) (c : BitString k) :
    PMF (Option ((Fin n → ZMod q) × (Fin m → ℤ))) :=
  (boxReject (Fin m) γ β 0).map <| Option.map fun z =>
    (y.1 *ᵥ (Int.cast ∘ z) - y.2 *ᵥ (Int.cast ∘ lyubashevskyChallenge c), z)

variable {n m k q γ β : ℕ}

/-- The verifier rejects aborts. -/
@[simp] theorem lyubashevsky_not_accepts_none
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)} {w : Fin n → ZMod q}
    {c : BitString k} : ¬(lyubashevsky n m k q γ β).Accepts y w c none := by
  simp [Accepts, lyubashevsky]

/-- The verifier accepts an answer when `β ≤ γ`, the response lies in the inner box, and the
linear equation holds. -/
@[simp] theorem lyubashevsky_accepts_some_iff
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)} {w : Fin n → ZMod q}
    {c : BitString k} {z : Fin m → ℤ} :
    (lyubashevsky n m k q γ β).Accepts y w c (some z) ↔
      β ≤ γ ∧ z ∈ intBox (Fin m) (γ - β) ∧
        y.1 *ᵥ (Int.cast ∘ z) = w + y.2 *ᵥ (Int.cast ∘ lyubashevskyChallenge c) := by
  simp only [Accepts, lyubashevsky, decide_eq_true_eq]

/-- When `γ < β`, the inner acceptance box is empty and the verifier rejects every response. -/
theorem lyubashevsky_not_accepts_of_lt (h : γ < β)
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)} {w : Fin n → ZMod q}
    {c : BitString k} {z : Option (Fin m → ℤ)} :
    ¬(lyubashevsky n m k q γ β).Accepts y w c z := by
  cases z with
  | none => exact lyubashevsky_not_accepts_none
  | some z =>
    rw [lyubashevsky_accepts_some_iff]
    intro ⟨hβ, _⟩
    omega

/-- When `γ < β`, the simulator unconditionally aborts. -/
theorem lyubashevskySimulate_of_lt (h : γ < β)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) (c : BitString k) :
    lyubashevskySimulate n m k q γ β y c = PMF.pure none := by
  simp [lyubashevskySimulate, boxReject_of_lt h]

/-- The accepted view at a challenge is box rejection sampling shifted by `S ĉ`, with the
commitment `A (z - S ĉ)` of the published answer `z`. -/
theorem lyubashevsky_acceptedTranscript (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) (c : BitString k) :
    (lyubashevsky n m k q γ β).acceptedTranscript S y c =
      (boxReject (Fin m) γ β (S *ᵥ lyubashevskyChallenge c)).map (Option.map fun z =>
        (y.1 *ᵥ (Int.cast ∘ (z - S *ᵥ lyubashevskyChallenge c)), z)) := by
  simp only [acceptedTranscript, transcript, lyubashevsky, boxReject, shiftReject, PMF.map_comp]
  congr 1 with r : 1
  simp only [Function.comp_apply]
  by_cases hβ : β ≤ γ
  · simp only [hβ, ↓reduceIte, true_and]
    split_ifs <;> simp
  · simp [hβ]

/-- Reduction modulo `q` commutes with integer matrix-vector products. -/
private theorem intCast_comp_mulVec (S : Matrix (Fin m) (Fin k) ℤ) (v : Fin k → ℤ) :
    (Int.cast ∘ (S *ᵥ v) : Fin m → ZMod q) = S.map Int.cast *ᵥ (Int.cast ∘ v) :=
  funext (RingHom.map_mulVec (Int.castRingHom (ZMod q)) S v)

/-- Reduction modulo `q` commutes with subtraction of integer vectors. -/
private theorem intCast_comp_sub {ι : Type*} (a b : ι → ℤ) :
    (Int.cast ∘ (a - b) : ι → ZMod q) = Int.cast ∘ a - Int.cast ∘ b :=
  funext fun i => Int.cast_sub (a i) (b i)

/-- The entries of a challenge vector are `0` or `1`. -/
private theorem abs_lyubashevskyChallenge_le (c : BitString k) (j : Fin k) :
    |lyubashevskyChallenge c j| ≤ 1 := by
  unfold lyubashevskyChallenge
  split_ifs <;> simp

/-- `S ĉ` has sup norm at most `k η` when the entries of `S` are at most `η`. -/
theorem mulVec_lyubashevskyChallenge_mem_intBox {η : ℕ} {S : Matrix (Fin m) (Fin k) ℤ}
    (hS : ∀ i j, |S i j| ≤ η) (c : BitString k) :
    S *ᵥ lyubashevskyChallenge c ∈ intBox (Fin m) (k * η) := by
  rw [mem_intBox]
  intro i
  calc |(S *ᵥ lyubashevskyChallenge c) i| = |∑ j, S i j * lyubashevskyChallenge c j| := rfl
    _ ≤ ∑ j, |S i j * lyubashevskyChallenge c j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, (η : ℤ) := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_lyubashevskyChallenge_le c j)).trans
        (hS i j)
    _ = ((k * η : ℕ) : ℤ) := by simp

/-- **Completeness up to aborts.** Every answer of the honest prover is accepted, for any
witness with `A S = T`, however large its entries. -/
theorem lyubashevsky_nonAbortComplete :
    (lyubashevsky n m k q γ β).NonAbortComplete fun S y => y.1 * S.map Int.cast = y.2 := by
  intro S y hSy c t z htz
  rw [lyubashevsky_acceptedTranscript] at htz
  rcases (PMF.mem_support_map_iff _ _ _).mp htz with ⟨_ | z', hoz, hsome⟩
  · cases hsome
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    refine lyubashevsky_accepts_some_iff.mpr
      ⟨le_of_some_mem_support_boxReject hoz, mem_intBox_of_some_mem_support_boxReject hoz, ?_⟩
    rw [intCast_comp_sub, intCast_comp_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hSy,
      sub_add_cancel]

/-- **Abort probability.** If the entries of `S` are at most `η` and `k η ≤ β ≤ γ`, then at every
challenge the prover aborts with probability exactly
`1 - ((2 (γ - β) + 1) / (2 γ + 1)) ^ m`. -/
theorem lyubashevsky_acceptedTranscript_none {η : ℕ} (hβ : β ≤ γ) (hη : k * η ≤ β)
    {S : Matrix (Fin m) (Fin k) ℤ} (hS : ∀ i j, |S i j| ≤ η)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) (c : BitString k) :
    (lyubashevsky n m k q γ β).acceptedTranscript S y c none =
      1 - ((2 * (γ - β) + 1 : ℕ) / (2 * γ + 1 : ℝ≥0∞)) ^ m := by
  rw [lyubashevsky_acceptedTranscript, map_optionMap_apply_none,
    boxReject_apply_none hβ (intBox_mono hη (mulVec_lyubashevskyChallenge_mem_intBox hS c)),
    Fintype.card_fin]

/-- **Abort bound.** Under the same hypotheses, the prover aborts with probability at most
`2 m β / (2 γ + 1)` at every challenge. -/
theorem lyubashevsky_acceptedTranscript_none_le {η : ℕ} (hβ : β ≤ γ) (hη : k * η ≤ β)
    {S : Matrix (Fin m) (Fin k) ℤ} (hS : ∀ i j, |S i j| ≤ η)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) (c : BitString k) :
    (lyubashevsky n m k q γ β).acceptedTranscript S y c none ≤ 2 * m * β / (2 * γ + 1) := by
  rw [lyubashevsky_acceptedTranscript, map_optionMap_apply_none]
  simpa only [Fintype.card_fin] using
    boxReject_apply_none_le hβ (intBox_mono hη (mulVec_lyubashevskyChallenge_mem_intBox hS c))

/-- **Special soundness.** From two accepting conversations with a common commitment and
distinct challenges, `lyubashevskyExtract` computes a short integer solution for `[A | T]`
with bound `max (2 (γ - β)) 1`. -/
theorem lyubashevsky_specialSoundness :
    (lyubashevsky n m k q γ β).SpecialSoundness
      (fun u y => SIS.IsSolution (Matrix.fromCols y.1 y.2) (max (2 * (γ - β)) 1) u)
      (lyubashevskyExtract n m k q) := by
  rintro y w c (_ | z) c' (_ | z') hc hz hz'
  · exact absurd hz lyubashevsky_not_accepts_none
  · exact absurd hz lyubashevsky_not_accepts_none
  · exact absurd hz' lyubashevsky_not_accepts_none
  · rw [lyubashevsky_accepts_some_iff] at hz hz'
    refine ⟨fun h => hc (funext fun j => ?_), ?_, ?_⟩
    · have hj := congr_fun h (Sum.inr j)
      simp only [lyubashevskyExtract, Sum.elim_inr, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
        lyubashevskyChallenge] at hj
      cases hcj : c j <;> cases hcj' : c' j <;> simp_all
    · rintro (i | j)
      · simp only [lyubashevskyExtract, Option.getD_some, Sum.elim_inl, Pi.sub_apply]
        calc |z i - z' i| ≤ |z i| + |z' i| := abs_sub _ _
          _ ≤ ((γ - β : ℕ) : ℤ) + ((γ - β : ℕ) : ℤ) :=
              add_le_add (mem_intBox.mp hz.2.1 i) (mem_intBox.mp hz'.2.1 i)
          _ ≤ ((max (2 * (γ - β)) 1 : ℕ) : ℤ) := by push_cast; omega
      · simp only [lyubashevskyExtract, Sum.elim_inr, Pi.sub_apply, lyubashevskyChallenge]
        split_ifs <;> simp
    · rw [InKernelLattice, Matrix.fromCols_mulVec]
      simp only [lyubashevskyExtract, Option.getD_some]
      change y.1 *ᵥ (Int.cast ∘ (z - z')) +
        y.2 *ᵥ (Int.cast ∘ (lyubashevskyChallenge c' - lyubashevskyChallenge c)) = 0
      rw [intCast_comp_sub, intCast_comp_sub, Matrix.mulVec_sub, Matrix.mulVec_sub, hz.2.2, hz'.2.2]
      abel

/-- **Zero knowledge up to aborts.** If `k η ≤ β ≤ γ`, then for every witness in
`lyubashevskyRelation η` and every challenge, `lyubashevskySimulate` has exactly the law of the
prover's published transcripts and aborts. -/
theorem lyubashevsky_nonAbortSpecialHVZK {η : ℕ} (hβ : β ≤ γ) (hη : k * η ≤ β) :
    (lyubashevsky n m k q γ β).NonAbortSpecialHVZK (lyubashevskyRelation η)
      (lyubashevskySimulate n m k q γ β) where
  accepts y c t z h := by
    rcases (PMF.mem_support_map_iff _ _ _).mp h with ⟨_ | z', hoz, hsome⟩
    · cases hsome
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
      exact lyubashevsky_accepts_some_iff.mpr
        ⟨le_of_some_mem_support_boxReject hoz, mem_intBox_of_some_mem_support_boxReject hoz,
          (sub_add_cancel _ _).symm⟩
  acceptedTranscript_eq S y hSy c := by
    rw [lyubashevsky_acceptedTranscript, lyubashevskySimulate,
      boxReject_eq (v' := 0) hβ
        (intBox_mono hη (mulVec_lyubashevskyChallenge_mem_intBox hSy.2 c)) (zero_mem_intBox β)]
    congr 1 with (_ | z) : 1
    · rfl
    · simp only [Option.map_some, intCast_comp_sub, intCast_comp_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, hSy.1]

end Core

/-! ### Homogeneous SIS reductions and Fiat–Shamir with aborts -/

section CoreSignature

open Probability Probability.PMF
open scoped ENNReal _root_.Matrix

section SISReduction

variable {n m k q : ℕ}

/-- **Scalar-challenge SIS reduction.** If `A s = t (mod q)` with `‖s‖∞ ≤ η`, and `v` satisfies
`A v = Δc • t (mod q)` with `‖v‖∞ ≤ B` and `v ≠ Δc • s`, then `v - Δc • s` is a short integer
solution for `A` with bound `B + |Δc| η`. -/
theorem isSISSolution_sub_smul_secret {B η : ℕ}
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {t : Fin n → ZMod q}
    {s v : Fin m → ℤ} {Δc : ℤ}
    (hsA : A *ᵥ (Int.cast ∘ s) = t) (hs : s ∈ intBox (Fin m) η)
    (hvA : A *ᵥ (Int.cast ∘ v) = (Δc : ZMod q) • t) (hv : v ∈ intBox (Fin m) B)
    (hne : v ≠ Δc • s) :
    SIS.IsSolution A (B + Δc.natAbs * η) (v - Δc • s) := by
  refine ⟨sub_ne_zero.mpr hne, fun i => ?_, ?_⟩
  · simp only [Pi.sub_apply, zsmul_eq_mul, Pi.mul_apply]
    calc |v i - Δc * s i| ≤ |v i| + |Δc * s i| := abs_sub _ _
      _ = |v i| + |Δc| * |s i| := by rw [abs_mul]
      _ ≤ (B : ℤ) + |Δc| * (η : ℤ) :=
        add_le_add (mem_intBox.mp hv i)
          (mul_le_mul_of_nonneg_left (mem_intBox.mp hs i) (abs_nonneg Δc))
      _ = ((B + Δc.natAbs * η : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs]
  · have hcast : (Int.cast ∘ (v - Δc • s) : Fin m → ZMod q) =
        (Int.cast ∘ v) - (Δc : ZMod q) • (Int.cast ∘ s) :=
      funext fun i => by simp [Pi.sub_apply, Pi.smul_apply]
    rw [InKernelLattice, hcast, Matrix.mulVec_sub, Matrix.mulVec_smul, hvA, hsA, sub_self]

/-- **Unit-challenge SIS reduction.** When `Δc = 1` (for example with binary challenges), any
`v ≠ s` with `A v = t (mod q)` and `‖v‖∞ ≤ B` yields a short integer solution `v - s` for `A`
with bound `B + η`. -/
theorem isSISSolution_sub_secret {B η : ℕ}
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {t : Fin n → ZMod q}
    {s v : Fin m → ℤ}
    (hsA : A *ᵥ (Int.cast ∘ s) = t) (hs : s ∈ intBox (Fin m) η)
    (hvA : A *ᵥ (Int.cast ∘ v) = t) (hv : v ∈ intBox (Fin m) B)
    (hne : v ≠ s) :
    SIS.IsSolution A (B + η) (v - s) := by
  simpa using isSISSolution_sub_smul_secret (Δc := 1) hsA hs (by simpa using hvA) hv
    (by simpa using hne)

/-- Fold an extracted kernel vector `u : Fin m ⊕ Fin k → ℤ` of `[A | T]` into a kernel vector of
`A` using the secret witness `S : Matrix (Fin m) (Fin k) ℤ` satisfying `A S = T`. -/
def extractSISFromRelaxedWitness (S : Matrix (Fin m) (Fin k) ℤ)
    (u : Fin m ⊕ Fin k → ℤ) : Fin m → ℤ :=
  (u ∘ Sum.inl) + S *ᵥ (u ∘ Sum.inr)

/-- Extract a homogeneous `A`-kernel candidate directly from a secret key `S` and two transcripts
`(c, z)` and `(c', z')`: `(z - z') + S (ĉ' - ĉ) = (z - z') - S (ĉ - ĉ')`. -/
def extractSISFromTwoTranscripts (S : Matrix (Fin m) (Fin k) ℤ)
    (c : BitString k) (z : Option (Fin m → ℤ))
    (c' : BitString k) (z' : Option (Fin m → ℤ)) : Fin m → ℤ :=
  (z.getD 0 - z'.getD 0) + S *ᵥ (lyubashevskyChallenge c' - lyubashevskyChallenge c)

/-- `extractSISFromTwoTranscripts` is `extractSISFromRelaxedWitness` applied to
`lyubashevskyExtract`. -/
@[simp] theorem extractSISFromRelaxedWitness_lyubashevskyExtract
    (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (w : Fin n → ZMod q) (c : BitString k) (z : Option (Fin m → ℤ))
    (c' : BitString k) (z' : Option (Fin m → ℤ)) :
    extractSISFromRelaxedWitness S (lyubashevskyExtract n m k q y w c z c' z') =
      extractSISFromTwoTranscripts S c z c' z' :=
  rfl

/-- Equivalent subtraction form `(z - z') - S (ĉ - ĉ')` for `extractSISFromTwoTranscripts`. -/
theorem extractSISFromTwoTranscripts_eq_sub (S : Matrix (Fin m) (Fin k) ℤ)
    (c : BitString k) (z : Option (Fin m → ℤ))
    (c' : BitString k) (z' : Option (Fin m → ℤ)) :
    extractSISFromTwoTranscripts S c z c' z' =
      (z.getD 0 - z'.getD 0) - S *ᵥ (lyubashevskyChallenge c - lyubashevskyChallenge c') := by
  simp only [extractSISFromTwoTranscripts, sub_eq_add_neg, ← Matrix.mulVec_neg, neg_add_rev,
    neg_neg]

/-- If `A S = T (mod q)` and `[A | T] u = 0 (mod q)`, then `extractSISFromRelaxedWitness S u` lies
in the kernel of `A` modulo `q`. -/
theorem mulVec_extractSISFromRelaxedWitness_eq_zero
    {S : Matrix (Fin m) (Fin k) ℤ}
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)}
    {u : Fin m ⊕ Fin k → ℤ}
    (hSy : y.1 * S.map Int.cast = y.2)
    (hu : Matrix.fromCols y.1 y.2 *ᵥ (Int.cast ∘ u) = 0) :
    y.1 *ᵥ (Int.cast ∘ extractSISFromRelaxedWitness S u) = 0 := by
  have hadd : (Int.cast ∘ extractSISFromRelaxedWitness S u : Fin m → ZMod q) =
      (Int.cast ∘ (u ∘ Sum.inl)) + S.map Int.cast *ᵥ (Int.cast ∘ (u ∘ Sum.inr)) := by
    ext i
    simpa [extractSISFromRelaxedWitness] using
      RingHom.map_mulVec (Int.castRingHom (ZMod q)) S (u ∘ Sum.inr) i
  rw [hadd, Matrix.mulVec_add, Matrix.mulVec_mulVec, hSy, ← hu, Matrix.fromCols_mulVec]
  rfl

/-- Sup-norm bound on `S *ᵥ v` when the entries of `S` are at most `η` and the entries of `v` are
at most `1`. -/
private theorem abs_mulVec_le_of_abs_le_one {η : ℕ} {S : Matrix (Fin m) (Fin k) ℤ}
    (hS : ∀ i j, |S i j| ≤ η) {v : Fin k → ℤ} (hv : ∀ j, |v j| ≤ 1) (i : Fin m) :
    |(S *ᵥ v) i| ≤ k * η := by
  calc |(S *ᵥ v) i| = |∑ j, S i j * v j| := rfl
    _ ≤ ∑ j, |S i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, (η : ℤ) := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hv j)).trans (hS i j)
    _ = ((k * η : ℕ) : ℤ) := by simp

/-- **Homogeneous SIS solution from a relaxed witness.** If `S` is a secret key for `y = (A, T)`
with entry bound `η`, and `u` is a kernel vector of `[A | T]` with `‖u_inl‖∞ ≤ B`,
`‖u_inr‖∞ ≤ 1`, and `u_inl + S u_inr ≠ 0`, then `extractSISFromRelaxedWitness S u` is a short
integer solution for `A` with bound `B + k η`. -/
theorem isSISSolution_extractSISFromRelaxedWitness {B η : ℕ}
    {S : Matrix (Fin m) (Fin k) ℤ}
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)}
    {u : Fin m ⊕ Fin k → ℤ}
    (hSy : lyubashevskyRelation η S y)
    (hu : Matrix.fromCols y.1 y.2 *ᵥ (Int.cast ∘ u) = 0)
    (hinl : ∀ i, |u (Sum.inl i)| ≤ B)
    (hinr : ∀ j, |u (Sum.inr j)| ≤ 1)
    (hne : extractSISFromRelaxedWitness S u ≠ 0) :
    SIS.IsSolution y.1 (B + k * η) (extractSISFromRelaxedWitness S u) := by
  refine ⟨hne, fun i => ?_, mulVec_extractSISFromRelaxedWitness_eq_zero hSy.1 hu⟩
  simp only [extractSISFromRelaxedWitness, Pi.add_apply, Function.comp_apply]
  calc |u (Sum.inl i) + (S *ᵥ (u ∘ Sum.inr)) i|
      ≤ |u (Sum.inl i)| + |(S *ᵥ (u ∘ Sum.inr)) i| := abs_add_le _ _
    _ ≤ (B : ℤ) + ((k * η : ℕ) : ℤ) :=
      add_le_add (hinl i) (abs_mulVec_le_of_abs_le_one hSy.2 hinr i)
    _ = ((B + k * η : ℕ) : ℤ) := by push_cast; rfl

/-- **Lyubashevsky forking to homogeneous SIS.** Given a statement `y = (A, T)` with secret witness
`S` in `lyubashevskyRelation η S y` and two accepting transcripts `(w, c, some z)` and
`(w, c', some z')` of `lyubashevsky n m k q γ β`, if the response difference `z - z'` differs from
the secret's response difference `S (ĉ - ĉ')`, then `extractSISFromTwoTranscripts` produces a short
integer solution for `A` with bound `2 (γ - β) + k η`. -/
theorem lyubashevskyForkToSIS {γ β η : ℕ}
    {S : Matrix (Fin m) (Fin k) ℤ}
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)}
    {w : Fin n → ZMod q} {c c' : BitString k} {z z' : Fin m → ℤ}
    (hSy : lyubashevskyRelation η S y)
    (hz : (lyubashevsky n m k q γ β).Accepts y w c (some z))
    (hz' : (lyubashevsky n m k q γ β).Accepts y w c' (some z'))
    (hne : z - z' ≠ S *ᵥ (lyubashevskyChallenge c - lyubashevskyChallenge c')) :
    SIS.IsSolution y.1 (2 * (γ - β) + k * η)
      (extractSISFromTwoTranscripts S c (some z) c' (some z')) := by
  rw [lyubashevsky_accepts_some_iff] at hz hz'
  rw [← extractSISFromRelaxedWitness_lyubashevskyExtract S y w]
  refine isSISSolution_extractSISFromRelaxedWitness hSy ?_ (fun i => ?_) (fun j => ?_) ?_
  · rw [Matrix.fromCols_mulVec]
    have hsub {k'} (a b : Fin k' → ℤ) :
        (Int.cast ∘ (a - b) : Fin k' → ZMod q) = Int.cast ∘ a - Int.cast ∘ b :=
      funext fun _ => Int.cast_sub _ _
    simp only [lyubashevskyExtract, Option.getD_some]
    change y.1 *ᵥ (Int.cast ∘ (z - z')) + y.2 *ᵥ
      (Int.cast ∘ (lyubashevskyChallenge c' - lyubashevskyChallenge c)) = 0
    rw [hsub, hsub, Matrix.mulVec_sub, Matrix.mulVec_sub, hz.2.2, hz'.2.2]
    abel
  · simp only [lyubashevskyExtract, Option.getD_some, Sum.elim_inl, Pi.sub_apply]
    calc |z i - z' i| ≤ |z i| + |z' i| := abs_sub _ _
      _ ≤ ((γ - β : ℕ) : ℤ) + ((γ - β : ℕ) : ℤ) :=
        add_le_add (mem_intBox.mp hz.2.1 i) (mem_intBox.mp hz'.2.1 i)
      _ = ((2 * (γ - β) : ℕ) : ℤ) := by push_cast; ring
  · simp only [lyubashevskyExtract, Sum.elim_inr, Pi.sub_apply, lyubashevskyChallenge]
    split_ifs <;> simp
  · rw [extractSISFromRelaxedWitness_lyubashevskyExtract, extractSISFromTwoTranscripts_eq_sub,
      Option.getD_some, Option.getD_some]
    exact sub_ne_zero.mpr hne

end SISReduction

section Identification

variable {n m k q : ℕ}

/-- Key generation for Lyubashevsky's identification and signature schemes: draw a uniform matrix
`A ∈ ℤ_q^{n×m}` and `k` independent columns of `S` uniformly from `[-η, η]^m`, and set `T = A S`. -/
noncomputable def lyubashevskyKeyGen (n m k q η : ℕ) [NeZero q] :
    PMF (Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
  let cols ← PMF.iid (uniformOfFinset (intBox (Fin m) η) (intBox_nonempty η)) k
  let S : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun i j => cols j i
  return (S, (A, A * S.map Int.cast))

/-- Every key pair produced by `lyubashevskyKeyGen` satisfies `lyubashevskyRelation η`. -/
theorem mem_support_lyubashevskyKeyGen [NeZero q] {η : ℕ}
    {key : Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))}
    (h : key ∈ (lyubashevskyKeyGen n m k q η).support) :
    lyubashevskyRelation η key.1 key.2 := by
  supp_cases h [lyubashevskyKeyGen] with ⟨A, cols, hcols, rfl⟩
  refine ⟨rfl, fun i j => ?_⟩
  have hj := (PMF.mem_support_iid_iff _ _).mp hcols j
  rw [mem_support_uniformOfFinset_iff, mem_intBox] at hj
  simpa using hj i

/-- Concrete bound (19.18) for Lyubashevsky's identification protocol at one choice of
parameters, a step toward [BonehShoup2023], Theorem 19.14, p. 783, not the cited result. For any
key generator and direct impersonator `A`, the impersonator's success probability against
`lyubashevsky n m k q γ β` is at most `1 / 2 ^ k + √ε'`, where `ε'` is the probability that the
rewinding extractor `A.rewind (lyubashevskyExtract n m k q)` finds a short integer solution for
`[A | T]` with bound `max (2 (γ - β)) 1`.

Theorem 19.14 states that this extractor is efficient, running in about twice the impersonator's
time, and concludes security against direct attacks for every efficient impersonator when the key
generator is one-way. This lemma has no efficiency claim for the extractor, fixes `n`, `m`, `k`,
`q`, `γ` and `β` rather than a parameter family, and applies no hardness assumption; the
one-wayness it would need is for the relaxed relation of short kernel vectors of `[A | T]`, not
SIS for `A`. The asymptotic theorem is open (#5293); the library has none for this protocol. A
uniform strict-PPT rewinding extractor for the protocol family `lyubashevskyFamily` exists
separately (`isPPTOn_lyubashevskyKnowledgeExtractor`). -/
theorem lyubashevsky_succProbability_directAttack_le {γ β : ℕ}
    (keyGen : PMF (Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))))
    (A : Impersonator
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
      (Fin n → ZMod q) (BitString k) (Option (Fin m → ℤ))) :
    (Game.succProbability ((lyubashevsky n m k q γ β).directAttack keyGen A) : ℝ) ≤
      1 / 2 ^ k + √(Game.succProbability
        (oneWayGame (keyGen.map fun key => ((0 : Fin m ⊕ Fin k → ℤ), key.2))
          (fun u y => SIS.IsSolution (Matrix.fromCols y.1 y.2) (max (2 * (γ - β)) 1) u)
          (A.rewind (lyubashevskyExtract n m k q)))) := by
  let P' : SigmaProtocol (Fin m ⊕ Fin k → ℤ)
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
      (Fin n → ZMod q) (BitString k) (Option (Fin m → ℤ)) :=
    { State := Fin m → ℤ
      commit := fun _ y => (lyubashevsky n m k q γ β).commit 0 y
      respond := fun _ y r c => (lyubashevsky n m k q γ β).respond 0 y r c
      verify := (lyubashevsky n m k q γ β).verify }
  have hP' : P'.SpecialSoundness
      (fun u y => SIS.IsSolution (Matrix.fromCols y.1 y.2) (max (2 * (γ - β)) 1) u)
      (lyubashevskyExtract n m k q) := lyubashevsky_specialSoundness
  have hdir : (lyubashevsky n m k q γ β).directAttack keyGen A =
      P'.directAttack (keyGen.map fun key => ((0 : Fin m ⊕ Fin k → ℤ), key.2)) A := by
    simp only [directAttack, P', PMF.monad_bind_eq_bind, PMF.bind_map]
    rfl
  rw [hdir]
  simpa [Fintype.card_pi, Fintype.card_bool] using succProbability_directAttack_le
    (hP'.specialSoundOn (keyGen.map fun key => ((0 : Fin m ⊕ Fin k → ℤ), key.2))) A

end Identification

section FiatShamirWithAborts

universe u
variable {X Y T C Z M : Type u}

variable {n m k q γ β : ℕ} {M : Type}

/-- Single signing attempt for Lyubashevsky's lattice signature scheme. -/
noncomputable def lyubashevskySignAttempt (n m k q γ β : ℕ)
    (h : M × (Fin n → ZMod q) → BitString k)
    (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (msg : M) : PMF (Option ((Fin n → ZMod q) × (Fin m → ℤ))) :=
  fsAbortSignAttempt (lyubashevsky n m k q γ β) h S y msg

/-- Bounded `K`-attempt signing for Lyubashevsky's lattice signature scheme. -/
noncomputable def lyubashevskySignBounded (n m k q γ β : ℕ)
    (h : M × (Fin n → ZMod q) → BitString k) (K : ℕ)
    (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (msg : M) : PMF (Option ((Fin n → ZMod q) × (Fin m → ℤ))) :=
  fsAbortSignBounded (lyubashevsky n m k q γ β) h K S y msg

/-- Verification of a Lyubashevsky signature `(w, z)` on `msg` under random oracle `h`. -/
noncomputable def lyubashevskyVerifySig (n m k q γ β : ℕ)
    (h : M × (Fin n → ZMod q) → BitString k)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (msg : M) (sig : (Fin n → ZMod q) × (Fin m → ℤ)) : Bool :=
  fsAbortVerify (lyubashevsky n m k q γ β) h y msg sig

/-- Every non-aborting single attempt of `lyubashevskySignAttempt` produces a valid signature. -/
theorem lyubashevskyVerifySig_of_lyubashevskySignAttempt_eq_some
    (h : M × (Fin n → ZMod q) → BitString k)
    {S : Matrix (Fin m) (Fin k) ℤ}
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)}
    (hSy : y.1 * S.map Int.cast = y.2) {msg : M}
    {sig : (Fin n → ZMod q) × (Fin m → ℤ)}
    (hsig : some sig ∈ (lyubashevskySignAttempt n m k q γ β h S y msg).support) :
    lyubashevskyVerifySig n m k q γ β h y msg sig = true :=
  fsAbortVerify_of_fsAbortSignAttempt_eq_some lyubashevsky_nonAbortComplete h hSy hsig

/-- Every signature output by `lyubashevskySignBounded` verifies. -/
theorem lyubashevskyVerifySig_of_lyubashevskySignBounded_eq_some
    (h : M × (Fin n → ZMod q) → BitString k) {K : ℕ}
    {S : Matrix (Fin m) (Fin k) ℤ}
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)}
    (hSy : y.1 * S.map Int.cast = y.2) {msg : M}
    {sig : (Fin n → ZMod q) × (Fin m → ℤ)}
    (hsig : some sig ∈ (lyubashevskySignBounded n m k q γ β h K S y msg).support) :
    lyubashevskyVerifySig n m k q γ β h y msg sig = true :=
  fsAbortVerify_of_fsAbortSignBounded_eq_some lyubashevsky_nonAbortComplete h hSy hsig

/-- Abort probability of `K`-attempt Lyubashevsky signing. -/
theorem lyubashevskySignBounded_apply_none
    (h : M × (Fin n → ZMod q) → BitString k) (K : ℕ)
    (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (msg : M) :
    lyubashevskySignBounded n m k q γ β h K S y msg none =
      (lyubashevskySignAttempt n m k q γ β h S y msg none) ^ K :=
  fsAbortSignBounded_apply_none (lyubashevsky n m k q γ β) h K S y msg

/-- **Forking extraction for Lyubashevsky signatures (relaxed `[A | T]` relation).** Two valid
Lyubashevsky signatures `(w, z₁)` and `(w, z₂)` on the same commitment `w` with distinct
random-oracle challenges `h₁ (msg₁, w) ≠ h₂ (msg₂, w)` yield a short integer solution for
`[A | T]` with bound `max (2 (γ - β)) 1`. -/
theorem lyubashevskySignatureForkToRelaxedSIS
    {h₁ h₂ : M × (Fin n → ZMod q) → BitString k}
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)}
    {msg₁ msg₂ : M} {w : Fin n → ZMod q} {z₁ z₂ : Fin m → ℤ}
    (hc : h₁ (msg₁, w) ≠ h₂ (msg₂, w))
    (hv₁ : lyubashevskyVerifySig n m k q γ β h₁ y msg₁ (w, z₁) = true)
    (hv₂ : lyubashevskyVerifySig n m k q γ β h₂ y msg₂ (w, z₂) = true) :
    SIS.IsSolution (Matrix.fromCols y.1 y.2) (max (2 * (γ - β)) 1)
      (lyubashevskyExtract n m k q y w (h₁ (msg₁, w)) (some z₁) (h₂ (msg₂, w)) (some z₂)) :=
  fsAbortForkExtract lyubashevsky_specialSoundness hc hv₁ hv₂

/-- **Forking extraction for Lyubashevsky signatures (homogeneous `A` SIS relation).** When `y`
has a secret key `S` in `lyubashevskyRelation η S y`, two valid signatures `(w, z₁)` and `(w, z₂)`
whose response difference `z₁ - z₂` differs from `S (ĉ₁ - ĉ₂)` yield a short integer solution for
`y.1` (`A`) with bound `2 (γ - β) + k η`. -/
theorem lyubashevskySignatureForkToSIS {η : ℕ}
    {h₁ h₂ : M × (Fin n → ZMod q) → BitString k}
    {S : Matrix (Fin m) (Fin k) ℤ}
    {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)}
    {msg₁ msg₂ : M} {w : Fin n → ZMod q} {z₁ z₂ : Fin m → ℤ}
    (hSy : lyubashevskyRelation η S y)
    (hv₁ : lyubashevskyVerifySig n m k q γ β h₁ y msg₁ (w, z₁) = true)
    (hv₂ : lyubashevskyVerifySig n m k q γ β h₂ y msg₂ (w, z₂) = true)
    (hne : z₁ - z₂ ≠
      S *ᵥ (lyubashevskyChallenge (h₁ (msg₁, w)) - lyubashevskyChallenge (h₂ (msg₂, w)))) :
    SIS.IsSolution y.1 (2 * (γ - β) + k * η)
      (extractSISFromTwoTranscripts S (h₁ (msg₁, w)) (some z₁) (h₂ (msg₂, w)) (some z₂)) :=
  lyubashevskyForkToSIS hSy hv₁ hv₂ hne

end FiatShamirWithAborts

end CoreSignature

end Cslib.Crypto.Protocols.SigmaProtocol

end

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

/-! ### Average-key cache-hit bounds for box commitments -/

section Commitment

open Probability Probability.PMF
open scoped _root_.Matrix ENNReal NNReal Cslib.Probability.PMF

private theorem uniform_shift_lookup_le {M D : Type} [DecidableEq M] {n q : ℕ} [NeZero q]
    (msg : M) (cache : List ((M × (Fin n → ZMod q)) × D)) (shift : Fin n → ZMod q) :
    ((PMF.uniformOfFintype (Fin n → ZMod q)).map
      (fun w => (cache.lookup (msg, w - shift)).isSome)) true ≤
      cache.length / (q : ℝ≥0∞) ^ n := by
  classical
  let targets := cache.map fun p => p.1.2 + shift
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (show _ ≤ (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure {w | w ∈ targets} from
    (PMF.uniformOfFintype _).toOuterMeasure.mono fun w hw => ?_).trans
    (by simpa [targets, Fintype.card_fun, div_eq_mul_inv] using
      toOuterMeasure_uniformOfFintype_mem_list_le (α := Fin n → ZMod q) targets)
  obtain ⟨p, hp, he⟩ := List.lookup_isSome_iff.mp hw
  exact List.mem_map.mpr ⟨p, hp, (sub_eq_iff_eq_add.mp (congrArg Prod.snd (eq_of_beq he))).symm⟩

private theorem intBox_shift_lookup_le {Ω M D : Type} [DecidableEq M]
    (n m q r Q : ℕ) [Fact q.Prime] (hr : 2 * r < q)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω) (msg : Ω → M)
    (cache : Ω → List ((M × (Fin n → ZMod q)) × D))
    (shift : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Fin n → ZMod q)
    (hcache : ∀ A h, h ∈ (H A).support → (cache h).length ≤ Q) :
    (do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let y ← uniformOfFinset (intBox (Fin m) r) (intBox_nonempty r)
      return (cache h).lookup (msg h, A *ᵥ (Int.cast ∘ y) - shift A h) |>.isSome) true ≤
        Q / (q : ℝ≥0∞) ^ n +
          ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * r + 1 : ℕ) : ℝ) ^ m) / 2) := by
  classical
  let real := (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
    (uniformOfFinset (intBox (Fin m) r) (intBox_nonempty r)).map
      (fun y => (A, A *ᵥ (Int.cast ∘ y)))
  let ideal := (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
    (PMF.uniformOfFintype (Fin n → ZMod q)).map (A, ·)
  let test := fun aw : Matrix (Fin n) (Fin m) (ZMod q) × (Fin n → ZMod q) =>
    (H aw.1).map (fun h => (cache h).lookup (msg h, aw.2 - shift aw.1 h) |>.isSome)
  have hc : CloseTo real ideal
      (ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * r + 1 : ℕ) : ℝ) ^ m) / 2)) :=
    closeTo_of_dist_le_ofReal (dist_intBox_mulVec_le n m q r hr)
  have hreal : real.bind test = (do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let y ← uniformOfFinset (intBox (Fin m) r) (intBox_nonempty r)
      return (cache h).lookup (msg h, A *ᵥ (Int.cast ∘ y) - shift A h) |>.isSome) := by
    pmf_swap
  have hideal : ideal.bind test = (do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let w ← PMF.uniformOfFintype (Fin n → ZMod q)
      return (cache h).lookup (msg h, w - shift A h) |>.isSome) := by
    pmf_swap
  have hi : (ideal.bind test) true ≤ Q / (q : ℝ≥0∞) ^ n := by
    rw [hideal]
    apply bind_apply_le_on_support
    intro A _
    apply bind_apply_le_on_support
    intro h hh
    refine (uniform_shift_lookup_le (msg h) (cache h) (shift A h)).trans ?_
    gcongr
    exact_mod_cast hcache A h hh
  have h := (hc.bind_left test) {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton, hreal] at h
  exact h.trans (add_le_add hi le_rfl)

/-- A fresh honest commitment hits a previously chosen cache with this average-key bound.
The event includes attempts whose later response aborts. The history may depend arbitrarily on
the public matrix, but it is sampled before the fresh commitment coins. -/
theorem lyubashevsky_commit_lookup_le {Ω M D : Type} [DecidableEq M]
    (n m k q γ β Q : ℕ) [Fact q.Prime] (hγ : 2 * γ < q)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × D))
    (hcache : ∀ A h, h ∈ (H A).support → (cache h).length ≤ Q) :
    (do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let view ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
      return (cache h).lookup (msg h, view.1) |>.isSome) true ≤
        Q / (q : ℝ≥0∞) ^ n +
          ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2) := by
  simpa only [pmf_norm, lyubashevsky, sub_zero] using
      intBox_shift_lookup_le n m q γ Q hγ H msg cache (fun _ _ => 0) hcache

/-- The existing simulator's published commitment hits a cache with the exact acceptance factor
times the inner-box bound. `none` contributes no published commitment. This does not justify
removing attempted queries from a real aborting signer's cache. -/
theorem lyubashevskySimulate_lookup_le {Ω M D : Type} [DecidableEq M]
    (n m k q γ β Q : ℕ) [Fact q.Prime] (hβ : β ≤ γ) (hγ : 2 * (γ - β) < q)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (challenge : Ω → BitString k) (msg : Ω → M)
    (cache : Ω → List ((M × (Fin n → ZMod q)) × D))
    (hcache : ∀ A h, h ∈ (H A).support → (cache h).length ≤ Q) :
    (do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let view ← lyubashevskySimulate n m k q γ β (A, T A h) (challenge h)
      return view.any (fun wz : (Fin n → ZMod q) × (Fin m → ℤ) =>
        (cache h).lookup (msg h, wz.1) |>.isSome)) true ≤
        ((2 * (γ - β) + 1 : ℕ) / (2 * γ + 1 : ℝ≥0∞)) ^ m *
          (Q / (q : ℝ≥0∞) ^ n + ENNReal.ofReal
            (Real.sqrt ((q : ℝ) ^ n / ((2 * (γ - β) + 1 : ℕ) : ℝ) ^ m) / 2)) := by
  classical
  let mass : ℝ≥0∞ := ((2 * (γ - β) + 1 : ℕ) / (2 * γ + 1 : ℝ≥0∞)) ^ m
  let shift := fun A h => T A h *ᵥ (Int.cast ∘ lyubashevskyChallenge (challenge h))
  let inner := uniformOfFinset (intBox (Fin m) (γ - β)) (intBox_nonempty (γ - β))
  have hpoint (A : Matrix (Fin n) (Fin m) (ZMod q)) (h : Ω) :
      ((lyubashevskySimulate n m k q γ β (A, T A h) (challenge h)).map
        (fun view => view.any (fun wz => (cache h).lookup (msg h, wz.1) |>.isSome))) true =
      mass * (inner.map (fun z =>
        (cache h).lookup (msg h, A *ᵥ (Int.cast ∘ z) - shift A h) |>.isSome)) true := by
    rw [lyubashevskySimulate, PMF.map_comp]
    change ((boxReject (Fin m) γ β 0).bind _) true = _
    rw [bind_option_apply_of_some (boxReject (Fin m) γ β 0) inner mass (fun z => by
      simpa only [mass, inner, Fintype.card_fin] using
        boxReject_apply_some hβ (zero_mem_intBox β) z)]
    simp [PMF.map, shift]
  calc
    _ = mass * (do
        let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
        let h ← H A
        let z ← inner
        return (cache h).lookup (msg h, A *ᵥ (Int.cast ∘ z) - shift A h) |>.isSome) true := by
      change ((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
        (H A).bind fun h => (lyubashevskySimulate n m k q γ β (A, T A h) (challenge h)).map
          (fun view => view.any (fun wz => (cache h).lookup (msg h, wz.1) |>.isSome))) true =
        mass * ((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
          (H A).bind fun h => inner.map (fun z =>
            (cache h).lookup (msg h, A *ᵥ (Int.cast ∘ z) - shift A h) |>.isSome)) true
      simp only [PMF.bind_apply, hpoint]
      simp_rw [mul_left_comm _ mass, ← ENNReal.tsum_mul_left]
      simp only [mul_left_comm]
    _ ≤ _ := by
      gcongr
      exact intBox_shift_lookup_le n m q (γ - β) Q hγ H msg cache shift hcache

end Commitment

/-! ### Signing failure uniformly over deterministic hashes -/

section Failure

open Probability Probability.PMF
open scoped ENNReal _root_.Matrix

/-- An inner randomness vector succeeds even when the hash chooses a challenge from its
commitment. The public-key relation is unnecessary for this availability estimate. -/
theorem lyubashevskySignAttempt_none_le {n m k q γ β η : ℕ} {M : Type}
    (hβ : 2 * β ≤ γ) (hη : k * η ≤ β)
    {S : Matrix (Fin m) (Fin k) ℤ} (hS : ∀ i j, |S i j| ≤ η)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (hash : M × (Fin n → ZMod q) → BitString k) (msg : M) :
    lyubashevskySignAttempt n m k q γ β hash S y msg none ≤
      4 * m * β / (2 * γ + 1 : ℝ≥0∞) := by
  have hsmall (r : Fin m → ℤ) (hr : r ∈ intBox (Fin m) (γ - 2 * β)) :
      r + S *ᵥ lyubashevskyChallenge (hash (msg, y.1 *ᵥ (Int.cast ∘ r))) ∈
        intBox (Fin m) (γ - β) := by
    have hv := intBox_mono hη
      (mulVec_lyubashevskyChallenge_mem_intBox hS (hash (msg, y.1 *ᵥ (Int.cast ∘ r))))
    simp only [mem_intBox] at hr hv ⊢
    intro i
    calc
      |(r + S *ᵥ lyubashevskyChallenge (hash (msg, y.1 *ᵥ (Int.cast ∘ r)))) i| ≤
          |r i| + |(S *ᵥ lyubashevskyChallenge (hash (msg, y.1 *ᵥ (Int.cast ∘ r)))) i| :=
        abs_add_le _ _
      _ ≤ (γ - 2 * β : ℕ) + (β : ℤ) := add_le_add (hr i) (hv i)
      _ = (γ - β : ℕ) := by omega
  have hcompare : lyubashevskySignAttempt n m k q γ β hash S y msg none ≤
      boxReject (Fin m) γ (2 * β) 0 none := by
    rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton]
    simp only [lyubashevskySignAttempt, fsAbortSignAttempt, lyubashevsky, PMF.map_comp,
      boxReject, shiftReject, PMF.toOuterMeasure_map_apply]
    refine MeasureTheory.measure_mono fun r hr => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply,
      fsAbortSignStep, add_zero, hβ, ↓reduceIte] at hr ⊢
    by_contra hn
    have hβ' : β ≤ γ := by omega
    simp [hβ', hsmall r (by simpa using hn)] at hr
  refine hcompare.trans ?_
  simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_left_comm,
    mul_comm, show (2 * 2 : ℝ≥0∞) = 4 by norm_num] using
    boxReject_apply_none_le hβ (zero_mem_intBox (ι := Fin m) (2 * β))

/-- Across `K` independent signing attempts under any commitment-dependent deterministic hash
`h`, `lyubashevskySignBounded` aborts with probability at most `(4 * m * β / (2 * γ + 1)) ^ K`
whenever `2 * β ≤ γ`, `k * η ≤ β`, and `|S i j| ≤ η`. -/
theorem lyubashevskySignBounded_apply_none_le {n m k q γ β η : ℕ} {M : Type}
    (hβ : 2 * β ≤ γ) (hη : k * η ≤ β)
    {S : Matrix (Fin m) (Fin k) ℤ} (hS : ∀ i j, |S i j| ≤ η)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (h : M × (Fin n → ZMod q) → BitString k) (K : ℕ) (msg : M) :
    lyubashevskySignBounded n m k q γ β h K S y msg none ≤
      (4 * m * β / (2 * γ + 1 : ℝ≥0∞)) ^ K := by
  rw [lyubashevskySignBounded_apply_none]
  exact pow_le_pow_left (lyubashevskySignAttempt_none_le hβ hη hS y h msg) K

end Failure

/-! ### Nonzero SIS extraction from public-key-only lattice forks -/

section Extraction

open Probability Probability.PMF
open scoped ENNReal _root_.Matrix

/-- A public-key-only randomized kernel predicts the difference of two secret responses at
unequal binary challenges with probability at most `k * q^n / (2η+1)^m`. The matrix is arbitrary;
no rank, primality, entropy, or simulator premise is required. -/
theorem lyubashevsky_predict_difference_le {n m k q η : ℕ} [NeZero q] {Ω : Type}
    (A : Matrix (Fin n) (Fin m) (ZMod q))
    (kernel : Matrix (Fin n) (Fin k) (ZMod q) → PMF Ω)
    (c c' : Ω → BitString k) (difference : Ω → Fin m → ℤ) :
    ((iid (uniformOfFinset (intBox (Fin m) η) (intBox_nonempty η)) k).bind fun cols =>
      let S : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun i j => cols j i
      (kernel (A * S.map Int.cast)).map fun out =>
        decide (c out ≠ c' out ∧
          difference out = S *ᵥ (lyubashevskyChallenge (c out) -
            lyubashevskyChallenge (c' out)))) true ≤
      k * (q : ℝ≥0∞) ^ n / (2 * η + 1) ^ m := by
  classical
  let Box := ↥(intBox (Fin m) η)
  let _ : Nonempty Box := (intBox_nonempty η).to_subtype
  let secrets (values : Fin k → Box) : Matrix (Fin m) (Fin k) ℤ :=
    Matrix.of fun i j => (values j).val i
  let observe (x : Box) := A *ᵥ (Int.cast ∘ x.val)
  let publicKey (values : Fin k → Fin n → ZMod q) : Matrix (Fin n) (Fin k) (ZMod q) :=
    Matrix.of fun i j => values j i
  let delta (out : Ω) := lyubashevskyChallenge (c out) - lyubashevskyChallenge (c' out)
  let joint : PMF ((Fin k → Box) × Ω) := do
    let values ← uniformOfFintype (Fin k → Box)
    let out ← kernel (publicKey (observe ∘ values))
    return (values, out)
  have hsource : iid (uniformOfFinset (intBox (Fin m) η) (intBox_nonempty η)) k =
      (uniformOfFintype (Fin k → Box)).map (fun values j => (values j).val) := by
    rw [← uniformOfFintype_finset_map_val (intBox (Fin m) η), iid_map,
      iid_uniformOfFintype]
  have hkey (values : Fin k → Box) :
      A * (secrets values).map Int.cast = publicKey (observe ∘ values) := rfl
  have hcoord (j : Fin k) :
      (joint.map fun pair => decide (c pair.2 j ≠ c' pair.2 j ∧
        difference pair.2 = secrets pair.1 *ᵥ delta pair.2)) true ≤
        (q : ℝ≥0∞) ^ n / (2 * η + 1) ^ m := by
    have h := uniform_bind_le_div_of_coordinate_subsingleton observe
      (fun values => kernel (publicKey values))
      (fun values out => c out j ≠ c' out j ∧ difference out = secrets values *ᵥ delta out)
      j (fun values out a ha b hb => ?_)
    · simpa [joint, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
        Function.comp_def, Box, Fintype.card_pi, card_intBox] using h
    refine Subtype.ext (funext fun i => ?_)
    have heq : (secrets (Function.update values j a) -
        secrets (Function.update values j b)) *ᵥ delta out = 0 := by
      rw [Matrix.sub_mulVec, ← ha.2, ← hb.2, sub_self]
    have hi := congrFun heq i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, secrets] at hi
    rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Function.update_of_ne hj'])
      (by simp)] at hi
    have hd : delta out j ≠ 0 := by
      cases hc : c out j <;> cases hc' : c' out j <;>
        simp_all [delta, lyubashevskyChallenge]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [secrets] using hi)).resolve_right hd)
  rw [hsource, PMF.bind_map]
  change ((uniformOfFintype (Fin k → Box)).bind fun values =>
    (kernel (A * (secrets values).map Int.cast)).map fun out =>
      decide (c out ≠ c' out ∧ difference out = secrets values *ᵥ delta out)) true ≤ _
  simp only [hkey]
  suffices h : (joint.map fun pair => decide (c pair.2 ≠ c' pair.2 ∧
      difference pair.2 = secrets pair.1 *ᵥ delta pair.2)) true ≤
        k * (q : ℝ≥0∞) ^ n / (2 * η + 1) ^ m by
    simpa only [joint, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map, PMF.bind_pure, PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def] using h
  rw [Probability.PMF.map_decide_apply_true]
  calc
    _ ≤ joint.toOuterMeasure (⋃ j : Fin k, {pair | c pair.2 j ≠ c' pair.2 j ∧
        difference pair.2 = secrets pair.1 *ᵥ delta pair.2}) :=
      by
        refine MeasureTheory.measure_mono ?_
        rintro pair ⟨h1, h2⟩
        exact Set.mem_iUnion.mpr <| (Function.ne_iff.mp h1).imp fun _ hj => ⟨hj, h2⟩
    _ ≤ ∑' j : Fin k, joint.toOuterMeasure {pair | c pair.2 j ≠ c' pair.2 j ∧
        difference pair.2 = secrets pair.1 *ᵥ delta pair.2} := MeasureTheory.measure_iUnion_le _
    _ = ∑ j : Fin k, (joint.map fun pair => decide (c pair.2 j ≠ c' pair.2 j ∧
        difference pair.2 = secrets pair.1 *ᵥ delta pair.2)) true := by
      simp only [tsum_fintype, Probability.PMF.map_decide_apply_true]
    _ ≤ ∑ _j : Fin k, (q : ℝ≥0∞) ^ n / (2 * η + 1) ^ m :=
      Finset.sum_le_sum fun j _ => hcoord j
    _ = _ := by simp [div_eq_mul_inv, mul_assoc]

/-- Accepting public-key-only forks give nonzero homogeneous SIS solutions except for the
explicit secret-prediction loss. The experiment samples the actual independent box secret
columns, runs the kernel on their public images, and folds its responses through that secret.
This is a probability bound, not a computational or EUF-CMA security claim. -/
theorem lyubashevsky_fork_success_le_sis_add {n m k q η γ β : ℕ} [NeZero q] {Ω : Type}
    (A : Matrix (Fin n) (Fin m) (ZMod q))
    (kernel : Matrix (Fin n) (Fin k) (ZMod q) → PMF Ω)
    (w : Ω → Fin n → ZMod q) (c c' : Ω → BitString k) (z z' : Ω → Fin m → ℤ) :
    let experiment : PMF (Matrix (Fin m) (Fin k) ℤ × Ω) := do
      let cols ← iid (uniformOfFinset (intBox (Fin m) η) (intBox_nonempty η)) k
      let S : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun i j => cols j i
      let out ← kernel (A * S.map Int.cast)
      return (S, out)
    (experiment.map fun (S, out) => decide (c out ≠ c' out ∧
      (lyubashevsky n m k q γ β).Accepts (A, A * S.map Int.cast) (w out) (c out) (some (z out)) ∧
      (lyubashevsky n m k q γ β).Accepts (A, A * S.map Int.cast)
        (w out) (c' out) (some (z' out)))) true ≤
    (experiment.map fun (S, out) => decide (SIS.IsSolution A (2 * (γ - β) + k * η)
      (z out - z' out - S *ᵥ (lyubashevskyChallenge (c out) -
        lyubashevskyChallenge (c' out))))) true + k * (q : ℝ≥0∞) ^ n / (2 * η + 1) ^ m := by
  classical
  intro experiment
  have hsecret (pair) (hpair : pair ∈ experiment.support) :
      lyubashevskyRelation η pair.1 (A, A * pair.1.map Int.cast) := by
    supp_cases hpair [experiment] with ⟨cols, hcols, out, _, rfl⟩
    exact ⟨rfl, fun i j => mem_intBox.mp
      ((mem_support_uniformOfFinset_iff _ _).mp ((mem_support_iid_iff _ _).mp hcols j)) i⟩
  have hbad : (experiment.map fun (S, out) => decide (c out ≠ c' out ∧
      z out - z' out = S *ᵥ (lyubashevskyChallenge (c out) -
        lyubashevskyChallenge (c' out)))) true ≤
        k * (q : ℝ≥0∞) ^ n / (2 * η + 1) ^ m := by
    simpa only [experiment, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def] using
      lyubashevsky_predict_difference_le (η := η) A kernel c c' (fun out => z out - z' out)
  refine (map_true_le_add experiment
    (A := fun (S, out) => decide (SIS.IsSolution A (2 * (γ - β) + k * η)
      (z out - z' out - S *ᵥ (lyubashevskyChallenge (c out) -
        lyubashevskyChallenge (c' out)))))
    (B := fun (S, out) => decide (c out ≠ c' out ∧
    z out - z' out = S *ᵥ (lyubashevskyChallenge (c out) -
      lyubashevskyChallenge (c' out)))) ?_).trans (add_le_add le_rfl hbad)
  rintro ⟨S, out⟩ hpair hgood
  obtain ⟨hc, hz, hz'⟩ := of_decide_eq_true hgood
  by_cases heq : z out - z' out = S *ᵥ
      (lyubashevskyChallenge (c out) - lyubashevskyChallenge (c' out))
  · exact Or.inr (decide_eq_true ⟨hc, heq⟩)
  · refine Or.inl (decide_eq_true ?_)
    simpa only [extractSISFromTwoTranscripts_eq_sub, Option.getD_some] using
      lyubashevskyForkToSIS (hsecret (S, out) hpair) hz hz' heq

end Extraction

end Cslib.Crypto.Protocols.SigmaProtocol

end
