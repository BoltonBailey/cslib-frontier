/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.BcsAugmentReadout
import CslibFrontier.Foundations.Data.BitString.List

/-!
# Adaptive QROM soundness and deterministic-RBR knowledge soundness of the BCS transform

Lifts round-by-round soundness (`IOPRoundByRoundSoundness`) and deterministic-extraction
round-by-round knowledge soundness (`IOPDeterministicRoundByRoundKnowledgeSoundness`) of a
public-coin Interactive Oracle Proof (`PublicCoinIOP`) to adaptive QROM soundness and
single-shot, post-verifier straight-line (zero-rewinding) knowledge soundness of its Merkle-tree
plus Fiat-Shamir BCS compilation (`Cslib.Crypto.Protocols.BCS.bcsVerify`), combining the
readout-level bounds of `CslibFrontier.Crypto.Quantum.QROM.BcsReadout` with the coherent verifier
augmentation of `CslibFrontier.Crypto.Quantum.QROM.BcsAugmentReadout`.

Every bound is proved from Zhandry's compressed-oracle purification with explicit constants and
sub-normalized initial states (`‖A.init‖ ≤ 1`). Inline private examples at the end of the file
check non-vacuity of both soundness and knowledge soundness at `r = 2, d = 1, σ = 12, K = 1,
Q_MT = 1, Q_FS = 1` (exercising non-vacuous internal-node encoding, multi-round `chainedFS`
prefix chaining, both oracle channels, and a non-empty relation).

## Scope

* **Channel schedule:** `TwoChannelQromAlg` fixes a deterministic channel-interleaving schedule
  `sched : List Bool` specifying which steps query the Merkle oracle (`false`) versus the
  Fiat–Shamir oracle (`true`). Query inputs within each channel are arbitrary quantum
  superpositions and the output `(stmt, prf)` is fully adaptive; a `Q`-query adversary choosing its
  channel adaptively or in superposition reduces to `Q_MT = Q_FS = Q` by padding each step to query
  both channels with the inactive response register in the uniform Fourier-zero no-op state.
* **Finite oracle domains:** `ι_MT` and `ι_FS` are finite oracle domains equipped with partial
  left-inverse encodings (`hmt_leaf`, `hmt_node`, `hfs_inv`).
* **Knowledge-soundness hypothesis:** `bcs_qrom_deterministic_rbr_knowledge_soundness` and
  `bcs_qrom_deterministic_rbr_knowledge_soundness_expanded` assume
  `IOPDeterministicRoundByRoundKnowledgeSoundness`, a strictly stronger deterministic-extraction
  special case than general probabilistic or state-restoration knowledge soundness (which remains
  open in #6042 and #5293; compare `CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness`).
* **Query-model state-level extraction (no efficiency or continuation guarantee):**
  `bcsQromExtractorState` is a noncomputable pure state in `TwoJointState` over the full-table
  database space `OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal` (every nonzero basis component
  still has bounded active support `(dbSupport D_MT).card ≤ Q_MT + K * (d + 1)` and
  `(dbSupport D_FS).card ≤ Q_FS + r`; see `bcsQromExtractorState_support_card_le`). Neither
  `bcs_qrom_deterministic_rbr_knowledge_soundness` nor
  `bcs_qrom_deterministic_rbr_knowledge_soundness_expanded` proves a sparse-database simulation,
  circuit-size, or running-time bound for preparing `ψ_ext` or evaluating `dbToTrace`,
  `bcsExtractOracles`, or the caller-supplied `iopExtract`. Moreover, extraction is single-shot and
  post-verifier (measuring `D_MT` once after `A` and `bcsVerifyAugment` terminate), with no
  post-extraction continuation of `A` against the same oracle and no post-extraction
  oracle-disturbance guarantee.
* **Constants and source relation:** these are explicit-constant compressed-oracle bounds in the
  style of [CMS2019] (tracked under #4987 and #643); exact theorem-number and constant
  correspondence with [CMS2019] is not verified.

## Main definitions

* `Cslib.Crypto.QROM.bcsQromExtractorState`: single-shot, post-verifier straight-line
  (zero-rewinding) compressed-oracle extractor state `compTwoRun (bcsVerifyAugment ...)` over the
  full-table `OracleDB` query model.

## Main results

* `Cslib.Crypto.QROM.bcs_qrom_soundness`: tight explicit-constant adaptive QROM soundness bound for
  `bcsVerify` from `IOPRoundByRoundSoundness` (fixed deterministic channel schedule, after
  [CMS2019], locator not verified):
  `((Q_MT + q_V) * √(6 * (3 * (Q_MT + q_V) + r * (Q_FS + r)) / 2^σ) + (Q_FS + r) * √(6 * ε))² +
   2 * r / |Chal| + 2 * q_V / 2^σ`, where `q_V = K * (d + 1)`.
* `Cslib.Crypto.QROM.bcs_qrom_soundness_expanded`: expanded polynomial form of
  `bcs_qrom_soundness`:
  `12 * (Q_FS + r)² * ε + 12 * (Q_MT + q_V)² * (3 * (Q_MT + q_V) + r * (Q_FS + r)) / 2^σ +
   2 * r / |Chal| + 2 * q_V / 2^σ`.
* `Cslib.Crypto.QROM.bcsQromExtractorState_joint_accept_marginal`: exact joint marginal
  `Pr[P a ∧ accept] = Pr_real[P a ∧ bcsVerify]` for `bcsQromExtractorState` and any decidable `P`.
* `Cslib.Crypto.QROM.bcsQromExtractorState_support_card_le`: active database-support cardinality
  bounds `(dbSupport D_MT).card ≤ Q_MT + K * (d + 1)` and `(dbSupport D_FS).card ≤ Q_FS + r` on
  every nonzero basis component of `bcsQromExtractorState`.
* `Cslib.Crypto.QROM.bcs_qrom_deterministic_rbr_knowledge_soundness` and
  `Cslib.Crypto.QROM.bcs_qrom_deterministic_rbr_knowledge_soundness_expanded`:
  deterministic-extraction round-by-round specialization of adaptive single-shot, post-verifier
  straight-line (zero-rewinding) QROM knowledge soundness in the state-level, full-table `OracleDB`
  query model (assuming `IOPDeterministicRoundByRoundKnowledgeSoundness`; general probabilistic and
  state-restoration knowledge soundness remain open in #6042 and #5293; no sparse-database
  simulation, circuit-size, running-time, or post-extraction continuation/disturbance bound), with
  exact adversary output marginal, exact acceptance probability marginal, and explicit extraction
  failure bound.

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (locator not verified).
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016],
  TCC 2016 (locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Turing.MultiTapeTM
open scoped BigOperators

section BcsQromHelpers

variable {r d σ K : ℕ} {Stmt Wit Sym Chal : Type}
variable {ι_MT ι_FS W : Type*}

/-- Polynomial expansion `(u + v)² ≤ 2 u² + 2 v²` for the two-channel CMS19 square-root error
term. -/
theorem cms_sq_expand {σ : ℕ} (Q_MT' Q_FS' r : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Q_MT' : ℝ) * Real.sqrt (6 * (3 * (Q_MT' : ℝ) + (r : ℝ) * (Q_FS' : ℝ)) / (2 : ℝ) ^ σ) +
      (Q_FS' : ℝ) * Real.sqrt (6 * ε)) ^ 2 ≤
      12 * (Q_FS' : ℝ) ^ 2 * ε +
        12 * (Q_MT' : ℝ) ^ 2 * (3 * (Q_MT' : ℝ) + (r : ℝ) * (Q_FS' : ℝ)) / (2 : ℝ) ^ σ := by
  let a := 6 * (3 * (Q_MT' : ℝ) + (r : ℝ) * (Q_FS' : ℝ)) / (2 : ℝ) ^ σ
  have ha : 0 ≤ a := by positivity
  calc _ ≤ 2 * ((Q_MT' : ℝ) * Real.sqrt a) ^ 2 + 2 * ((Q_FS' : ℝ) * Real.sqrt (6 * ε)) ^ 2 := by
        nlinarith [sq_nonneg ((Q_MT' : ℝ) * Real.sqrt a - (Q_FS' : ℝ) * Real.sqrt (6 * ε))]
    _ = _ := by
        rw [mul_pow, Real.sq_sqrt ha, mul_pow, Real.sq_sqrt (by linarith)]
        dsimp only [a]
        ring

private theorem bcs_aug_accept_prob_eq
    [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype Chal] [AddCommGroup Chal] [Fintype W]
    (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W)
    (P : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred P]
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) :
    let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
    measureProb (A_aug.runAt H₁ H₂ A_aug.sched.length)
        (univ.filter fun e => P (bcsAugOrig e) ∧
          bcsVerifyFromAcc iop stmt prf (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true) =
      measureProb (A.runAt H₁ H₂ A.sched.length)
        (univ.filter fun a => P a ∧
          bcsVerify iop (fun _ b => List.ofFn (H₁ (mtEnc b))) [] encSym
            (chainedFS (H₂ ∘ fsEnc)) (stmt a) (prf a) = true) := by
  dsimp only
  rw [bcsVerifyAugment_runAt_eq, measureProb_pushState
    (bcsFinalEmbed_injective (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H₁ H₂)]
  exact congrArg (measureProb _) (Finset.ext fun a => by
    simp only [mem_filter, mem_univ, true_and]
    dsimp only [bcsFinalEmbed, bcsAugOrig, bcsAugChals, bcsAugMt]
    rw [bcsVerifyFromAcc_eq_bcsVerify iop encSym stmt prf mtEnc fsEnc H₁ H₂ a (hK a _)])

end BcsQromHelpers

/-! ### Adaptive QROM soundness and deterministic-RBR straight-line knowledge soundness -/

section BcsQromMain

variable {r d σ K : ℕ} {Stmt Wit Sym Chal : Type}
variable {ι_MT ι_FS W : Type*}
variable [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
variable [Fintype Chal] [AddCommGroup Chal] [Fintype W]

/-- Single-shot, post-verifier straight-line (zero-rewinding) compressed-oracle extractor joint
state for the BCS transform: runs `bcsVerifyAugment` against the two-channel compressed oracle
`compTwoRun`. This is a noncomputable state-level, full-table `OracleDB` query-model object with
no sparse-database simulation, circuit-size, running-time, or post-extraction
continuation/disturbance guarantee (see `bcsQromExtractorState_support_card_le` for the active
database-support cardinality bound). -/
@[expose] noncomputable def bcsQromExtractorState [DecidableEq Chal]
    (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) :
    TwoJointState ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) :=
  let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
  compTwoRun A_aug A_aug.sched.length

open Classical in
/-- Explicit-constant adaptive QROM soundness bound for the BCS transform (tight form), derived
from `IOPRoundByRoundSoundness` for two-channel adversaries with a fixed deterministic channel
schedule, after [CMS2019] (locator not verified). For any two-channel QROM adversary `A`
(`‖A.init‖ ≤ 1`) with schedule `A.sched` making
`Q_MT = schedCountChan1 A.sched A.sched.length` Merkle-hash queries and
`Q_FS = schedCountChan2 A.sched A.sched.length` Fiat–Shamir queries, any
`IOPRoundByRoundSoundness` with per-round escape probability at most `ε` on false statements
`x ∉ lang`, and any IOP making at most `K` oracle queries (`q_V = K * (d + 1)` Merkle verifier
hash evaluations), the expected probability over independent uniform random oracles `(H₁, H₂)` that
`A` produces an accepting `bcsVerify` proof for `stmt a ∉ lang` is at most
`((Q_MT + q_V) * √(6 * (3 * (Q_MT + q_V) + r * (Q_FS + r)) / 2^σ) +
  (Q_FS + r) * √(6 * ε))² + 2 * r / |Chal| + 2 * q_V / 2^σ`. -/
theorem bcs_qrom_soundness
    (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x ∉ lang, ∀ (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ a (j : Fin r) (chals : Fin r → Chal),
      fsDecode (fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j))) =
        (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) :
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + r : ℕ) : ℝ)
    (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
      measureProb (A.runAt H.1 H.2 A.sched.length)
        (univ.filter fun a => stmt a ∉ lang ∧
          bcsVerify iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] encSym
            (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true)) ≤
      (Q_MT' * Real.sqrt (6 * (3 * Q_MT' + (r : ℝ) * Q_FS') / (2 : ℝ) ^ σ) +
        Q_FS' * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  by_cases hne : Nonempty (TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
  · obtain ⟨⟨⟨x₁₀, _⟩, ⟨x₂₀, _⟩, w₀⟩⟩ := hne
    let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
    let R := bcsAugReadout iop encSym decSym hdec defaultSym stmt prf toBits mtEnc fsDecode fsEnc
      hfs_inv hmt_leaf hmt_node hK
    have hcounts := bcsVerifyAugment_schedCounts (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc
      fsEnc A
    have hmain := bcs_readout_qrom_soundness R_FS hrbr hε0 hε R A_aug
      (by rwa [norm_bcsVerifyAugment_init]) A_aug.sched.length fun H₁ H₂ e hnz _ =>
        let hs := bcsVerifyAugment_hsupp K x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A H₁ H₂ e hnz
        ⟨hs.1, fun m _ => hs.2 m⟩
    rw [hcounts.1, hcounts.2] at hmain
    refine (le_of_eq (Finset.expect_congr rfl fun H _ => ?_)).trans hmain
    exact (bcs_aug_accept_prob_eq x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc hK A
      (fun a => stmt a ∉ lang) H.1 H.2).symm.trans
      (congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter, R, bcsAugReadout]))
  · have := not_nonempty_iff.mp hne
    simp only [measureProb, Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty,
      Finset.expect_const_zero]
    positivity

open Classical in
/-- Expanded polynomial form of `bcs_qrom_soundness` (via `(u + v)² ≤ 2 u² + 2 v²`), giving an
explicit-constant adaptive QROM soundness bound for the BCS transform from
`IOPRoundByRoundSoundness` for two-channel adversaries with a fixed deterministic channel
schedule, after [CMS2019] (locator not verified):
`12 * (Q_FS + r)² * ε + 12 * (Q_MT + q_V)² * (3 * (Q_MT + q_V) + r * (Q_FS + r)) / 2^σ +
 2 * r / |Chal| + 2 * q_V / 2^σ`. -/
theorem bcs_qrom_soundness_expanded
    (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x ∉ lang, ∀ (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ a (j : Fin r) (chals : Fin r → Chal),
      fsDecode (fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j))) =
        (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) :
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + r : ℕ) : ℝ)
    (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
      measureProb (A.runAt H.1 H.2 A.sched.length)
        (univ.filter fun a => stmt a ∉ lang ∧
          bcsVerify iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] encSym
            (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true)) ≤
      12 * Q_FS' ^ 2 * ε +
        12 * Q_MT' ^ 2 * (3 * Q_MT' + (r : ℝ) * Q_FS') / (2 : ℝ) ^ σ +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  exact (bcs_qrom_soundness R_FS hrbr hε0 hε encSym decSym hdec defaultSym stmt prf
    toBits mtEnc fsDecode fsEnc hfs_inv hmt_leaf hmt_node hK A hinit).trans <| by
    linarith [cms_sq_expand (σ := σ) (schedCountChan1 A.sched A.sched.length + K * (d + 1))
      (schedCountChan2 A.sched A.sched.length + r) r hε0]

/-- Joint output-and-acceptance marginal of `bcsQromExtractorState`: for every decidable predicate
`P` on the adversary's output register `a`, measuring `bcsQromExtractorState` yields the exact same
joint probability of `P (bcsAugOrig e)` and verifier acceptance as the real two-channel QROM
game. -/
theorem bcsQromExtractorState_joint_accept_marginal [DecidableEq Chal]
    (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W)
    (P : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred P] :
    measureProb (bcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A)
        (univ.filter fun p => P (bcsAugOrig p.1) ∧
          bcsVerifyFromAcc iop stmt prf (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) = true) =
      𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
        measureProb (A.runAt H.1 H.2 A.sched.length)
          (univ.filter fun a => P a ∧
            bcsVerify iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] encSym
              (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true) := by
  exact (measureProb_compTwoRun_adv_eq_expect _ _ _).trans (Finset.expect_congr rfl fun H _ =>
    bcs_aug_accept_prob_eq x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc hK A P H.1 H.2)

/-- Active database-support cardinality bound on the support of `bcsQromExtractorState`: every
nonzero basis component `(e, (D_MT, D_FS))` satisfies
`(dbSupport D_MT).card ≤ schedCountChan1 A.sched A.sched.length + K * (d + 1)` and
`(dbSupport D_FS).card ≤ schedCountChan2 A.sched A.sched.length + r` (purely a support bound on
the full-table `OracleDB` state, not a sparse-database simulation or runtime bound). -/
theorem bcsQromExtractorState_support_card_le [DecidableEq Chal]
    (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W)
    (e : TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W))
    (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal)
    (hnz : (bcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A).ofLp
      (e, (D_MT, D_FS)) ≠ 0) :
    (dbSupport D_MT).card ≤ schedCountChan1 A.sched A.sched.length + K * (d + 1) ∧
      (dbSupport D_FS).card ≤ schedCountChan2 A.sched A.sched.length + r := by
  let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
  have hcounts := bcsVerifyAugment_schedCounts (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc
    fsEnc A
  by_contra h
  rw [not_and_or, not_le, not_le, ← hcounts.1, ← hcounts.2] at h
  exact hnz (compTwoRun_support_card_le A_aug A_aug.sched.length e D_MT D_FS h)

open Classical in
/-- Deterministic-extraction round-by-round specialization of adaptive single-shot, post-verifier
straight-line (zero-rewinding) QROM knowledge soundness for the BCS transform (tight form), after
[CMS2019] (locator not verified). This is a state-level, full-table `OracleDB` query-model result
with no sparse-database simulation, circuit-size, or running-time bound on `ψ_ext`, `dbToTrace`,
`bcsExtractOracles`, or the caller-supplied `iopExtract`, and no post-extraction continuation or
oracle-disturbance guarantee for `A` (see `bcsQromExtractorState_support_card_le` for the active
database-support cardinality bound `|dbSupport D_MT| ≤ Q_MT'` and `|dbSupport D_FS| ≤ Q_FS'`).
Assumes `IOPDeterministicRoundByRoundKnowledgeSoundness`, a strictly stronger
deterministic-extraction special case than general probabilistic or state-restoration knowledge
soundness (which remains open in #6042 and #5293). For any two-channel QROM adversary `A`
(`‖A.init‖ ≤ 1`) with fixed deterministic channel schedule `A.sched`, a single post-verifier
measurement of `bcsQromExtractorState` (zero rewinding) simultaneously yields:
1. the exact marginal distribution of `A`'s output register `a` (`bcsAugOrig p.1`),
2. the exact marginal probability that `bcsVerify` accepts (see
   `bcsQromExtractorState_joint_accept_marginal` for the joint `(P a ∧ accept)` marginal), and
3. a single-shot, post-verifier straight-line witness extractor
   `iopExtract (stmt a) (bcsExtractOracles ... D_MT (prf a).roots)`
   whose joint acceptance-without-valid-witness probability is at most the tight explicit-constant
   bound. -/
theorem bcs_qrom_deterministic_rbr_knowledge_soundness [DecidableEq Chal]
    (R_FS : QromRange Chal) (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε : ℝ}
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ a (j : Fin r) (chals : Fin r → Chal),
      fsDecode (fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j))) =
        (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) :
    let ψ_ext := bcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + r : ℕ) : ℝ)
    (∀ (P : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred P],
      measureProb ψ_ext (univ.filter fun p => P (bcsAugOrig p.1)) =
        𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
          measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter P)) ∧
    measureProb ψ_ext
      (univ.filter fun p =>
        bcsVerifyFromAcc iop stmt prf (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) = true) =
      (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
        measureProb (A.runAt H.1 H.2 A.sched.length)
          (univ.filter fun a =>
            bcsVerify iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] encSym
              (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true)) ∧
    measureProb ψ_ext
      (univ.filter fun ⟨e, D_MT, _⟩ =>
        bcsVerifyFromAcc iop stmt prf (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true ∧
          ¬ rel (stmt (bcsAugOrig e))
            (iopExtract (stmt (bcsAugOrig e))
              (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d
                (prf (bcsAugOrig e)).roots))) ≤
      (Q_MT' * Real.sqrt (6 * (3 * Q_MT' + (r : ℝ) * Q_FS') / (2 : ℝ) ^ σ) +
        Q_FS' * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans
    (hε (stmt ((x₁₀, 0), (x₂₀, 0), w₀)) [] (fun _ => defaultSym) (hks.init_doomed _)))
    (Nat.cast_pos.mpr Fintype.card_pos)
  let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
  let R := bcsAugReadout iop encSym decSym hdec defaultSym stmt prf toBits mtEnc fsDecode fsEnc
    hfs_inv hmt_leaf hmt_node hK
  have hcounts := bcsVerifyAugment_schedCounts (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc
    fsEnc A
  obtain ⟨hmarg, hfail⟩ := bcs_readout_qrom_deterministic_rbr_knowledge_soundness R_FS hks hε0
    hε R A_aug (by rwa [norm_bcsVerifyAugment_init]) A_aug.sched.length fun H₁ H₂ e hnz _ =>
      let hs := bcsVerifyAugment_hsupp K x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A H₁ H₂ e hnz
      ⟨hs.1, fun m _ => hs.2 m⟩
  rw [hcounts.1, hcounts.2] at hfail
  refine ⟨fun P _ => (hmarg (fun e => P (bcsAugOrig e))).trans (Finset.expect_congr rfl fun H _ =>
      bcsVerifyAugment_runAt_eq x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A H.1 H.2 ▸
        measureProb_pushState
          (bcsFinalEmbed_injective (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H.1 H.2) _
          _),
    (by
      simpa only [true_and] using bcsQromExtractorState_joint_accept_marginal (K := K) x₁₀ x₂₀ w₀
        iop encSym stmt prf mtEnc fsEnc hK A (fun _ => True)),
    (le_of_eq (congrArg (measureProb _) (Finset.ext fun ⟨_, _, _⟩ => by
      simp only [mem_filter, R, bcsAugReadout]))).trans hfail⟩

open Classical in
/-- Expanded polynomial form of `bcs_qrom_deterministic_rbr_knowledge_soundness` (via
`(u + v)² ≤ 2 u² + 2 v²`): deterministic-extraction round-by-round specialization of adaptive
single-shot, post-verifier straight-line (zero-rewinding) QROM knowledge soundness for the BCS
transform, after [CMS2019] (locator not verified). Like the tight form, this is a state-level,
full-table `OracleDB` query-model result with no sparse-database simulation, circuit-size, or
running-time bound on `ψ_ext`, `dbToTrace`, `bcsExtractOracles`, or the caller-supplied
`iopExtract`, and no post-extraction continuation or oracle-disturbance guarantee for `A` (see
`bcsQromExtractorState_support_card_le` for the active database-support cardinality bound).
Assumes `IOPDeterministicRoundByRoundKnowledgeSoundness` (a strictly stronger
deterministic-extraction special case than general probabilistic or state-restoration knowledge
soundness, which remains open in #6042 and #5293) and a fixed deterministic channel schedule. -/
theorem bcs_qrom_deterministic_rbr_knowledge_soundness_expanded [DecidableEq Chal]
    (R_FS : QromRange Chal) (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε : ℝ}
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ a (j : Fin r) (chals : Fin r → Chal),
      fsDecode (fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j))) =
        (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) :
    let ψ_ext := bcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + r : ℕ) : ℝ)
    (∀ (P : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred P],
      measureProb ψ_ext (univ.filter fun p => P (bcsAugOrig p.1)) =
        𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
          measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter P)) ∧
    measureProb ψ_ext
      (univ.filter fun p =>
        bcsVerifyFromAcc iop stmt prf (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) = true) =
      (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
        measureProb (A.runAt H.1 H.2 A.sched.length)
          (univ.filter fun a =>
            bcsVerify iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] encSym
              (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true)) ∧
    measureProb ψ_ext
      (univ.filter fun ⟨e, D_MT, _⟩ =>
        bcsVerifyFromAcc iop stmt prf (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true ∧
          ¬ rel (stmt (bcsAugOrig e))
            (iopExtract (stmt (bcsAugOrig e))
              (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d
                (prf (bcsAugOrig e)).roots))) ≤
      12 * Q_FS' ^ 2 * ε +
        12 * Q_MT' ^ 2 * (3 * Q_MT' + (r : ℝ) * Q_FS') / (2 : ℝ) ^ σ +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  obtain ⟨h1, h2, h3⟩ := bcs_qrom_deterministic_rbr_knowledge_soundness R_FS x₁₀ x₂₀ w₀ hks hε
    encSym decSym hdec defaultSym stmt prf toBits mtEnc fsDecode fsEnc hfs_inv hmt_leaf hmt_node
    hK A hinit
  exact ⟨h1, h2, h3.trans <| by
    linarith [cms_sq_expand (σ := σ) (schedCountChan1 A.sched A.sched.length + K * (d + 1))
      (schedCountChan2 A.sched A.sched.length + r) r
      (nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans
        (hε (stmt ((x₁₀, 0), (x₂₀, 0), w₀)) [] (fun _ => defaultSym) (hks.init_doomed _)))
        (Nat.cast_pos.mpr Fintype.card_pos))]⟩

end BcsQromMain

/-! ### Depth-1 two-round non-vacuity witnesses -/

section NonVacuity

private abbrev BcsD1MtDom : Type := Bool ⊕ (BitString 12 × BitString 12)

private def bcsD1ToBits : BcsD1MtDom → List Bool
  | .inl b => [b]
  | .inr (x, y) => encProd encBits encBits (List.ofFn x, List.ofFn y)

private noncomputable def bcsD1MtEnc : List Bool → BcsD1MtDom :=
  Function.invFun bcsD1ToBits

private theorem bcsD1_hmt_leaf (b : Bool) : bcsD1ToBits (bcsD1MtEnc [b]) = [b] :=
  Function.invFun_eq ⟨.inl b, rfl⟩

private theorem bcsD1_hmt_node (_ : (1 : ℕ) ≠ 0) (l₁ l₂ : List Bool)
    (hl₁ : l₁.length = 12) (hl₂ : l₂.length = 12) :
    bcsD1ToBits (bcsD1MtEnc (encProd encBits encBits (l₁, l₂))) =
      encProd encBits encBits (l₁, l₂) :=
  Function.invFun_eq ⟨.inr (BitString.ofList 12 l₁, BitString.ofList 12 l₂), by
    simp only [bcsD1ToBits, BitString.ofFn_ofList hl₁, BitString.ofFn_ofList hl₂]⟩

private abbrev BcsD1FsDom : Type :=
  (Bool × BitString 12) ⊕ (Bool × BitString 12 × BitString 12 × BitString 12)

private def bcsD1FsDecode : BcsD1FsDom → BCSFSQuery Bool (BitString 12)
  | .inl (x, r₀) => (x, [List.ofFn r₀], [])
  | .inr (x, r₀, r₁, c₀) => (x, [List.ofFn r₀, List.ofFn r₁], [c₀])

private def bcsD1FsEnc : BCSFSQuery Bool (BitString 12) → BcsD1FsDom
  | (x, [l₀], []) => .inl (x, BitString.ofList 12 l₀)
  | (x, [l₀, l₁], [c₀]) => .inr (x, BitString.ofList 12 l₀, BitString.ofList 12 l₁, c₀)
  | _ => .inl (false, 0)

private def bcsD1Rel (x w : Bool) : Prop := x = true ∧ w = true

private def bcsD1Iop : PublicCoinIOP 2 1 Bool Bool Bool (BitString 12) where
  proveRound _ _ _ _ _ := true
  queries _ _ := [(0, 0)]
  decide x chals ans := (x && ans.headD false) || decide (chals 0 = 0 ∧ chals 1 = 0)

private def bcsD1Extract (_ : Bool) (oracles : Fin 2 → OracleTable 1 Bool) : Bool :=
  oracles 0 0

private theorem bcsD1_rbr_ks :
    IOPDeterministicRoundByRoundKnowledgeSoundness bcsD1Iop bcsD1Rel bcsD1Extract
      (fun _ pref => ∀ p ∈ pref, p.2 ≠ 0) (fun _ _ _ c => c ≠ 0) where
  init_doomed _ _ h := by cases h
  step_doomed _ _ _ _ hd hg p hp :=
    (List.mem_append.mp hp).elim (hd p) fun h => (List.mem_singleton.mp h) ▸ hg
  extract_of_doomed x oracles chals hd hacc := by
    have h0 : chals 0 ≠ 0 := hd (oracles 0, chals 0) (List.mem_ofFn.mpr ⟨0, rfl⟩)
    simp_all [iopVerify, iopAnswers, bcsD1Iop, bcsD1Rel, bcsD1Extract]

private def bcsD1Prf :
    TwoAdvReg BcsD1MtDom (BitString 12) BcsD1FsDom (BitString 12) Unit → BCSProof 2 Bool
  | ((_, y₁), _, _) =>
      { roots := fun j => if j = 0 then List.ofFn y₁ else List.ofFn (0 : BitString 12)
        openings := [⟨false, [List.ofFn (0 : BitString 12)]⟩] }

private theorem bcsD1_hfs_inv
    (a : TwoAdvReg BcsD1MtDom (BitString 12) BcsD1FsDom (BitString 12) Unit)
    (j : Fin 2) (chals : Fin 2 → BitString 12) :
    bcsD1FsDecode (bcsD1FsEnc (false, rootPrefix (bcsD1Prf a).roots j,
        List.ofFn (prefixChallenges chals j))) =
      (false, rootPrefix (bcsD1Prf a).roots j, List.ofFn (prefixChallenges chals j)) := by
  rcases a with ⟨⟨_, y₁⟩, _, _⟩
  fin_cases j
  · exact congrArg (fun x => (false, [List.ofFn x], [])) (BitString.ofList_ofFn y₁)
  · exact congrArg₂ (fun x z => (false, [List.ofFn x, List.ofFn z], [chals 0]))
      (BitString.ofList_ofFn y₁) (BitString.ofList_ofFn 0)

private noncomputable def bcsD1Alg :
    TwoChannelQromAlg BcsD1MtDom (BitString 12) BcsD1FsDom (BitString 12) Unit where
  sched := [false, true]
  init := ket ((.inl false, 0), (.inl (false, 0), 0), ())
  unitary _ := LinearIsometry.id

private theorem bcsD1Alg_runAt_zero :
    bcsD1Alg.runAt (fun _ => 0) (fun _ => 0) bcsD1Alg.sched.length =
      ket ((Sum.inl false, 0), (Sum.inl (false, 0), 0), ()) := by
  ext ⟨⟨_, _⟩, ⟨_, _⟩, _⟩
  change (advOracleChan2 (fun _ => 0) (advOracleChan1 (fun _ => 0) (ket _))).ofLp _ = _
  simp [advOracleChan2_apply, advOracleChan1_apply]

private theorem bcsD1_verify_zero :
    bcsVerify bcsD1Iop (fun _ _ => List.ofFn (0 : BitString 12)) [] (fun b => [b])
      (chainedFS ((fun _ : BcsD1FsDom => (0 : BitString 12)) ∘ bcsD1FsEnc)) false
      (bcsD1Prf ((.inl false, 0), (.inl (false, 0), 0), ())) = true :=
  rfl

private theorem card_bitString12 : (Fintype.card (BitString 12) : ℝ) = 4096 := by
  norm_num [BitString.card]

private theorem bcsD1_escape_le {s : Finset (BitString 12)} (hs : ∀ c, c ∈ s ↔ c = 0) :
    (s.card : ℝ) ≤ ((1 : ℝ) / 4096) * (Fintype.card (BitString 12) : ℝ) := by
  rw [show s = {0} from Finset.ext fun c => by simp [hs], card_singleton, card_bitString12]
  norm_num

private theorem bcsD1_rhs_lt_one :
    (((1 + 1 * (1 + 1) : ℕ) : ℝ) *
        Real.sqrt (6 * (3 * ((1 + 1 * (1 + 1) : ℕ) : ℝ) +
          (2 : ℝ) * ((1 + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (12 : ℕ)) +
      ((1 + 2 : ℕ) : ℝ) * Real.sqrt (6 * ((1 : ℝ) / 4096))) ^ 2 +
      2 * (2 : ℝ) / 4096 + 2 * ((1 * (1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (12 : ℕ) < 1 := by
  have hexp := cms_sq_expand (σ := 12) 3 3 2 (ε := 1 / 4096) (by norm_num)
  norm_num at hexp ⊢
  linarith

-- Honest completeness of the witness IOP on `(true, true)`.
private example (chals : Fin 2 → BitString 12) :
    bcsD1Rel true true ∧ iopVerify bcsD1Iop true chals (fun _ _ => true) = true :=
  ⟨⟨rfl, rfl⟩, by simp [iopVerify, iopAnswers, bcsD1Iop]⟩

-- Depth-1 two-round non-vacuity witness for `bcs_qrom_soundness` (`r = 2, d = 1, σ = 12, K = 1,
-- Q_MT = 1, Q_FS = 1, ε = 1 / 4096`): `0 < LHS ≤ RHS < 1`.
open Classical in
private example :
    let lang : Set Bool := {x | ∃ w, bcsD1Rel x w}
    let lhs := 𝔼 H : (BcsD1MtDom → BitString 12) × (BcsD1FsDom → BitString 12),
      measureProb (bcsD1Alg.runAt H.1 H.2 bcsD1Alg.sched.length)
        (univ.filter fun a => false ∉ lang ∧
          bcsVerify bcsD1Iop (fun _ b => List.ofFn (H.1 (bcsD1MtEnc b))) [] (fun b => [b])
            (chainedFS (H.2 ∘ bcsD1FsEnc)) false (bcsD1Prf a) = true)
    let rhs :=
      (((1 + 1 * (1 + 1) : ℕ) : ℝ) *
          Real.sqrt (6 * (3 * ((1 + 1 * (1 + 1) : ℕ) : ℝ) +
            (2 : ℝ) * ((1 + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (12 : ℕ)) +
        ((1 + 2 : ℕ) : ℝ) * Real.sqrt (6 * ((1 : ℝ) / 4096))) ^ 2 +
        2 * (2 : ℝ) / (Fintype.card (BitString 12) : ℝ) +
        2 * ((1 * (1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (12 : ℕ)
    0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  have hnotlang : false ∉ ({x : Bool | ∃ w, bcsD1Rel x w} : Set Bool) := by
    rintro ⟨_, h, _⟩; cases h
  have hbound := bcs_qrom_soundness (K := 1) (bitStringQromRange 12)
    bcsD1_rbr_ks.toRoundByRoundSoundness (ε := (1 : ℝ) / 4096) (by norm_num)
    (fun _ _ _ _ _ => bcsD1_escape_le fun _ => by
      simp only [mem_filter, mem_univ, true_and, not_not])
    (fun b => [b]) (fun l => l.headD false) (fun _ => rfl) false
    (fun _ => false) bcsD1Prf bcsD1ToBits bcsD1MtEnc bcsD1FsDecode bcsD1FsEnc
    bcsD1_hfs_inv bcsD1_hmt_leaf bcsD1_hmt_node (fun _ _ => le_rfl) bcsD1Alg (norm_ket _).le
  refine ⟨?_, ?_, by rw [card_bitString12]; exact bcsD1_rhs_lt_one⟩
  · refine Finset.expect_pos' (fun _ _ => measureProb_nonneg _ _)
      ⟨(fun _ => 0, fun _ => 0), mem_univ _, ?_⟩
    dsimp only
    rw [bcsD1Alg_runAt_zero, measureProb_ket, ite_eq_left]
    · exact zero_lt_one
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨hnotlang, bcsD1_verify_zero⟩
  · dsimp only at hbound ⊢
    simp only [show schedCountChan1 bcsD1Alg.sched bcsD1Alg.sched.length = 1 from rfl,
      show schedCountChan2 bcsD1Alg.sched bcsD1Alg.sched.length = 1 from rfl,
      Nat.cast_ofNat] at hbound
    refine (le_of_eq ?_).trans hbound
    exact Finset.expect_congr (Finset.ext fun _ => by simp only [mem_univ]) fun _ _ =>
      congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and])

@[instance_reducible]
private noncomputable def bcsD1ExtFintype :
    Fintype (TwoAdvReg BcsD1MtDom (BitString 12) BcsD1FsDom (BitString 12)
        (BcsAugWork 2 1 12 1 BcsD1MtDom BcsD1FsDom (BitString 12) Unit) ×
      (OracleDB BcsD1MtDom (BitString 12) × OracleDB BcsD1FsDom (BitString 12))) :=
  @instFintypeProd _ _
    (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance
      (inferInstanceAs (Fintype (Unit ×
        TwoAdvReg BcsD1MtDom (BitString 12) BcsD1FsDom (BitString 12) Unit ×
        (Fin 2 → BitString 12) × (Fin (1 * (1 + 1)) → BitString 12))))))
    (@instFintypeProd _ _ Pi.instFintype Pi.instFintype)

attribute [local instance] bcsD1ExtFintype

-- Depth-1 two-round non-vacuity witness for `bcs_qrom_deterministic_rbr_knowledge_soundness` and
-- `bcsQromExtractorState_support_card_le` on the relation `bcsD1Rel`:
-- `∃ x w, bcsD1Rel x w`, `0 < pAcc`, `0 < pFail ≤ rhs < 1`, every nonzero component of `ψ_ext` has
-- `(dbSupport D_MT).card ≤ 3 ∧ (dbSupport D_FS).card ≤ 3`, and at least one such nonzero component
-- exists.
open Classical in
private example :
    let ψ_ext := bcsQromExtractorState (K := 1) (Sum.inl false : BcsD1MtDom)
      (Sum.inl (false, 0) : BcsD1FsDom) () bcsD1Iop (fun b => [b]) (fun _ => false) bcsD1Prf
      bcsD1MtEnc bcsD1FsEnc bcsD1Alg
    let pAcc := measureProb ψ_ext (univ.filter fun p =>
      bcsVerifyFromAcc bcsD1Iop (fun _ => false) bcsD1Prf (bcsAugOrig p.1) (bcsAugChals p.1)
        (bcsAugMt p.1) = true)
    let pFail := measureProb ψ_ext (univ.filter fun ⟨e, D_MT, _⟩ =>
      bcsVerifyFromAcc bcsD1Iop (fun _ => false) bcsD1Prf (bcsAugOrig e) (bcsAugChals e)
          (bcsAugMt e) = true ∧
        ¬ bcsD1Rel false
          (bcsD1Extract false
            (bcsExtractOracles (fun l => l.headD false) false (dbToTrace bcsD1ToBits D_MT) 1
              (bcsD1Prf (bcsAugOrig e)).roots)))
    let rhs :=
      (((1 + 1 * (1 + 1) : ℕ) : ℝ) *
          Real.sqrt (6 * (3 * ((1 + 1 * (1 + 1) : ℕ) : ℝ) +
            (2 : ℝ) * ((1 + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (12 : ℕ)) +
        ((1 + 2 : ℕ) : ℝ) * Real.sqrt (6 * ((1 : ℝ) / 4096))) ^ 2 +
        2 * (2 : ℝ) / (Fintype.card (BitString 12) : ℝ) +
        2 * ((1 * (1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (12 : ℕ)
    (∃ x w, bcsD1Rel x w) ∧ 0 < pAcc ∧ 0 < pFail ∧ pFail ≤ rhs ∧ rhs < 1 ∧
      (∀ e D_MT D_FS, ψ_ext.ofLp (e, (D_MT, D_FS)) ≠ 0 →
        (dbSupport D_MT).card ≤ 3 ∧ (dbSupport D_FS).card ≤ 3) ∧
      (∃ e D_MT D_FS, ψ_ext.ofLp (e, (D_MT, D_FS)) ≠ 0 ∧
        (dbSupport D_MT).card ≤ 3 ∧ (dbSupport D_FS).card ≤ 3) := by
  obtain ⟨_, hacc_eq, hfail_le⟩ :=
    bcs_qrom_deterministic_rbr_knowledge_soundness (K := 1) (bitStringQromRange 12)
    (Sum.inl false) (Sum.inl (false, 0)) () bcsD1_rbr_ks (ε := (1 : ℝ) / 4096)
    (fun _ _ _ _ => bcsD1_escape_le fun _ => by
      simp only [mem_filter, mem_univ, true_and, not_not])
    (fun b => [b]) (fun l => l.headD false) (fun _ => rfl) false
    (fun _ => false) bcsD1Prf bcsD1ToBits bcsD1MtEnc bcsD1FsDecode bcsD1FsEnc
    bcsD1_hfs_inv bcsD1_hmt_leaf bcsD1_hmt_node (fun _ _ => le_rfl) bcsD1Alg (norm_ket _).le
  intro ψ_ext pAcc pFail rhs
  have hreal_pos : 0 < 𝔼 H : (BcsD1MtDom → BitString 12) × (BcsD1FsDom → BitString 12),
      measureProb (bcsD1Alg.runAt H.1 H.2 bcsD1Alg.sched.length)
        (univ.filter fun a =>
          bcsVerify bcsD1Iop (fun _ b => List.ofFn (H.1 (bcsD1MtEnc b))) [] (fun b => [b])
            (chainedFS (H.2 ∘ bcsD1FsEnc)) false (bcsD1Prf a) = true) := by
    refine Finset.expect_pos' (fun _ _ => measureProb_nonneg _ _)
      ⟨(fun _ => 0, fun _ => 0), mem_univ _, ?_⟩
    dsimp only
    rw [bcsD1Alg_runAt_zero, measureProb_ket, ite_eq_left]
    · exact zero_lt_one
    · simp only [mem_filter, mem_univ, true_and]
      exact bcsD1_verify_zero
  have hacc_pos : 0 < pAcc := by
    refine lt_of_lt_of_eq hreal_pos (Eq.trans ?_ (hacc_eq.symm.trans
      (congrArg (measureProb _) (Finset.ext fun _ => by
        simp only [mem_filter, mem_univ, true_and]))))
    exact Finset.expect_congr (Finset.ext fun _ => by simp only [mem_univ]) fun _ _ =>
      congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and])
  have hfail_eq : pFail = pAcc := congrArg (measureProb ψ_ext) (by
    ext ⟨e, D_MT, D_FS⟩
    simp only [mem_filter, mem_univ, true_and, bcsD1Rel, Bool.false_eq_true, false_and,
      not_false_eq_true, and_true])
  have hsupp : ∀ e D_MT D_FS, ψ_ext.ofLp (e, (D_MT, D_FS)) ≠ 0 →
      (dbSupport D_MT).card ≤ 3 ∧ (dbSupport D_FS).card ≤ 3 := fun e D_MT D_FS hnz => by
    have h := bcsQromExtractorState_support_card_le (K := 1) (Sum.inl false : BcsD1MtDom)
      (Sum.inl (false, 0) : BcsD1FsDom) () bcsD1Iop (fun b => [b]) (fun _ => false) bcsD1Prf
      bcsD1MtEnc bcsD1FsEnc bcsD1Alg e D_MT D_FS hnz
    simpa only [show schedCountChan1 bcsD1Alg.sched bcsD1Alg.sched.length = 1 from rfl,
      show schedCountChan2 bcsD1Alg.sched bcsD1Alg.sched.length = 1 from rfl] using h
  have hex_nz : ∃ e D_MT D_FS, ψ_ext.ofLp (e, (D_MT, D_FS)) ≠ 0 ∧
      (dbSupport D_MT).card ≤ 3 ∧ (dbSupport D_FS).card ≤ 3 := by
    by_contra hall
    push Not at hall
    have hzero : pAcc = 0 := sum_eq_zero fun ⟨e, D_MT, D_FS⟩ _ => by
      have h0 : ψ_ext.ofLp (e, (D_MT, D_FS)) = 0 := by_contra fun hnz => by
        have hb := hsupp e D_MT D_FS hnz
        exact absurd hb.2 (not_le.mpr (hall e D_MT D_FS hnz hb.1))
      simp only [h0, norm_zero, zero_pow two_ne_zero]
    exact hacc_pos.ne' hzero
  refine ⟨⟨true, true, rfl, rfl⟩, hacc_pos, hfail_eq ▸ hacc_pos, ?_,
    by dsimp only [rhs]; rw [card_bitString12]; exact bcsD1_rhs_lt_one, hsupp, hex_nz⟩
  dsimp only [pFail, rhs] at hfail_le ⊢
  simp only [show schedCountChan1 bcsD1Alg.sched bcsD1Alg.sched.length = 1 from rfl,
    show schedCountChan2 bcsD1Alg.sched bcsD1Alg.sched.length = 1 from rfl,
    Nat.cast_ofNat] at hfail_le
  exact (le_of_eq (congrArg (measureProb _) (Finset.ext fun ⟨_, _, _⟩ => by
    simp only [mem_filter, mem_univ, true_and]))).trans hfail_le

-- Boundary witness (full-table ambient space vs. sparse active support):
-- (1) For any `d ≠ 0`, `hmt_node` forces `2 ^ (2 * σ) ≤ Fintype.card ι_MT` and
--     `(2 ^ σ + 1) ^ (2 ^ (2 * σ)) ≤ Fintype.card (OracleDB ι_MT (BitString σ))`, showing that
--     `bcsQromExtractorState` lives in a doubly-exponential full-table `OracleDB` Hilbert space;
-- (2) In the depth-1 witness `ψ_ext`, any full-table database with `(dbSupport D_MT).card > 3`
--     (witnessed by 4 active entries) has amplitude 0 in `ψ_ext`.
private example {d σ : ℕ} {ι_MT : Type*} [Fintype ι_MT] [DecidableEq ι_MT] (hd : d ≠ 0)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂)) :
    2 ^ (2 * σ) ≤ Fintype.card ι_MT ∧
      (2 ^ σ + 1) ^ (2 ^ (2 * σ)) ≤ Fintype.card (OracleDB ι_MT (BitString σ)) := by
  have hinj : Function.Injective (fun p : BitString σ × BitString σ =>
      mtEnc (encProd encBits encBits (List.ofFn p.1, List.ofFn p.2))) := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have hbits := congrArg toBits h
    rw [hmt_node hd _ _ (List.length_ofFn) (List.length_ofFn),
      hmt_node hd _ _ (List.length_ofFn) (List.length_ofFn)] at hbits
    obtain ⟨hx, hy⟩ := Prod.mk.inj ((encProd encBits encBits).injective hbits)
    exact Prod.ext (by rw [← BitString.ofList_ofFn x₁, hx, BitString.ofList_ofFn])
      (by rw [← BitString.ofList_ofFn y₁, hy, BitString.ofList_ofFn])
  have hcard : 2 ^ (2 * σ) ≤ Fintype.card ι_MT := by
    have hle := Fintype.card_le_of_injective _ hinj
    simpa only [Fintype.card_prod, BitString.card, ← pow_add, two_mul] using hle
  refine ⟨hcard, ?_⟩
  have hdb : Fintype.card (OracleDB ι_MT (BitString σ)) =
      (2 ^ σ + 1) ^ Fintype.card ι_MT := by
    simp only [OracleDB, Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
  rw [hdb]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) hcard

open Classical in
private example
    (e : TwoAdvReg BcsD1MtDom (BitString 12) BcsD1FsDom (BitString 12)
      (BcsAugWork 2 1 12 1 BcsD1MtDom BcsD1FsDom (BitString 12) Unit))
    (D_FS : OracleDB BcsD1FsDom (BitString 12)) :
    let ψ_ext := bcsQromExtractorState (K := 1) (Sum.inl false : BcsD1MtDom)
      (Sum.inl (false, 0) : BcsD1FsDom) () bcsD1Iop (fun b => [b]) (fun _ => false) bcsD1Prf
      bcsD1MtEnc bcsD1FsEnc bcsD1Alg
    let s4 : Finset BcsD1MtDom :=
      {.inl false, .inl true, .inr (0, 0), .inr (0, 1)}
    let D_MT : OracleDB BcsD1MtDom (BitString 12) := fun x => if x ∈ s4 then some 0 else none
    (dbSupport D_MT).card = 4 ∧ ψ_ext.ofLp (e, (D_MT, D_FS)) = 0 := by
  intro ψ_ext s4 D_MT
  have hcard : (dbSupport D_MT).card = 4 := by
    have hsupp : dbSupport D_MT = s4 := Finset.ext fun x => by
      simp only [dbSupport, D_MT, mem_filter, mem_univ, true_and]
      split_ifs with hx <;> simp only [hx, Option.some_ne_none, not_true_eq_false, ne_eq,
        not_false_eq_true]
    rw [hsupp]
    have h01 : (0 : BitString 12) ≠ 1 := by
      intro h
      have h0 := congrFun h 0
      exact Bool.false_ne_true h0
    simp only [s4, card_insert_of_notMem, card_singleton, mem_insert, mem_singleton,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, Bool.false_eq_true, h01,
      and_false, or_self, not_false_eq_true]
  refine ⟨hcard, by_contra fun hnz => ?_⟩
  have hle := (bcsQromExtractorState_support_card_le (K := 1) (Sum.inl false : BcsD1MtDom)
    (Sum.inl (false, 0) : BcsD1FsDom) () bcsD1Iop (fun b => [b]) (fun _ => false) bcsD1Prf
    bcsD1MtEnc bcsD1FsEnc bcsD1Alg e D_MT D_FS hnz).1
  simp only [show schedCountChan1 bcsD1Alg.sched bcsD1Alg.sched.length = 1 from rfl, hcard] at hle
  omega

end NonVacuity

end Cslib.Crypto.QROM
