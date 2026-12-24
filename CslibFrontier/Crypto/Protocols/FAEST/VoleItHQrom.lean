/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.BavcVole
public import CslibFrontier.Crypto.Protocols.FAEST.VoleItHSecurity
public import CslibFrontier.Crypto.Quantum.QROM.BcsQrom
public import CslibFrontier.Crypto.Quantum.QROM.GamePlaying
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import Mathlib.Tactic.NormNum

/-!
# Ideal-Leaf VOLEitH QROM Hybrid and Ideal-Commitment Grinding BCS Soundness

Provides two ideal-model QROM building blocks for the 5-move VOLE-in-the-Head protocol (advancing
#4987; neither theorem covers full BAVC-backed VOLEitH or FAEST security), building on
`CslibFrontier.Crypto.Protocols.FAEST.{BavcVole,VoleItHSecurity}`,
`CslibFrontier.Crypto.Quantum.QROM.GamePlaying`, and `CslibFrontier.Crypto.Quantum.QROM.BcsQrom`:

1. **Ideal-leaf / ideal-mask OneTree opening-and-commitment QROM hybrid**: defines the
   verifier-visible OneTree opening record `VoleItHOpeningView` / `oneTreeOpeningView`, the
   challenged-leaf override `overrideChallengedLeaves` (proved to preserve `copathSiblings`), and
   coupled salted-RO vs. ideal transcript `Game`s (`voleItHIdealLeafSaltedGame`,
   `voleItHIdealLeafIdealGame`) where the same uniform hidden leaf seeds
   `s : Fin p.tau → BitString p.lambdaBits` enter both `overrideChallengedLeaves` and the salted RO
   commitments `fun j => H (emb (j, s j))`. Combining `oneTreeOpeningView_eq_of_copath_agree`,
   uniformity of `voleCommitWitness w u`, and `advantage_o2h_salted_ro_output_hiding` gives
   `voleItHIdealLeaf_transcript_qrom_zk_hybrid` with `Game.advantage` at most `2 * q / √(2 ^ λ)`
   (no `√τ` loss) for subnormalized adversaries (`‖(D tr).init‖ ≤ 1`).
2. **Adaptive straight-line deterministic-RBR QROM knowledge soundness for ideal-commitment
   `voleItHIdeal5MoveGrindingIOP`**:
   `voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded` specializes
   `bcs_qrom_deterministic_rbr_knowledge_soundness_expanded` (at `r = 2`, `d = 0`, `K = 2`) using
   the witness-only RBR bound `voleItHIdeal5MoveGrinding_exists_witness_rbr`, obtaining the sharper
   escape rate `max |F|⁻¹ (d_zk / 2 ^ λ)` without `IsUniversalHash` on `H_vh`, for sub-normalized
   two-channel adversaries (`‖A.init‖ ≤ 1`).

Two inline private examples check strict non-vacuity (`0 < LHS ≤ RHS < 1`): a 1-query coupled
salted-RO ideal-leaf hybrid witness (`λ = 4`, `τ = 1`, `w ≠ 0`, `Seed := BitString 4`, same `s`
entering `overrideChallengedLeaves` and `H (emb (0, s 0))`, `LHS = 1 / 32 ≤ 1 / 2 < 1`), and a
concrete `TwoChannelQromAlg` witness over `BinaryField 16` (`λ = 16`, `τ = 1`, `w_grind = 1`,
`σ = 16`, `Q_MT = Q_FS = 1`, satisfiable relation, `0 < pAcc`, `0 < pFail ≤ rhs < 1`).

## Scope

* **Ideal-leaf / ideal-mask opening-and-commitment step (#4987):**
  `voleItHIdealLeaf_transcript_qrom_zk_hybrid` models only the three fields
  `(openingView, hiddenCom, maskedWitness)` for a fixed challenge `iDelta` and an independent
  uniform VOLE mask `u` (not derived from OneTree leaves, with no QuickSilver check messages
  `uTilde`/`qsReply`, no receiver VOLE tags, and no PRG-tree hop from real OneTree seeds to
  independent uniform challenged leaves).
* **Ideal-commitment grinding BCS step (#4987):** `voleItHIdeal5MoveGrindingIOP` commits
  `(w, v, uTrees)` directly in round 0 rather than coupling them through a BAVC tree, so this is an
  intermediate step toward full FAEST, not full BAVC-backed FAEST security.
* **Deterministic-extraction RBR (#6042, #5293):** the QROM knowledge-soundness theorem relies on
  `IOPDeterministicRoundByRoundKnowledgeSoundness` and a fixed deterministic two-channel query
  schedule over finite oracle domains; general probabilistic and state-restoration knowledge
  soundness remain open in #6042 and #5293.
* **Norm hypotheses:** both `voleItHIdealLeaf_transcript_qrom_zk_hybrid` and the BCS QROM theorem
  allow sub-normalized initial states (`‖init‖ ≤ 1`).
* **Source correspondence:** original explicit-constant compositions motivated by
  [BaumEtAl2025FAEST] (Sections 9.4.2, 9.5.4, and 9.7) and by [BaumBMRS2023], [AHU2019],
  [CMS2019], and [Zhandry2019] (locators not verified); no internal theorem or lemma equivalence
  is claimed.

## Main definitions

* `Cslib.Crypto.FAEST.VoleItHOpeningView`, `oneTreeOpeningView`: verifier-visible OneTree opening
  record `(tOpenOk, seeds)` reconstructed from co-path seeds.
* `Cslib.Crypto.FAEST.overrideChallengedLeaves`: updates each challenged OneTree leaf
  `posInTreeFin p i (iDelta i)` with `s i` while leaving all other nodes unchanged.
* `Cslib.Crypto.FAEST.VoleItHZkTranscript`: opening-and-commitment transcript record
  `(openingView, hiddenCom, maskedWitness)`.
* `Cslib.Crypto.FAEST.voleItHIdealLeafSaltedGame`,
  `Cslib.Crypto.FAEST.voleItHIdealLeafIdealGame`: coupled salted shared-RO and ideal simulator
  transcript `Cslib.Crypto.Game`s.

## Main results

* `Cslib.Crypto.FAEST.oneTreeOpeningView_eq_of_copath_agree`,
  `overrideChallengedLeaves_apply_challenged`, `overrideChallengedLeaves_eq_of_mem_copath`:
  OneTree co-path localization and challenged-leaf override properties.
* `Cslib.Crypto.FAEST.voleItHIdealLeaf_transcript_qrom_zk_hybrid`: ideal-leaf / ideal-mask
  salted-RO vs. ideal simulator QROM bound `2 * q / √(2 ^ λ)`.
* `voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded`:
  expanded adaptive straight-line deterministic-RBR QROM knowledge-soundness bound for
  `voleItHIdeal5MoveGrindingIOP`.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head*][BaumBMRS2023], CRYPTO 2023 (locator not verified).
* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST], Version 2.0 (2025),
  Section 9.4.2 (Hiding of `VOLECommit`, printed/PDF pp. 76-78), Section 9.5.4 (FAEST IOP is
  RBR-sound, printed/PDF pp. 90-92), and Section 9.7 (QROM proof, Sections 9.7.1-9.7.6,
  Corollary 9.43, printed/PDF pp. 95-105).
* [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (locator not verified).
* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Cslib.Crypto.Protocols.VOLE Cslib.Crypto.QROM Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal

/-! ### 1. OneTree opening view and salted-RO QROM transcript ZK hybrid -/

section ZkHybrid

universe u

/-- Verifier-visible ideal-leaf OneTree opening view: the `T_open` sibling-cap flag together with
the reconstructed leaf seeds (`none` at each challenged leaf `iDelta i`). -/
@[ext]
structure VoleItHOpeningView (p : FaestBavcParams) (Seed : Type*) where
  /-- Whether `iDelta` satisfies the `T_open` co-path sibling cap. -/
  tOpenOk : Bool
  /-- Reconstructed leaf seeds, masked to `none` at each challenged leaf `iDelta i`. -/
  seeds : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → Option Seed
  deriving DecidableEq

/-- Canonical `Fintype` instance for `VoleItHOpeningView`. -/
instance instFintypeVoleItHOpeningView {p : FaestBavcParams} {Seed : Type*} [Fintype Seed] :
    Fintype (VoleItHOpeningView p Seed) :=
  Fintype.ofEquiv (Bool × (∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → Option Seed))
    ⟨fun x => ⟨x.1, x.2⟩, fun v => (v.tOpenOk, v.seeds), fun _ => rfl, fun _ => rfl⟩

/-- Verifier-visible OneTree opening view reconstructed from the co-path sibling table `copathVal`
for challenge `iDelta`. -/
@[expose] def oneTreeOpeningView (p : FaestBavcParams) {Seed : Type*}
    (expand : Seed → ℕ → Seed × Seed)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathVal : Fin (2 * p.totalLeavesL - 1) → Seed) : VoleItHOpeningView p Seed where
  tOpenOk := tOpenAccepted p iDelta
  seeds i j :=
    if j = iDelta i then none
    else some (reconstructOneTreeSeed expand
      (markedSet p.totalLeavesL (challengedLeafSet p iDelta)) copathVal (posInTreeFin p i j))

/-- `oneTreeOpeningView` depends on `copathVal` only at `copathSiblings`. -/
theorem oneTreeOpeningView_eq_of_copath_agree (p : FaestBavcParams) {Seed : Type*}
    (expand : Seed → ℕ → Seed × Seed)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    {c₁ c₂ : Fin (2 * p.totalLeavesL - 1) → Seed}
    (hcop : ∀ x ∈ copathSiblings p.totalLeavesL
        (markedSet p.totalLeavesL (challengedLeafSet p iDelta)), c₁ x = c₂ x) :
    oneTreeOpeningView p expand iDelta c₁ = oneTreeOpeningView p expand iDelta c₂ := by
  refine VoleItHOpeningView.ext rfl (funext fun i => funext fun j => ?_)
  dsimp only [oneTreeOpeningView]
  split_ifs with hji
  · rfl
  · exact congrArg some (reconstructOneTreeSeed_eq_of_copath_agree expand
      (fun _ => root_mem_of_isMarkedClosure
        (isMarkedClosure_markedSet (challengedLeafSet_leaves p iDelta))
        (challengedLeafSet_nonempty p iDelta))
      c₁ c₂ hcop _ (posInTreeFin_not_mem_markedSet p iDelta hji))

/-- Replace each challenged leaf `posInTreeFin p i (iDelta i)` in a OneTree node-seed table `c`
with `s i`, leaving every other node unchanged. -/
@[expose] noncomputable def overrideChallengedLeaves (p : FaestBavcParams) {Seed : Type*}
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (c : Fin (2 * p.totalLeavesL - 1) → Seed) (s : Fin p.tau → Seed) :
    Fin (2 * p.totalLeavesL - 1) → Seed :=
  Function.extend (fun i => posInTreeFin p i (iDelta i)) s c

/-- `overrideChallengedLeaves` installs `s i` at the `i`-th challenged leaf
`posInTreeFin p i (iDelta i)`. -/
theorem overrideChallengedLeaves_apply_challenged (p : FaestBavcParams) {Seed : Type*}
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (c : Fin (2 * p.totalLeavesL - 1) → Seed) (s : Fin p.tau → Seed) (i : Fin p.tau) :
    overrideChallengedLeaves p iDelta c s (posInTreeFin p i (iDelta i)) = s i :=
  Function.Injective.extend_apply
    (fun i₁ i₂ h => congrArg Sigma.fst
      (posInTree_injective p (a₁ := ⟨i₁, iDelta i₁⟩) (a₂ := ⟨i₂, iDelta i₂⟩)
        (congrArg Fin.val h))) s c i

/-- `overrideChallengedLeaves` leaves every node in `copathSiblings` untouched. -/
theorem overrideChallengedLeaves_eq_of_mem_copath (p : FaestBavcParams) {Seed : Type*}
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (c : Fin (2 * p.totalLeavesL - 1) → Seed) (s : Fin p.tau → Seed)
    {x : Fin (2 * p.totalLeavesL - 1)}
    (hx : x ∈ copathSiblings p.totalLeavesL
      (markedSet p.totalLeavesL (challengedLeafSet p iDelta))) :
    overrideChallengedLeaves p iDelta c s x = c x := by
  refine Function.extend_apply' s c x fun ⟨i, hi⟩ => ?_
  obtain ⟨_, _, hnotM, _⟩ := Finset.mem_filter.mp hx
  have hmemM : posInTreeFin p i (iDelta i) ∈
      markedSet p.totalLeavesL (challengedLeafSet p iDelta) :=
    ((isMarkedClosure_markedSet (challengedLeafSet_leaves p iDelta)).leafMem _
      (posInTree_bounds p i (iDelta i)).1).mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact hnotM (hi ▸ hmemM)

/-- Opening-and-commitment transcript record tying together OneTree co-path seed reconstruction,
salted BAVC leaf commitments for the `τ` unopened challenged leaves, and the OTP-masked witness
`w - u`. -/
structure VoleItHZkTranscript (p : FaestBavcParams) (nOut : ℕ) (Seed LeafCom R : Type*) where
  /-- Verifier-visible OneTree opening view reconstructed from the co-path. -/
  openingView : VoleItHOpeningView p Seed
  /-- Submitted leaf commitments for the `τ` unopened challenged leaves. -/
  hiddenCom : Fin p.tau → LeafCom
  /-- Masked witness `d = w - u`. -/
  maskedWitness : Fin nOut → R

/-- Coupled ideal-leaf salted-RO transcript game: draws `c ← copathDist`, a uniform VOLE mask `u`,
a uniform shared random oracle `H`, and uniform hidden leaf seeds
`s : Fin p.tau → BitString p.lambdaBits` **once**, feeding the same `s` into both
`overrideChallengedLeaves p iDelta c s` (inside `oneTreeOpeningView`) and the salted RO commitments
`fun j => H (emb (j, s j))`. -/
@[expose] noncomputable def voleItHIdealLeafSaltedGame {p : FaestBavcParams} {nOut : ℕ}
    {R ι α V W : Type*} [CommRing R] [Fintype R] [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [Fintype V] [Fintype W]
    (expand : BitString p.lambdaBits → ℕ → BitString p.lambdaBits × BitString p.lambdaBits)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathDist : PMF (Fin (2 * p.totalLeavesL - 1) → BitString p.lambdaBits))
    (w : Fin nOut → R)
    (emb : Fin p.tau × BitString p.lambdaBits ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (D : VoleItHZkTranscript p nOut (BitString p.lambdaBits) α R → QuantumOracleAlg ι V W)
    (acc : VoleItHZkTranscript p nOut (BitString p.lambdaBits) α R → Finset (ι × V × W))
    (hinit : ∀ tr, ‖(D tr).init‖ ≤ 1) : Game :=
  copathDist.bind fun c =>
    (uniformOfFintype (Fin nOut → R)).bind fun u =>
      jointQromGame step
        (uniformOfFintype ((ι → α) × (Fin p.tau → BitString p.lambdaBits)))
        Prod.fst
        (fun pHs =>
          ⟨oneTreeOpeningView p expand iDelta (overrideChallengedLeaves p iDelta c pHs.2),
           fun j => pHs.1 (emb (j, pHs.2 j)),
           voleCommitWitness w u⟩)
        D acc (fun _ _ => hinit _)

/-- Witness-independent ideal simulator transcript game: draws `c ← copathDist`, a uniform masked
witness `d`, a uniform random oracle `H`, and independent uniform leaf commitments
`y : Fin p.tau → α`. -/
@[expose] noncomputable def voleItHIdealLeafIdealGame {p : FaestBavcParams} {nOut : ℕ}
    {R ι α V W : Type*} [Fintype R] [Nonempty R] [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [Fintype V] [Fintype W]
    (expand : BitString p.lambdaBits → ℕ → BitString p.lambdaBits × BitString p.lambdaBits)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathDist : PMF (Fin (2 * p.totalLeavesL - 1) → BitString p.lambdaBits))
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (D : VoleItHZkTranscript p nOut (BitString p.lambdaBits) α R → QuantumOracleAlg ι V W)
    (acc : VoleItHZkTranscript p nOut (BitString p.lambdaBits) α R → Finset (ι × V × W))
    (hinit : ∀ tr, ‖(D tr).init‖ ≤ 1) : Game :=
  copathDist.bind fun c =>
    (uniformOfFintype (Fin nOut → R)).bind fun d =>
      saltedROIdealGame step
        (fun y => D ⟨oneTreeOpeningView p expand iDelta c, y, d⟩)
        (fun y => acc ⟨oneTreeOpeningView p expand iDelta c, y, d⟩)
        (fun _ => hinit _)

/-- Ideal-leaf / ideal-mask step (not full VOLEitH or FAEST zero-knowledge; #4987): models only the
coupled opening-and-commitment transcript `(openingView, hiddenCom, maskedWitness)` for a fixed
challenge `iDelta` and an independent uniform VOLE mask `u` (not derived from OneTree leaves, with
no QuickSilver check messages or receiver VOLE tags and no PRG-tree hop). Decoupling `s` from
`oneTreeOpeningView` via `oneTreeOpeningView_eq_of_copath_agree` and
`overrideChallengedLeaves_eq_of_mem_copath`, reindexing `voleCommitWitness w u = w - u` to a
uniform `d`, and applying `advantage_o2h_salted_ro_output_hiding` bounds `Game.advantage` against
the witness-independent simulator by `2 * q / √(2 ^ p.lambdaBits)` (no `√τ` loss; motivated by
[BaumBMRS2023] and [AHU2019], locators not verified). -/
theorem voleItHIdealLeaf_transcript_qrom_zk_hybrid {p : FaestBavcParams} {nOut : ℕ}
    {R : Type u} [CommRing R] [Fintype R]
    (expand : BitString p.lambdaBits → ℕ → BitString p.lambdaBits × BitString p.lambdaBits)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathDist : PMF (Fin (2 * p.totalLeavesL - 1) → BitString p.lambdaBits))
    (w : Fin nOut → R)
    {ι α V W : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    [Fintype V] [Fintype W]
    (emb : Fin p.tau × BitString p.lambdaBits ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (D : VoleItHZkTranscript p nOut (BitString p.lambdaBits) α R → QuantumOracleAlg ι V W)
    (acc : VoleItHZkTranscript p nOut (BitString p.lambdaBits) α R → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ tr, (D tr).queries ≤ q) (hinit : ∀ tr, ‖(D tr).init‖ ≤ 1) :
    Game.advantage
      (voleItHIdealLeafSaltedGame expand iDelta copathDist w emb step D acc hinit)
      (voleItHIdealLeafIdealGame expand iDelta copathDist step D acc hinit) ≤
      2 * (q : ℝ≥0) / NNReal.sqrt ((2 : ℝ≥0) ^ p.lambdaBits) := by
  have hview (c : Fin (2 * p.totalLeavesL - 1) → BitString p.lambdaBits)
      (s : Fin p.tau → BitString p.lambdaBits) :
      oneTreeOpeningView p expand iDelta (overrideChallengedLeaves p iDelta c s) =
        oneTreeOpeningView p expand iDelta c :=
    oneTreeOpeningView_eq_of_copath_agree p expand iDelta
      (fun _ hx => overrideChallengedLeaves_eq_of_mem_copath p iDelta c s hx)
  have hdecouple :
      voleItHIdealLeafSaltedGame expand iDelta copathDist w emb step D acc hinit =
        copathDist.bind fun c =>
          (uniformOfFintype (Fin nOut → R)).bind fun d =>
            saltedRORealGame emb step
              (fun y => D ⟨oneTreeOpeningView p expand iDelta c, y, d⟩)
              (fun y => acc ⟨oneTreeOpeningView p expand iDelta c, y, d⟩)
              (fun _ => hinit _) := by
    unfold voleItHIdealLeafSaltedGame
    congr 1
    funext c
    have hinner (u : Fin nOut → R) :
        jointQromGame step
            (uniformOfFintype ((ι → α) × (Fin p.tau → BitString p.lambdaBits)))
            Prod.fst
            (fun pHs =>
              ⟨oneTreeOpeningView p expand iDelta (overrideChallengedLeaves p iDelta c pHs.2),
               fun j => pHs.1 (emb (j, pHs.2 j)),
               voleCommitWitness w u⟩)
            D acc (fun _ _ => hinit _) =
          saltedRORealGame emb step
            (fun y => D ⟨oneTreeOpeningView p expand iDelta c, y, voleCommitWitness w u⟩)
            (fun y => acc ⟨oneTreeOpeningView p expand iDelta c, y, voleCommitWitness w u⟩)
            (fun _ => hinit _) := by
      simp_rw [hview c]
      exact (jointQromGame_comp step
        (uniformOfFintype ((ι → α) × (Fin p.tau → BitString p.lambdaBits)))
        Prod.fst (fun pHs => fun j => pHs.1 (emb (j, pHs.2 j)))
        (fun y => ⟨oneTreeOpeningView p expand iDelta c, y, voleCommitWitness w u⟩)
        D acc (fun _ _ => hinit _)).trans
        (saltedRORealGame_eq_jointQromGame emb step
          (fun y => D ⟨oneTreeOpeningView p expand iDelta c, y, voleCommitWitness w u⟩)
          (fun y => acc ⟨oneTreeOpeningView p expand iDelta c, y, voleCommitWitness w u⟩)
          (fun _ => hinit _)).symm
    simp_rw [hinner]
    change (uniformOfFintype (Fin nOut → R)).bind
        ((fun d => saltedRORealGame emb step
          (fun y => D ⟨oneTreeOpeningView p expand iDelta c, y, d⟩)
          (fun y => acc ⟨oneTreeOpeningView p expand iDelta c, y, d⟩)
          (fun _ => hinit _)) ∘ voleCommitWitness w) = _
    rw [← PMF.bind_map, voleCommitWitness_uniform]
  rw [hdecouple]
  unfold voleItHIdealLeafIdealGame
  peel_binds c d
  have hro := advantage_o2h_salted_ro_output_hiding emb step
    (fun y => D ⟨oneTreeOpeningView p expand iDelta c, y, d⟩)
    (fun y => acc ⟨oneTreeOpeningView p expand iDelta c, y, d⟩) q
    (fun _ => hq _) (fun _ => hinit _)
  rwa [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hro

end ZkHybrid

/-! ### 2. Adaptive straight-line QROM knowledge soundness for grinding VOLEitH -/

section QromKnowledgeSoundness

/-- Ideal-commitment-model step (not full BAVC-backed VOLEitH or FAEST; #4987): expanded adaptive
straight-line (zero-rewinding) online QROM knowledge soundness for `voleItHIdeal5MoveGrindingIOP`,
specializing `bcs_qrom_deterministic_rbr_knowledge_soundness_expanded` (after [CMS2019] and
[Zhandry2019], locators not verified; general probabilistic and state-restoration knowledge
soundness remain open in #6042 and #5293). Uses the witness-only RBR bound
`voleItHIdeal5MoveGrinding_exists_witness_rbr`, so no `IsUniversalHash` assumption on `H_vh` is
needed and the per-round escape rate is `max |F|⁻¹ (d_zk / 2 ^ λ)`. -/
theorem voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {X Y K_vh : Type} [DecidableEq Y] [DecidableEq K_vh] [Fintype K_vh] [Nonempty K_vh]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams)
    [AddCommGroup (VoleItHChal F K_vh t (BitString pChal.securityBits))]
    [∀ x : VoleItHStmt F n t d_zk, DecidablePred (voleItHRel x)]
    (R_FS : QromRange (VoleItHChal F K_vh t (BitString pChal.securityBits)))
    (H_vh : K_vh → X → Y) (ι : BitString pChal.nonGrindingBits ↪ F)
    (v0 : Fin n → F) (u0 : X) {σ : ℕ}
    {ι_MT ι_FS W : Type*} [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype W] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (encSym : VoleItHSym F X Y n τ d_zk → List Bool)
    (decSym : List Bool → VoleItHSym F X Y n τ d_zk) (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : VoleItHSym F X Y n τ d_zk)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS
      (VoleItHChal F K_vh t (BitString pChal.securityBits)) W → VoleItHStmt F n t d_zk)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS
      (VoleItHChal F K_vh t (BitString pChal.securityBits)) W →
      BCSProof 2 (VoleItHSym F X Y n τ d_zk))
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery (VoleItHStmt F n t d_zk)
      (VoleItHChal F K_vh t (BitString pChal.securityBits)))
    (fsEnc : BCSFSQuery (VoleItHStmt F n t d_zk)
      (VoleItHChal F K_vh t (BitString pChal.securityBits)) → ι_FS)
    (hfs_inv : ∀ a (j : Fin 2)
      (chals : Fin 2 → VoleItHChal F K_vh t (BitString pChal.securityBits)),
      fsDecode (fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j))) =
        (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : VoleItHSym F X Y n τ d_zk, toBits (mtEnc (encSym val)) = encSym val)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS
      (VoleItHChal F K_vh t (BitString pChal.securityBits)) W) (hinit : ‖A.init‖ ≤ 1) :
    let iop := voleItHIdeal5MoveGrindingIOP (t := t) (τ := τ) (d_zk := d_zk) pChal H_vh ι v0 u0
    let ε_rbr : ℝ := max (Fintype.card F : ℝ)⁻¹ ((d_zk : ℝ) / (2 : ℝ) ^ pChal.securityBits)
    let ψ_ext := bcsQromExtractorState (K := 2) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + 2 : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + 2 : ℕ) : ℝ)
    (∀ (P : TwoAdvReg ι_MT (BitString σ) ι_FS
        (VoleItHChal F K_vh t (BitString pChal.securityBits)) W → Prop) [DecidablePred P],
      measureProb ψ_ext (univ.filter fun p => P (bcsAugOrig p.1)) =
        𝔼 H : (ι_MT → BitString σ) ×
            (ι_FS → VoleItHChal F K_vh t (BitString pChal.securityBits)),
          measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter P)) ∧
    measureProb ψ_ext (univ.filter fun p =>
        bcsVerifyFromAcc iop stmt prf (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) = true) =
      (𝔼 H : (ι_MT → BitString σ) ×
          (ι_FS → VoleItHChal F K_vh t (BitString pChal.securityBits)),
        measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter fun a =>
          bcsVerify iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] encSym
            (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true)) ∧
    measureProb ψ_ext (univ.filter (Function.uncurry fun e => Function.uncurry fun D_MT _ =>
        bcsVerifyFromAcc iop stmt prf (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true ∧
        ¬ voleItHRel (stmt (bcsAugOrig e))
          (voleItHIopExtract (stmt (bcsAugOrig e))
            (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) 0
              (prf (bcsAugOrig e)).roots)))) ≤
      12 * Q_FS' ^ 2 * ε_rbr + 12 * Q_MT' ^ 2 * (3 * Q_MT' + 2 * Q_FS') / (2 : ℝ) ^ σ +
        4 / (Fintype.card (VoleItHChal F K_vh t (BitString pChal.securityBits)) : ℝ) +
        4 / (2 : ℝ) ^ σ := by
  classical
  obtain ⟨doomed, goodStep, hks, hesc⟩ :=
    voleItHIdeal5MoveGrinding_exists_witness_rbr (F := F) (n := n) (t := t) (τ := τ)
      (d_zk := d_zk) pChal H_vh ι v0 u0
  have hF_top : (Fintype.card F : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hd_top : (d_zk : ℝ≥0∞) / (2 : ℝ≥0∞) ^ pChal.securityBits ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  have hε_eq : (max (Fintype.card F : ℝ≥0∞)⁻¹
      ((d_zk : ℝ≥0∞) / (2 : ℝ≥0∞) ^ pChal.securityBits)).toReal =
      max (Fintype.card F : ℝ)⁻¹ ((d_zk : ℝ) / (2 : ℝ) ^ pChal.securityBits) := by
    rw [ENNReal.toReal_max hF_top hd_top]
    ennreal_to_real
  obtain ⟨hmarg, hacc, hfail⟩ :=
    bcs_qrom_deterministic_rbr_knowledge_soundness_expanded (K := 2) R_FS x₁₀ x₂₀ w₀ hks
      (ε := max (Fintype.card F : ℝ)⁻¹ ((d_zk : ℝ) / (2 : ℝ) ^ pChal.securityBits))
      (fun x pref π hdom => by
        have hreal := ENNReal.toReal_mono (max_ne_top hF_top hd_top) (hesc x pref π hdom)
        rw [toOuterMeasure_uniformOfFintype_toReal, hε_eq] at hreal
        exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hreal)
      encSym decSym hdec defaultSym stmt prf toBits mtEnc fsDecode fsEnc hfs_inv hmt_leaf
      (fun h0 => absurd rfl h0) (fun _ _ => le_rfl) A hinit
  refine ⟨hmarg, ?_, ?_⟩
  · refine (congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter])).trans
      (hacc.trans (Finset.expect_congr rfl fun _ _ =>
        congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter])))
  · dsimp only at hfail ⊢
    refine (le_of_eq (congrArg (measureProb _) (Finset.ext fun ⟨_, _, _⟩ => by
      simp only [mem_filter, Function.uncurry_apply_pair]))).trans (hfail.trans_eq ?_)
    norm_num

end QromKnowledgeSoundness

/-! ### 3. Inline non-vacuity witnesses -/

section NonVacuity

private abbrev zkWitParams : FaestBavcParams where
  chal := ⟨4, 1, 0, by omega, by omega, by omega⟩
  tOpen := 16

private theorem expect_zmod2_eq_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) :
    (𝔼 H : ι → ZMod 2, if H a = H b then (1 : ℝ) else 0) = 1 / 2 := by
  let flip : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
    Equiv.ofBijective (fun H => Function.update H a (H a + 1))
      (Function.Involutive.bijective fun H => by
        funext x
        by_cases hx : x = a
        · subst hx
          simp only [Function.update_self, add_assoc]
          exact add_eq_left.mpr (by decide : (1 : ZMod 2) + 1 = 0)
        · simp only [Function.update_of_ne hx])
  have hflip : (𝔼 H : ι → ZMod 2, if H a = H b then (1 : ℝ) else 0) =
      𝔼 H : ι → ZMod 2, if H a = H b then (0 : ℝ) else 1 := by
    refine (Fintype.expect_equiv flip _ _ fun H => ?_).symm
    dsimp only [flip, Equiv.ofBijective_apply]
    rw [Function.update_self, Function.update_of_ne hab.symm]
    by_cases h : H a = H b
    · rw [ite_eq_left h, ite_eq_right]
      intro heq
      have : (1 : ZMod 2) = 0 := add_left_cancel (heq.trans (by rw [h, add_zero]))
      exact absurd this (by decide)
    · rw [ite_eq_right h, ite_eq_left]
      have hne : H a ≠ H b := h
      revert hne
      generalize H a = u
      generalize H b = v
      revert u v
      decide
  have hadd : (𝔼 H : ι → ZMod 2, if H a = H b then (1 : ℝ) else 0) +
      (𝔼 H : ι → ZMod 2, if H a = H b then (0 : ℝ) else 1) = 1 := by
    rw [← Finset.expect_add_distrib]
    have h1 : ∀ H : ι → ZMod 2,
        (if H a = H b then (1 : ℝ) else 0) + (if H a = H b then (0 : ℝ) else 1) = 1 := fun H => by
      split_ifs <;> norm_num
    simp only [h1, Finset.expect_const, univ_nonempty]
  rw [← hflip] at hadd
  exact eq_div_of_mul_eq two_ne_zero (by rwa [mul_comm, two_mul])

private theorem zkWit_salted_expect_eq :
    (𝔼 H : Fin 1 × BitString 4 → ZMod 2, 𝔼 s : Fin 1 → BitString 4,
      if H (0, 0) = H (0, s 0) then (1 : ℝ) else 0) = 17 / 32 := by
  rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
  have hterm (s : Fin 1 → BitString 4) :
      (𝔼 H : Fin 1 × BitString 4 → ZMod 2,
        if H (0, 0) = H (0, s 0) then (1 : ℝ) else 0) =
        if s = 0 then (1 : ℝ) else 1 / 2 := by
    by_cases hs : s = 0
    · subst hs
      simp only [Pi.zero_apply, ↓reduceIte, Finset.expect_const, univ_nonempty]
    · rw [ite_eq_right hs]
      refine expect_zmod2_eq_half fun heq => hs (funext fun i => ?_)
      rw [Fin.eq_zero i, ← (Prod.mk.inj heq).2, Pi.zero_apply]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Fin 1 → BitString 4))]
  rw [ite_eq_left rfl, Finset.sum_congr rfl fun s hs => ite_eq_right (mem_erase.mp hs).1,
    Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, BitString.card]
  norm_num

private theorem zkWit_ideal_expect_eq (H : Fin 1 × BitString 4 → ZMod 2) :
    (𝔼 y : Fin 1 → ZMod 2, if H (0, 0) = y 0 then (1 : ℝ) else 0) = 1 / 2 := by
  rw [Fintype.expect_eq_sum_div_card,
    Finset.sum_eq_single (fun _ => H (0, 0))
      (fun y _ hy => ite_eq_right fun h => hy (funext fun i => by rw [Fin.eq_zero i, h]))
      (fun h => (h (mem_univ _)).elim),
    ite_eq_left rfl, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

private noncomputable def zkWitD :
    VoleItHZkTranscript zkWitParams 1 (BitString 4) (ZMod 2) (ZMod 2) →
      QuantumOracleAlg (Fin 1 × BitString 4) (ZMod 2) Unit := fun _ =>
  { queries := 1, init := ket ((0, 0), 0, ()), unitary := fun _ => LinearIsometry.id }

private def zkWitAcc :
    VoleItHZkTranscript zkWitParams 1 (BitString 4) (ZMod 2) (ZMod 2) →
      Finset ((Fin 1 × BitString 4) × ZMod 2 × Unit) :=
  fun tr => {((0, 0), tr.hiddenCom 0, ())}

private theorem zkWitD_init : ∀ tr, ‖(zkWitD tr).init‖ ≤ 1 :=
  fun _ => (norm_ket _).le

private theorem zkWit_run (tr : VoleItHZkTranscript zkWitParams 1 (BitString 4) (ZMod 2) (ZMod 2))
    (H : Fin 1 × BitString 4 → ZMod 2) :
    measureProb ((zkWitD tr).run addStep H) (zkWitAcc tr) =
      if H (0, 0) = tr.hiddenCom 0 then (1 : ℝ) else 0 := by
  simp only [zkWitD, zkWitAcc, QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue,
    LinearIsometry.id_apply, valueOracle_addStep_ket, zero_add, measureProb_ket, mem_singleton,
    Prod.mk.injEq, true_and, and_true]

private theorem zkWit_ideal_succProb
    (expand : BitString 4 → ℕ → BitString 4 × BitString 4)
    (iDelta : ∀ i : Fin zkWitParams.tau, Fin (2 ^ zkWitParams.treeDepth i.val))
    (c₀ : Fin (2 * zkWitParams.totalLeavesL - 1) → BitString 4) :
    (Game.succProbability
      (voleItHIdealLeafIdealGame expand iDelta (PMF.pure c₀) addStep zkWitD zkWitAcc
        zkWitD_init) : ℝ) = 1 / 2 := by
  simp only [voleItHIdealLeafIdealGame, PMF.pure_bind, Game.coe_succProbability,
    PMF.bind_apply_toReal]
  have htr (d : Fin 1 → ZMod 2) :
      ((saltedROIdealGame addStep
        (fun y => zkWitD ⟨oneTreeOpeningView zkWitParams expand iDelta c₀, y, d⟩)
        (fun y => zkWitAcc ⟨oneTreeOpeningView zkWitParams expand iDelta c₀, y, d⟩)
        (fun _ => zkWitD_init _)) true).toReal = 1 / 2 := by
    rw [← Game.coe_succProbability, succProbability_saltedROIdealGame,
      Real.coe_toNNReal _ (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        measureProb_nonneg _ _)]
    simp only [zkWit_run]
    change (𝔼 H : Fin 1 × BitString 4 → ZMod 2,
      𝔼 y : Fin 1 → ZMod 2, if H (0, 0) = y 0 then (1 : ℝ) else 0) = 1 / 2
    simp only [zkWit_ideal_expect_eq, Finset.expect_const, univ_nonempty]
  simp_rw [htr, ← sum_mul, sum_toReal, one_mul]

private theorem zkWit_salted_succProb
    (expand : BitString 4 → ℕ → BitString 4 × BitString 4)
    (iDelta : ∀ i : Fin zkWitParams.tau, Fin (2 ^ zkWitParams.treeDepth i.val))
    (c₀ : Fin (2 * zkWitParams.totalLeavesL - 1) → BitString 4)
    (w : Fin 1 → ZMod 2) :
    (Game.succProbability
      (voleItHIdealLeafSaltedGame expand iDelta (PMF.pure c₀) w
        (Function.Embedding.refl _) addStep zkWitD zkWitAcc zkWitD_init) : ℝ) = 17 / 32 := by
  simp only [voleItHIdealLeafSaltedGame, PMF.pure_bind, Game.coe_succProbability,
    PMF.bind_apply_toReal]
  have htr (u : Fin 1 → ZMod 2) :
      ((jointQromGame addStep
        (uniformOfFintype
          ((Fin 1 × BitString 4 → ZMod 2) × (Fin 1 → BitString 4)))
        Prod.fst
        (fun pHs =>
          ⟨oneTreeOpeningView zkWitParams expand iDelta
            (overrideChallengedLeaves zkWitParams iDelta c₀ pHs.2),
           fun j => pHs.1 (Function.Embedding.refl _ (j, pHs.2 j)),
           voleCommitWitness w u⟩)
        zkWitD zkWitAcc (fun _ _ => zkWitD_init _)) true).toReal = 17 / 32 := by
    rw [← Game.coe_succProbability, succProbability_jointQromGame,
      Real.coe_toNNReal _ (sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)),
      ← zkWit_salted_expect_eq]
    simp only [Function.Embedding.refl_apply, zkWit_run, uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum, Fintype.sum_prod_type,
      Fintype.card_prod, Nat.cast_mul, mul_inv, mul_assoc]
  simp_rw [htr, ← sum_mul, sum_toReal, one_mul]

-- Non-vacuity witness for `voleItHIdealLeaf_transcript_qrom_zk_hybrid` (`λ = 4`, `τ = 1`, `q = 1`,
-- nonzero `w`, coupled `s : Fin 1 → BitString 4` entering both `overrideChallengedLeaves` and
-- `H (emb (0, s 0))`): exact `Game.advantage = 1 / 32`, bounded by `1 / 2 < 1`.
private example :
    let iDelta : ∀ i : Fin zkWitParams.tau, Fin (2 ^ zkWitParams.treeDepth i.val) := fun _ => 0
    let expand : BitString 4 → ℕ → BitString 4 × BitString 4 := fun s _ => (s, fun i => !s i)
    let c₀ : Fin (2 * zkWitParams.totalLeavesL - 1) → BitString 4 := fun _ => 0
    let s₁ : Fin zkWitParams.tau → BitString 4 := fun _ => fun _ => true
    let w : Fin 1 → ZMod 2 := fun _ => 1
    let lhs := Game.advantage
      (voleItHIdealLeafSaltedGame expand iDelta (PMF.pure c₀) w
        (Function.Embedding.refl _) addStep zkWitD zkWitAcc zkWitD_init)
      (voleItHIdealLeafIdealGame expand iDelta (PMF.pure c₀) addStep zkWitD zkWitAcc zkWitD_init)
    let rhs : ℝ≥0 := 2 * (1 : ℝ≥0) / NNReal.sqrt ((2 : ℝ≥0) ^ zkWitParams.lambdaBits)
    w ≠ 0 ∧
      overrideChallengedLeaves zkWitParams iDelta c₀ s₁ (posInTreeFin zkWitParams 0 0) = s₁ 0 ∧
      s₁ 0 ≠ c₀ (posInTreeFin zkWitParams 0 0) ∧
      lhs = 1 / 32 ∧ rhs = 1 / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  intro iDelta expand c₀ s₁ w lhs rhs
  have hlhs : lhs = 1 / 32 := NNReal.coe_injective (by
    dsimp only [lhs]
    rw [Game.coe_advantage, zkWit_salted_succProb, zkWit_ideal_succProb]
    norm_num)
  have hrhs : rhs = 1 / 2 := NNReal.coe_injective (by
    dsimp only [rhs, zkWitParams, FaestBavcParams.lambdaBits]
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, Real.coe_sqrt,
      NNReal.coe_pow]
    rw [show (2 : ℝ) ^ (4 : ℕ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num)
  have hbound := voleItHIdealLeaf_transcript_qrom_zk_hybrid expand iDelta (PMF.pure c₀) w
    (Function.Embedding.refl _) addStep zkWitD zkWitAcc 1 (fun _ => le_rfl) zkWitD_init
  refine ⟨fun h => absurd (congrFun h 0) (by decide),
    overrideChallengedLeaves_apply_challenged zkWitParams iDelta c₀ s₁ 0,
    fun h => absurd (congrFun h 0) (by decide),
    hlhs, hrhs, hlhs ▸ by norm_num, by simpa only [Nat.cast_one] using hbound,
    hrhs ▸ by norm_num⟩

private abbrev VoleQromF : Type := BinaryField 16

private noncomputable def voleQromBits : VoleQromF ≃+ BitString 16 :=
  BinaryField.equivBits (by decide)

private abbrev voleQromChalParams : ChallengeParams where
  securityBits := 16
  repetitions := 1
  grindingBits := 1
  grindingBits_le := by omega
  repetitions_pos := by omega
  repetitions_le := by omega

private noncomputable def voleQromEmb : BitString 15 ↪ VoleQromF :=
  BinaryField.embed (by decide) (by decide)

private abbrev VoleQromStmt : Type := VoleItHStmt VoleQromF 1 1 1
private abbrev VoleQromSym : Type := VoleItHSym VoleQromF Unit Unit 1 1 1
private abbrev VoleQromChal : Type := VoleItHChal VoleQromF Unit 1 (BitString 16)

private noncomputable def voleQromChalEquiv : VoleQromChal ≃ BitString (16 + 16) where
  toFun c := Fin.append (voleQromBits (c.chi 0)) c.delta
  invFun b := ⟨(), fun _ => voleQromBits.symm (fstBits b), sndBits b⟩
  left_inv c := by
    rcases c with ⟨⟨⟩, χ, cd⟩
    simp only [fstBits_append, sndBits_append, AddEquiv.symm_apply_apply, VoleItHChal.mk.injEq,
      true_and, and_true]
    exact funext fun i => by rw [Fin.eq_zero i]
  right_inv b := by
    dsimp only
    rw [AddEquiv.apply_symm_apply, append_fstBits_sndBits]

private noncomputable local instance : AddCommGroup VoleQromChal :=
  Equiv.addCommGroup voleQromChalEquiv

private noncomputable def voleQromFsRange : QromRange VoleQromChal :=
  QromRange.ofAddEquiv voleQromChalEquiv.addEquiv (bitStringQromRange 32)

private noncomputable def voleQromSymEquiv : VoleQromSym ≃ BitString (16 + 16) ⊕ BitString 16 where
  toFun
    | .inl com => .inl (Fin.append (voleQromBits (com.w 0)) (voleQromBits (com.v 0)))
    | .inr rep => .inr (voleQromBits (rep.qsReply 0))
  invFun
    | .inl b => .inl ⟨fun _ => voleQromBits.symm (fstBits b),
        fun _ => voleQromBits.symm (sndBits b), fun _ => ()⟩
    | .inr b => .inr ⟨(), fun _ => voleQromBits.symm b⟩
  left_inv
    | .inl ⟨w, v, u⟩ => by
      simp only [fstBits_append, sndBits_append, AddEquiv.symm_apply_apply, Sum.inl.injEq,
        VoleItHCommit.mk.injEq]
      exact ⟨funext fun i => by rw [Fin.eq_zero i], funext fun i => by rw [Fin.eq_zero i],
        trivial⟩
    | .inr ⟨⟨⟩, qs⟩ => by
      simp only [AddEquiv.symm_apply_apply, Sum.inr.injEq, VoleItHReply.mk.injEq, true_and]
      exact funext fun i => by rw [Fin.eq_zero i]
  right_inv
    | .inl b => by simp only [AddEquiv.apply_symm_apply, append_fstBits_sndBits]
    | .inr b => by simp only [AddEquiv.apply_symm_apply]

private noncomputable local instance : Fintype VoleQromSym :=
  Fintype.ofEquiv _ voleQromSymEquiv.symm

private noncomputable local instance : DecidableEq VoleQromSym :=
  voleQromSymEquiv.decidableEq

private noncomputable def voleQromEncSym (s : VoleQromSym) : List Bool :=
  match voleQromSymEquiv s with
  | .inl b => false :: List.ofFn b
  | .inr b => true :: List.ofFn b

private noncomputable def voleQromDecSym : List Bool → VoleQromSym
  | false :: rest => voleQromSymEquiv.symm (.inl (BitString.ofList 32 rest))
  | true :: rest => voleQromSymEquiv.symm (.inr (BitString.ofList 16 rest))
  | [] => .inl ⟨0, 0, fun _ => ()⟩

private theorem voleQromDecSym_leftInv : Function.LeftInverse voleQromDecSym voleQromEncSym :=
  fun s => by
    dsimp only [voleQromEncSym]
    cases h : voleQromSymEquiv s <;>
      simp only [voleQromDecSym, BitString.ofList_ofFn, ← h, Equiv.symm_apply_apply]

private noncomputable def voleQromSatStmt : VoleQromStmt :=
  ⟨fun _ => MvPolynomial.X 0, fun _ => by simp only [MvPolynomial.totalDegree_X, le_refl]⟩

private noncomputable def voleQromUnsatStmt : VoleQromStmt :=
  ⟨fun _ => 1, fun _ => by simp only [MvPolynomial.totalDegree_one, Nat.zero_le]⟩

private theorem voleQrom_unsatStmt_false (w : Fin 1 → VoleQromF) :
    ¬ voleItHRel voleQromUnsatStmt w := fun h => by
  have h0 := h 0
  simp only [voleQromUnsatStmt, map_one] at h0
  exact one_ne_zero h0

private noncomputable local instance (x : VoleQromStmt) : DecidablePred (voleItHRel x) :=
  fun w => inferInstanceAs (Decidable (∀ i : Fin 1, MvPolynomial.eval w (x.constraints i) = 0))

private noncomputable def voleQromDefaultSym : VoleQromSym := .inl ⟨0, 0, fun _ => ()⟩

private noncomputable def voleQromPrf : BCSProof 2 VoleQromSym where
  roots _ := List.ofFn (0 : BitString 16)
  openings := [⟨.inl ⟨0, 0, fun _ => ()⟩, []⟩, ⟨.inr ⟨(), 0⟩, []⟩]

private abbrev VoleQromFsDom : Type := Σ j : Fin 2, Fin j.val → VoleQromChal

private noncomputable local instance : DecidableEq VoleQromFsDom := Classical.decEq _

private noncomputable def voleQromFsDecode :
    VoleQromFsDom → BCSFSQuery VoleQromStmt VoleQromChal
  | ⟨j, ch⟩ => (voleQromUnsatStmt, rootPrefix voleQromPrf.roots j, List.ofFn ch)

private noncomputable def voleQromFsEnc :
    BCSFSQuery VoleQromStmt VoleQromChal → VoleQromFsDom :=
  have : Nonempty VoleQromFsDom := ⟨⟨0, Fin.elim0⟩⟩
  Function.invFun voleQromFsDecode

private theorem voleQrom_hfs_inv
    (_a : TwoAdvReg VoleQromSym (BitString 16) VoleQromFsDom VoleQromChal Unit)
    (j : Fin 2) (chals : Fin 2 → VoleQromChal) :
    voleQromFsDecode (voleQromFsEnc (voleQromUnsatStmt, rootPrefix voleQromPrf.roots j,
        List.ofFn (prefixChallenges chals j))) =
      (voleQromUnsatStmt, rootPrefix voleQromPrf.roots j,
        List.ofFn (prefixChallenges chals j)) := by
  have : Nonempty VoleQromFsDom := ⟨⟨0, Fin.elim0⟩⟩
  exact Function.invFun_eq ⟨⟨j, prefixChallenges chals j⟩, rfl⟩

private noncomputable def voleQromAlg :
    TwoChannelQromAlg VoleQromSym (BitString 16) VoleQromFsDom VoleQromChal Unit where
  sched := [false, true]
  init := ket ((voleQromDefaultSym, 0), (⟨0, Fin.elim0⟩, 0), ())
  unitary _ := LinearIsometry.id

private noncomputable def voleQromZeroChal : VoleQromChal := ⟨(), 0, 0⟩

private theorem voleQrom_verify_zero :
    bcsVerify (voleItHIdeal5MoveGrindingIOP (t := 1) (τ := 1) (d_zk := 1) voleQromChalParams
        (fun (_ : Unit) (_ : Unit) => ()) voleQromEmb 0 ())
      (fun _ _ => List.ofFn (0 : BitString 16)) [] voleQromEncSym
      (chainedFS ((fun _ : VoleQromFsDom => voleQromZeroChal) ∘ voleQromFsEnc))
      voleQromUnsatStmt voleQromPrf = true := by
  have hch : bcsChallenge
      (chainedFS ((fun _ : VoleQromFsDom => voleQromZeroChal) ∘ voleQromFsEnc))
      voleQromUnsatStmt voleQromPrf.roots = fun _ => voleQromZeroChal := rfl
  have hgrind : grindingAccepted voleQromChalParams (0 : BitString 16) = true :=
    (grindingAccepted_eq_true_iff voleQromChalParams 0).mpr fun _ => rfl
  dsimp only [bcsVerify]
  rw [hch]
  simp only [voleItHIdeal5MoveGrindingIOP, voleItHIdeal5MoveIOPWith, voleQromPrf,
    voleQromZeroChal, grindingDecode, hgrind, ↓reduceDIte, List.length_cons, List.length_nil,
    beq_self_eq_true, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    List.map_cons, List.map_nil, MerkleOpening.verify, merkleVerify, merkleRootOfPath,
    pow_zero, Fin.val_zero, Nat.zero_lt_one, decide_true, Bool.and_true, Bool.true_and,
    decide_eq_true_eq, voleItHBatchPoly, Pi.zero_apply, Polynomial.C_0,
    zero_mul, sum_const_zero, Polynomial.eval_zero, qsPolySum]
  exact fun _ => trivial

@[instance_reducible]
private noncomputable def voleQromExtFintype :
    Fintype (TwoAdvReg VoleQromSym (BitString 16) VoleQromFsDom VoleQromChal
        (BcsAugWork 2 0 16 2 VoleQromSym VoleQromFsDom VoleQromChal Unit) ×
      (OracleDB VoleQromSym (BitString 16) × OracleDB VoleQromFsDom VoleQromChal)) :=
  @instFintypeProd _ _
    (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance
      (inferInstanceAs (Fintype (Unit ×
        TwoAdvReg VoleQromSym (BitString 16) VoleQromFsDom VoleQromChal Unit ×
        (Fin 2 → VoleQromChal) × (Fin (2 * (0 + 1)) → BitString 16))))))
    (@instFintypeProd _ _ Pi.instFintype Pi.instFintype)

attribute [local instance] voleQromExtFintype

-- Non-vacuity witness for
-- `voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded` over
-- `BinaryField 16` (`λ = 16`, `τ = 1`, `w_grind = 1`, `σ = 16`, `Q_MT = Q_FS = 1`): non-empty
-- relation, `0 < pAcc`, and `0 < pFail ≤ rhs < 1`.
private example :
    let iop := voleItHIdeal5MoveGrindingIOP (t := 1) (τ := 1) (d_zk := 1) voleQromChalParams
      (fun (_ : Unit) (_ : Unit) => ()) voleQromEmb 0 ()
    let ε_rbr : ℝ := max (Fintype.card VoleQromF : ℝ)⁻¹ ((1 : ℝ) / (2 : ℝ) ^ (16 : ℕ))
    let ψ_ext := bcsQromExtractorState (K := 2) voleQromDefaultSym
      (⟨0, Fin.elim0⟩ : VoleQromFsDom) () iop voleQromEncSym (fun _ => voleQromUnsatStmt)
      (fun _ => voleQromPrf) voleQromDecSym voleQromFsEnc voleQromAlg
    let pAcc := measureProb ψ_ext (univ.filter fun p =>
      bcsVerifyFromAcc iop (fun _ => voleQromUnsatStmt) (fun _ => voleQromPrf)
        (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) = true)
    let pFail := measureProb ψ_ext (univ.filter (Function.uncurry fun e =>
      Function.uncurry fun D_MT _ =>
        bcsVerifyFromAcc iop (fun _ => voleQromUnsatStmt) (fun _ => voleQromPrf)
            (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true ∧
          ¬ voleItHRel voleQromUnsatStmt
            (voleItHIopExtract voleQromUnsatStmt
              (bcsExtractOracles voleQromDecSym voleQromDefaultSym
                (dbToTrace voleQromEncSym D_MT) 0 voleQromPrf.roots))))
    let Q_MT' : ℝ := ((1 + 2 : ℕ) : ℝ)
    let Q_FS' : ℝ := ((1 + 2 : ℕ) : ℝ)
    let rhs : ℝ := 12 * Q_FS' ^ 2 * ε_rbr +
      12 * Q_MT' ^ 2 * (3 * Q_MT' + 2 * Q_FS') / (2 : ℝ) ^ (16 : ℕ) +
      4 / (Fintype.card VoleQromChal : ℝ) + 4 / (2 : ℝ) ^ (16 : ℕ)
    schedCountChan1 voleQromAlg.sched voleQromAlg.sched.length = 1 ∧
      schedCountChan2 voleQromAlg.sched voleQromAlg.sched.length = 1 ∧
      (∃ x : VoleQromStmt, ∃ w : Fin 1 → VoleQromF, voleItHRel x w) ∧
      0 < pAcc ∧ 0 < pFail ∧ pFail ≤ rhs ∧ rhs < 1 := by
  obtain ⟨_, hacc_eq, hfail_le⟩ :=
    voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded
      voleQromChalParams voleQromFsRange (fun (_ : Unit) (_ : Unit) => ()) voleQromEmb 0 ()
      voleQromDefaultSym (⟨0, Fin.elim0⟩ : VoleQromFsDom) () voleQromEncSym voleQromDecSym
      voleQromDecSym_leftInv voleQromDefaultSym (fun _ => voleQromUnsatStmt)
      (fun _ => voleQromPrf) voleQromEncSym voleQromDecSym voleQromFsDecode voleQromFsEnc
      voleQrom_hfs_inv (fun v => congrArg voleQromEncSym (voleQromDecSym_leftInv v))
      voleQromAlg (norm_ket _).le
  intro iop ε_rbr ψ_ext pAcc pFail Q_MT' Q_FS' rhs
  have hreal_pos : 0 < 𝔼 H : (VoleQromSym → BitString 16) × (VoleQromFsDom → VoleQromChal),
      measureProb (voleQromAlg.runAt H.1 H.2 voleQromAlg.sched.length)
        (univ.filter fun _ =>
          bcsVerify iop (fun _ b => List.ofFn (H.1 (voleQromDecSym b))) [] voleQromEncSym
            (chainedFS (H.2 ∘ voleQromFsEnc)) voleQromUnsatStmt voleQromPrf = true) := by
    refine Finset.expect_pos' (fun _ _ => measureProb_nonneg _ _)
      ⟨(fun _ => 0, fun _ => voleQromZeroChal), @Finset.mem_univ _ _ _, ?_⟩
    dsimp only
    rw [Finset.filter_true_of_mem fun _ _ => voleQrom_verify_zero, measureProb_univ,
      voleQromAlg.norm_runAt, show ‖voleQromAlg.init‖ = 1 from norm_ket _, one_pow]
    exact zero_lt_one
  have hacc_pos : 0 < pAcc := hreal_pos.trans_eq hacc_eq.symm
  have hfail_eq : pFail = pAcc := congrArg (measureProb ψ_ext) (Finset.ext fun ⟨_, _, _⟩ => by
    simp only [mem_filter, mem_univ, true_and, Function.uncurry_apply_pair,
      voleQrom_unsatStmt_false, not_false_eq_true, and_true])
  have hsat : ∃ x : VoleQromStmt, ∃ w : Fin 1 → VoleQromF, voleItHRel x w :=
    ⟨voleQromSatStmt, 0, fun _ => by
      simp only [voleQromSatStmt, MvPolynomial.eval_X, Pi.zero_apply]⟩
  refine ⟨rfl, rfl, hsat, hacc_pos, hfail_eq ▸ hacc_pos, ?_, ?_⟩
  · dsimp only [pFail, rhs, ε_rbr, Q_MT', Q_FS'] at hfail_le ⊢
    simpa only [show schedCountChan1 voleQromAlg.sched voleQromAlg.sched.length = 1 from rfl,
      show schedCountChan2 voleQromAlg.sched voleQromAlg.sched.length = 1 from rfl,
      Nat.cast_one] using hfail_le
  · have hF : Fintype.card VoleQromF = 2 ^ 16 := BinaryField.card (by decide)
    have hC : Fintype.card VoleQromChal = 2 ^ 32 := by
      rw [Fintype.card_congr voleQromChalEquiv, BitString.card]
    dsimp only [rhs, ε_rbr, Q_MT', Q_FS']
    rw [hF, hC]
    norm_num

end NonVacuity

end Cslib.Crypto.FAEST
