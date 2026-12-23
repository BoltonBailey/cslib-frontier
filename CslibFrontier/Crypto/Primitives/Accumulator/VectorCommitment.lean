/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MerkleTree
public import CslibFrontier.Crypto.Game.WitnessSearch
public import CslibFrontier.Crypto.Protocols.CatalanoFioreVC
public import CslibFrontier.Crypto.Protocols.KZG
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import Mathlib.Data.List.GetD

/-!
# Vector commitments, subvector commitments, KZG, and Verkle trees

This module formalizes **vector commitments (VCs)** ([CatalanoFiore2013]), **subvector
commitments** ([BonehBunzFisch2019], [KateZaveruchaGoldberg2010]), and **2-level Verkle trees**
([Kuszmaul2019]), with canonical `Cslib.Crypto.Game`-based position-binding and subvector-binding
games and concrete Merkle, Catalano–Fiore, and KZG instantiations.

## Main definitions and results

* `VectorCommitment`, `SubvectorCommitment`, `PositionEquivocation`, `SubvectorEquivocation`,
  `VectorCommitment.positionBindingGame`, `SubvectorCommitment.subvectorBindingGame`,
  `VectorCommitment.verify_updateCommit_updateOpen`,
  `SubvectorCommitment.succProbability_positionBindingGame_le_subvectorBindingGame`.
* Merkle VC (`merkleVC`): `merkleVC_correct`, `succProbability_merkleVC_positionBindingGame_le`.
* Catalano–Fiore VC (`catalanoFioreVC`): `catalanoFioreVC_correct`,
  `catalanoFioreVC_updateCorrect`, `catalanoFioreVC_statelessUpdateCorrect`,
  `succProbability_catalanoFioreVC_positionBindingGame_le`.
* KZG subvector VC (`kzgSubvectorVC`): `kzgSubvectorVC_correct`, `kzgSubvectorVC_subvectorCorrect`,
  `kzgSubvectorVC_updateCorrect`, `kzgSubvectorVC_statelessUpdateCorrect`,
  `succProbability_kzgSubvectorVC_positionBindingGame_le`,
  `kzgSubvectorVC_subvectorEquivocation_relation`.
* 2-level Verkle tree (`VerkleTree`): `VerkleTree.verify_openAt`,
  `VerkleTree.succProbability_positionBindingGame_le`,
  `VerkleTree.succProbability_positionBindingGame_le_homogeneous`.

## Scope

Binding reductions here are concrete / algebraic `Game.succProbability` bounds for arbitrary
adversaries; uniform strict-PPT computational reductions live in
`CslibFrontier/Crypto/Computational/MerkleTree/Binding.lean`,
`CslibFrontier/Crypto/Protocols/CatalanoFioreVC/RSA.lean`, and
`CslibFrontier/Crypto/Computational/KZG/Security.lean`.

## References

* [CatalanoFiore2013], [KateZaveruchaGoldberg2010], [BonehBunzFisch2019], [Kuszmaul2019], and
  [BonehShoup2023] §8.9.
-/

public section

namespace Cslib.Crypto.Primitives.Accumulator

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.CatalanoFioreVC
  Cslib.Crypto.Protocols.KZG Cslib.Probability Polynomial
open scoped NNReal BigOperators

/-! ### Vector commitment and subvector commitment interfaces -/

/-- An updatable vector commitment scheme ([CatalanoFiore2013]) of vector length `q`, parameterized
by public parameters `Params`, message alphabet `Msg`, commitment type `Commit`, single-position
opening proof type `Proof`, and optional auxiliary update hint `Hint` (`Unit` for hint-free
algebraic schemes such as Catalano–Fiore and KZG). -/
structure VectorCommitment (Params : Type) (q : ℕ) (Msg Commit Proof Hint : Type) where
  /-- Probabilistic setup producing public parameters. -/
  setup : PMF Params
  /-- Commit deterministically to a length-`q` vector `m`. -/
  commit : Params → (Fin q → Msg) → Commit
  /-- Open the commitment to `m` at position `i`. -/
  openAt : Params → (Fin q → Msg) → Fin q → Proof
  /-- Publicly verify an opening proof `π` claiming `m[i] = mi` against commitment `C`. -/
  verify : Params → Commit → Fin q → Msg → Proof → Bool
  /-- Update a commitment `C` when position `j` changes from `oldMsg` to `newMsg`. -/
  updateCommit : Params → Commit → Hint → Fin q → Msg → Msg → Commit
  /-- Update an opening proof `π` at position `i` when position `j` changes from `oldMsg` to
  `newMsg`. -/
  updateOpen : Params → Proof → Hint → Fin q → Fin q → Msg → Msg → Proof

/-- A subvector commitment scheme ([BonehBunzFisch2019], [KateZaveruchaGoldberg2010]) extending
`VectorCommitment` with batch opening and verification for arbitrary index subsets `I`. -/
structure SubvectorCommitment (Params : Type) (q : ℕ) (Msg Commit Proof Hint SubProof : Type)
    extends VectorCommitment Params q Msg Commit Proof Hint where
  /-- Produce a single subvector opening proof for all indices in `I`. -/
  openSubvector : Params → (Fin q → Msg) → Finset (Fin q) → SubProof
  /-- Publicly verify a subvector opening `π` for claimed values `vals` on `I` against `C`. -/
  verifySubvector : Params → Commit → Finset (Fin q) → (Fin q → Msg) → SubProof → Bool

namespace VectorCommitment

variable {Params : Type} {q : ℕ} {Msg Commit Proof Hint : Type}
  (vc : VectorCommitment Params q Msg Commit Proof Hint)

/-- Opening correctness on valid parameters `ValidP` and messages `ValidM`. -/
@[expose] def CorrectOn (ValidP : Params → Prop) (ValidM : Params → Fin q → Msg → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ m : Fin q → Msg, (∀ k, ValidM pp k (m k)) → ∀ i : Fin q,
    vc.verify pp (vc.commit pp m) i (m i) (vc.openAt pp m i) = true

/-- Incremental update correctness relative to hint map `mkHint`. -/
@[expose] def UpdateCorrectOn (ValidP : Params → Prop) (ValidM : Params → Fin q → Msg → Prop)
    (mkHint : (Fin q → Msg) → Hint) : Prop :=
  (∀ pp, ValidP pp → ∀ m : Fin q → Msg, (∀ k, ValidM pp k (m k)) → ∀ j newMsg,
    ValidM pp j newMsg →
      vc.updateCommit pp (vc.commit pp m) (mkHint m) j (m j) newMsg =
        vc.commit pp (Function.update m j newMsg)) ∧
  (∀ pp, ValidP pp → ∀ m : Fin q → Msg, (∀ k, ValidM pp k (m k)) → ∀ i j newMsg,
    ValidM pp j newMsg →
      vc.updateOpen pp (vc.openAt pp m i) (mkHint m) i j (m j) newMsg =
        vc.openAt pp (Function.update m j newMsg) i)

/-- **Update verification law**: under `CorrectOn` and `UpdateCorrectOn`, updating an honest
commitment and opening at `i` when position `j` changes to `newMsg` still verifies. -/
theorem verify_updateCommit_updateOpen
    {vc : VectorCommitment Params q Msg Commit Proof Hint} {ValidP : Params → Prop}
    {ValidM : Params → Fin q → Msg → Prop} {mkHint : (Fin q → Msg) → Hint}
    (hcorr : vc.CorrectOn ValidP ValidM) (hupd : vc.UpdateCorrectOn ValidP ValidM mkHint)
    {pp : Params} (hpp : ValidP pp) {m : Fin q → Msg} (hm : ∀ k, ValidM pp k (m k))
    (i j : Fin q) {newMsg : Msg} (hnew : ValidM pp j newMsg) :
    vc.verify pp
      (vc.updateCommit pp (vc.commit pp m) (mkHint m) j (m j) newMsg) i
      (if i = j then newMsg else m i)
      (vc.updateOpen pp (vc.openAt pp m i) (mkHint m) i j (m j) newMsg) = true := by
  rw [hupd.1 pp hpp m hm j newMsg hnew, hupd.2 pp hpp m hm i j newMsg hnew]
  have hm' : ∀ k, ValidM pp k (Function.update m j newMsg k) := fun k => by
    by_cases hkj : k = j
    · subst hkj
      simpa using hnew
    · simpa [Function.update_of_ne hkj] using hm k
  have hval : (if i = j then newMsg else m i) = Function.update m j newMsg i := by
    simp [Function.update_apply]
  rw [hval]
  exact hcorr pp hpp (Function.update m j newMsg) hm' i

/-- Stateless update preservation for hint-free VCs (`Hint = Unit`): any accepting `(C, π)` at
`i` remains accepting after updating `j` from `oldMsg` to `newMsg`. -/
@[expose] def StatelessUpdateCorrectOn
    (vc : VectorCommitment Params q Msg Commit Proof Unit)
    (ValidP : Params → Prop) (ValidM : Params → Fin q → Msg → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ C i j mi oldMsg newMsg π,
    vc.verify pp C i mi π = true → (i = j → mi = oldMsg) → ValidM pp j newMsg →
      vc.verify pp (vc.updateCommit pp C () j oldMsg newMsg) i
        (if i = j then newMsg else mi) (vc.updateOpen pp π () i j oldMsg newMsg) = true

end VectorCommitment

namespace SubvectorCommitment

variable {Params : Type} {q : ℕ} {Msg Commit Proof Hint SubProof : Type}
  (svc : SubvectorCommitment Params q Msg Commit Proof Hint SubProof)

/-- Subvector opening correctness on valid parameters `ValidP` and messages `ValidM`. -/
@[expose] def SubvectorCorrectOn (ValidP : Params → Prop)
    (ValidM : Params → Fin q → Msg → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ m : Fin q → Msg, (∀ k, ValidM pp k (m k)) → ∀ I : Finset (Fin q),
    svc.verifySubvector pp (svc.commit pp m) I m (svc.openSubvector pp m I) = true

end SubvectorCommitment

/-! ### Canonical position-binding and subvector-binding games -/

/-- Candidate position equivocation `(C, i, m₁, m₂, π₁, π₂)` for `positionBindingGame`. -/
@[ext] structure PositionEquivocation (q : ℕ) (Msg Commit Proof : Type) where
  /-- Target commitment `C`. -/
  commitment : Commit
  /-- Target vector index `i`. -/
  index : Fin q
  /-- First claimed message at `index`. -/
  msg₁ : Msg
  /-- Second claimed message at `index`. -/
  msg₂ : Msg
  /-- Opening proof for `msg₁`. -/
  proof₁ : Proof
  /-- Opening proof for `msg₂`. -/
  proof₂ : Proof

/-- Candidate subvector equivocation `(C, I, vals₁, vals₂, π₁, π₂)` for `subvectorBindingGame`. -/
@[ext] structure SubvectorEquivocation (q : ℕ) (Msg Commit SubProof : Type) where
  /-- Target commitment `C`. -/
  commitment : Commit
  /-- Target index subset `I`. -/
  indices : Finset (Fin q)
  /-- First claimed value vector (read on `indices`). -/
  values₁ : Fin q → Msg
  /-- Second claimed value vector (read on `indices`). -/
  values₂ : Fin q → Msg
  /-- Subvector opening proof for `values₁`. -/
  proof₁ : SubProof
  /-- Subvector opening proof for `values₂`. -/
  proof₂ : SubProof

namespace VectorCommitment

variable {Params : Type} {q : ℕ} {Msg Commit Proof Hint : Type}
  (vc : VectorCommitment Params q Msg Commit Proof Hint)

/-- Proposition that `eqv` breaks position binding for `vc` under `pp`. -/
@[expose] def IsPositionEquivocation (pp : Params)
    (eqv : PositionEquivocation q Msg Commit Proof) : Prop :=
  eqv.msg₁ ≠ eqv.msg₂ ∧
    vc.verify pp eqv.commitment eqv.index eqv.msg₁ eqv.proof₁ = true ∧
    vc.verify pp eqv.commitment eqv.index eqv.msg₂ eqv.proof₂ = true

instance [DecidableEq Msg] (pp : Params) (eqv : PositionEquivocation q Msg Commit Proof) :
    Decidable (vc.IsPositionEquivocation pp eqv) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Computable Boolean check for `IsPositionEquivocation`. -/
@[expose] def isPositionEquivocation [DecidableEq Msg] (pp : Params)
    (eqv : PositionEquivocation q Msg Commit Proof) : Bool :=
  decide (vc.IsPositionEquivocation pp eqv)

/-- `isPositionEquivocation` accepts iff `IsPositionEquivocation` holds. -/
@[simp, scoped grind =]
theorem isPositionEquivocation_eq_true_iff [DecidableEq Msg] (pp : Params)
    (eqv : PositionEquivocation q Msg Commit Proof) :
    vc.isPositionEquivocation pp eqv = true ↔ vc.IsPositionEquivocation pp eqv :=
  decide_eq_true_iff

/-- **Position-binding game** ([CatalanoFiore2013]): accept iff `m₁ ≠ m₂` and both openings
verify against `C` at `i`. -/
@[expose] noncomputable def positionBindingGame [DecidableEq Msg]
    (adversary : Params → ProbComp (PositionEquivocation q Msg Commit Proof)) : Game :=
  Game.witnessSearch vc.setup id vc.isPositionEquivocation adversary

/-- Perfect position binding on `vc.setup.support`: no valid position equivocation exists. -/
@[expose] def PerfectPositionBinding : Prop :=
  ∀ pp ∈ vc.setup.support, ∀ eqv : PositionEquivocation q Msg Commit Proof,
    ¬ vc.IsPositionEquivocation pp eqv

/-- Perfect position binding forces zero success probability in `positionBindingGame`. -/
theorem succProbability_positionBindingGame_eq_zero [DecidableEq Msg]
    {vc : VectorCommitment Params q Msg Commit Proof Hint} (hbind : vc.PerfectPositionBinding)
    (adversary : Params → ProbComp (PositionEquivocation q Msg Commit Proof)) :
    Game.succProbability (vc.positionBindingGame adversary) = 0 :=
  Game.succProbability_witnessSearch_eq_zero
    (fun pp hpp eqv => Bool.eq_false_iff.mpr fun ht =>
      hbind pp hpp eqv ((vc.isPositionEquivocation_eq_true_iff pp eqv).mp ht))
    adversary

/-- Concrete position-binding reduction via a deterministic extractor `extract`. -/
theorem succProbability_positionBindingGame_le [DecidableEq Msg] {Witness : Type}
    (Hard : Params → Witness → Bool)
    (extract : Params → PositionEquivocation q Msg Commit Proof → Witness)
    (hextract : ∀ pp ∈ vc.setup.support, ∀ eqv,
      vc.IsPositionEquivocation pp eqv → Hard pp (extract pp eqv) = true)
    (adversary : Params → ProbComp (PositionEquivocation q Msg Commit Proof)) :
    Game.succProbability (vc.positionBindingGame adversary) ≤
      Game.succProbability
        (Game.witnessSearch vc.setup id Hard (fun pp => extract pp <$> adversary pp)) :=
  Game.succProbability_witnessSearch_le extract
    (fun pp hpp eqv heqv =>
      hextract pp hpp eqv ((vc.isPositionEquivocation_eq_true_iff pp eqv).mp heqv))
    adversary

end VectorCommitment

namespace SubvectorCommitment

variable {Params : Type} {q : ℕ} {Msg Commit Proof Hint SubProof : Type}
  (svc : SubvectorCommitment Params q Msg Commit Proof Hint SubProof)

/-- Proposition that `eqv` breaks subvector binding for `svc` under `pp`. -/
@[expose] def IsSubvectorEquivocation (pp : Params)
    (eqv : SubvectorEquivocation q Msg Commit SubProof) : Prop :=
  (∃ i ∈ eqv.indices, eqv.values₁ i ≠ eqv.values₂ i) ∧
    svc.verifySubvector pp eqv.commitment eqv.indices eqv.values₁ eqv.proof₁ = true ∧
    svc.verifySubvector pp eqv.commitment eqv.indices eqv.values₂ eqv.proof₂ = true

instance [DecidableEq Msg] (pp : Params) (eqv : SubvectorEquivocation q Msg Commit SubProof) :
    Decidable (svc.IsSubvectorEquivocation pp eqv) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Computable Boolean check for `IsSubvectorEquivocation`. -/
@[expose] def isSubvectorEquivocation [DecidableEq Msg] (pp : Params)
    (eqv : SubvectorEquivocation q Msg Commit SubProof) : Bool :=
  decide (svc.IsSubvectorEquivocation pp eqv)

/-- `isSubvectorEquivocation` accepts iff `IsSubvectorEquivocation` holds. -/
@[simp, scoped grind =]
theorem isSubvectorEquivocation_eq_true_iff [DecidableEq Msg] (pp : Params)
    (eqv : SubvectorEquivocation q Msg Commit SubProof) :
    svc.isSubvectorEquivocation pp eqv = true ↔ svc.IsSubvectorEquivocation pp eqv :=
  decide_eq_true_iff

/-- **Subvector-binding game**: accept iff `vals₁` and `vals₂` disagree on `I` while both proofs
verify against `C`. -/
@[expose] noncomputable def subvectorBindingGame [DecidableEq Msg]
    (adversary : Params → ProbComp (SubvectorEquivocation q Msg Commit SubProof)) : Game :=
  Game.witnessSearch svc.setup id svc.isSubvectorEquivocation adversary

/-- Perfect subvector binding on `svc.setup.support`. -/
@[expose] def PerfectSubvectorBinding : Prop :=
  ∀ pp ∈ svc.setup.support, ∀ eqv : SubvectorEquivocation q Msg Commit SubProof,
    ¬ svc.IsSubvectorEquivocation pp eqv

/-- Perfect subvector binding forces zero success probability in `subvectorBindingGame`. -/
theorem succProbability_subvectorBindingGame_eq_zero [DecidableEq Msg]
    {svc : SubvectorCommitment Params q Msg Commit Proof Hint SubProof}
    (hbind : svc.PerfectSubvectorBinding)
    (adversary : Params → ProbComp (SubvectorEquivocation q Msg Commit SubProof)) :
    Game.succProbability (svc.subvectorBindingGame adversary) = 0 :=
  Game.succProbability_witnessSearch_eq_zero
    (fun pp hpp eqv => Bool.eq_false_iff.mpr fun ht =>
      hbind pp hpp eqv ((svc.isSubvectorEquivocation_eq_true_iff pp eqv).mp ht))
    adversary

/-- Embed a single-position equivocation as a singleton subvector equivocation on `{eqv.index}`. -/
@[expose] def positionToSubvectorEquivocation {q : ℕ} {Msg Commit Proof : Type}
    (eqv : PositionEquivocation q Msg Commit Proof) :
    SubvectorEquivocation q Msg Commit Proof :=
  ⟨eqv.commitment, {eqv.index}, fun _ => eqv.msg₁, fun _ => eqv.msg₂, eqv.proof₁, eqv.proof₂⟩

/-- **Subvector binding implies position binding** when singleton subvector verification agrees
with single-position verification on `svc.setup.support`. -/
theorem succProbability_positionBindingGame_le_subvectorBindingGame [DecidableEq Msg]
    (svc : SubvectorCommitment Params q Msg Commit Proof Hint Proof)
    (hsing : ∀ pp ∈ svc.setup.support, ∀ C i vals π,
      svc.verifySubvector pp C {i} vals π = svc.verify pp C i (vals i) π)
    (adversary : Params → ProbComp (PositionEquivocation q Msg Commit Proof)) :
    Game.succProbability (svc.toVectorCommitment.positionBindingGame adversary) ≤
      Game.succProbability
        (svc.subvectorBindingGame
          (fun pp => positionToSubvectorEquivocation <$> adversary pp)) :=
  svc.toVectorCommitment.succProbability_positionBindingGame_le
    svc.isSubvectorEquivocation (fun _ eqv => positionToSubvectorEquivocation eqv)
    (fun pp hpp eqv ⟨hne, hv₁, hv₂⟩ => by
      rw [svc.isSubvectorEquivocation_eq_true_iff]
      refine ⟨⟨eqv.index, Finset.mem_singleton_self _, hne⟩, ?_, ?_⟩
      · simpa [positionToSubvectorEquivocation, hsing pp hpp] using hv₁
      · simpa [positionToSubvectorEquivocation, hsing pp hpp] using hv₂)
    adversary

end SubvectorCommitment

/-! ### Merkle-tree vector commitment instantiation -/

section MerkleVC

/-- Merkle-tree vector commitment of length `q` over keyed hash `H` and key distribution `keyDist`
([BonehShoup2023], §8.9). -/
@[expose] def merkleVC (keyDist : PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (q : ℕ) :
    VectorCommitment (List Bool) q (List Bool) (List Bool) (List (List Bool))
      (Fin q → List Bool) where
  setup := keyDist
  commit k m := merkleRoot H k (List.ofFn m)
  openAt k m i := merklePath H k (List.ofFn m) i.val
  verify k C i msg path :=
    decide (path.length = Nat.clog 2 q ∧ merkleRootOfPath H k msg i.val path = C)
  updateCommit k _ m j _ newMsg := merkleRoot H k (List.ofFn (Function.update m j newMsg))
  updateOpen k _ m i j _ newMsg := merklePath H k (List.ofFn (Function.update m j newMsg)) i.val

/-- The setup distribution of `merkleVC keyDist H q` is `keyDist`. -/
@[simp, scoped grind =]
theorem merkleVC_setup (keyDist : PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (q : ℕ) : (merkleVC keyDist H q).setup = keyDist := rfl

/-- **Completeness of `merkleVC`**: honest authentication paths verify against the root. -/
theorem merkleVC_correct (keyDist : PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (q : ℕ) :
    (merkleVC keyDist H q).CorrectOn (fun _ => True) (fun _ _ _ => True) := by
  intro k _ m _ i
  have hpow : i.val < 2 ^ Nat.clog 2 (List.ofFn m).length := by
    rw [List.length_ofFn]
    exact lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by norm_num) q)
  have hget : (List.ofFn m).getD i.val [] = m i := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  simp only [merkleVC, decide_eq_true_eq]
  refine ⟨by rw [length_merklePath, List.length_ofFn], ?_⟩
  rw [← hget]
  exact merkleRootOfPath_merklePath (List.ofFn m) hpow

/-- Deterministic hash-collision extractor for `merkleVC` via `extractMerkleCollision`. -/
@[expose] def merkleVCExtractCollision (H : List Bool → List Bool → List Bool) {q : ℕ}
    (k : List Bool) (eqv : PositionEquivocation q (List Bool) (List Bool) (List (List Bool))) :
    List Bool × List Bool :=
  extractMerkleCollision H k eqv.msg₁ eqv.msg₂ eqv.index.val eqv.proof₁ eqv.proof₂

/-- Every valid position equivocation for `merkleVC` yields a genuine hash collision of `H k`. -/
theorem isCollision_merkleVCExtractCollision (keyDist : PMF (List Bool))
    (H : List Bool → List Bool → List Bool) (q n : ℕ) (k : List Bool)
    (eqv : PositionEquivocation q (List Bool) (List Bool) (List (List Bool)))
    (heqv : (merkleVC keyDist H q).IsPositionEquivocation k eqv) :
    isCollision H (fun _ _ => true) n k
      (merkleVCExtractCollision H k eqv).1 (merkleVCExtractCollision H k eqv).2 = true := by
  obtain ⟨hne, hv₁, hv₂⟩ := heqv
  simp only [merkleVC, decide_eq_true_eq] at hv₁ hv₂
  exact isCollision_extractMerkleCollision n (hv₁.1.trans hv₂.1.symm) hne (hv₁.2.trans hv₂.2.symm)

/-- **Concrete collision-extraction bound for `merkleVC`** in `positionBindingGame`. -/
theorem succProbability_merkleVC_positionBindingGame_le (keyDist : PMF (List Bool))
    (H : List Bool → List Bool → List Bool) (q n : ℕ)
    (adversary :
      List Bool → ProbComp (PositionEquivocation q (List Bool) (List Bool) (List (List Bool)))) :
    Game.succProbability ((merkleVC keyDist H q).positionBindingGame adversary) ≤
      Game.succProbability
        (Game.witnessSearch keyDist id
          (fun k pair => isCollision H (fun _ _ => true) n k pair.1 pair.2)
          (fun k => merkleVCExtractCollision H k <$> adversary k)) := by
  have h := VectorCommitment.succProbability_positionBindingGame_le (vc := merkleVC keyDist H q)
    (fun k pair => isCollision H (fun _ _ => true) n k pair.1 pair.2)
    (fun k eqv => merkleVCExtractCollision H k eqv)
    (fun k _ eqv heqv => isCollision_merkleVCExtractCollision keyDist H q n k eqv heqv)
    adversary
  rwa [merkleVC_setup] at h

end MerkleVC

/-! ### Catalano–Fiore algebraic vector commitment instantiation -/

section CatalanoFiore

/-- Public parameters `(base, exponents)` for Catalano–Fiore VC ([CatalanoFiore2013]). -/
@[ext] structure CFParams (G : Type) (q : ℕ) where
  /-- Base group element `a`. -/
  base : G
  /-- Position exponents `e : Fin q → ℕ` (pairwise coprime primes for root extraction). -/
  exponents : Fin q → ℕ

/-- Validity predicate for `CFParams`: pairwise coprime prime exponents. -/
@[expose] def CFParams.Valid {G : Type} {q : ℕ} (pp : CFParams G q) : Prop :=
  Pairwise (fun j k => (pp.exponents j).Coprime (pp.exponents k)) ∧
    ∀ i : Fin q, (pp.exponents i).Prime

/-- Root witness `(index, root)` extracted from a Catalano–Fiore position equivocation. -/
@[ext] structure CFRootWitness (G : Type) (q : ℕ) where
  /-- Position index whose exponent root was extracted. -/
  index : Fin q
  /-- Extracted `exponents index`-th root of `base`. -/
  root : G

/-- Catalano–Fiore VC over a commutative group `G` enforcing `0 ≤ mi < pp.exponents i`. -/
@[expose] def catalanoFioreVC {G : Type} [CommGroup G] [DecidableEq G] {q : ℕ}
    (setup : PMF (CFParams G q)) : VectorCommitment (CFParams G q) q ℤ G G Unit where
  setup := setup
  commit pp m := CatalanoFioreVC.commit pp.base pp.exponents m
  openAt pp m i := CatalanoFioreVC.openAt pp.base pp.exponents m i
  verify pp C i mi Λ :=
    decide (CatalanoFioreVC.Verify pp.base pp.exponents C Λ i mi)
  updateCommit pp C _ j oldMsg newMsg :=
    CatalanoFioreVC.updateCommit pp.base pp.exponents C j (newMsg - oldMsg)
  updateOpen pp Λ _ i j oldMsg newMsg :=
    CatalanoFioreVC.updateOpen pp.base pp.exponents Λ i j (newMsg - oldMsg)

/-- The setup distribution of `catalanoFioreVC setup` is `setup`. -/
@[simp, scoped grind =]
theorem catalanoFioreVC_setup {G : Type} [CommGroup G] [DecidableEq G] {q : ℕ}
    (setup : PMF (CFParams G q)) : (catalanoFioreVC setup).setup = setup := rfl

/-- **Completeness of `catalanoFioreVC`** for messages in `[0, e i)`. -/
theorem catalanoFioreVC_correct {G : Type} [CommGroup G] [DecidableEq G] {q : ℕ}
    (setup : PMF (CFParams G q)) :
    (catalanoFioreVC setup).CorrectOn (fun _ => True)
      (fun pp i mi => 0 ≤ mi ∧ mi < (pp.exponents i : ℤ)) := fun pp _ m hm i => by
  simp only [catalanoFioreVC, decide_eq_true_eq]
  exact CatalanoFioreVC.verify_openAt pp.base pp.exponents m i (hm i).1 (hm i).2

/-- Hint-free incremental update correctness of `catalanoFioreVC`. -/
theorem catalanoFioreVC_updateCorrect {G : Type} [CommGroup G] [DecidableEq G] {q : ℕ}
    (setup : PMF (CFParams G q)) :
    (catalanoFioreVC setup).UpdateCorrectOn (fun _ => True)
      (fun pp i mi => 0 ≤ mi ∧ mi < (pp.exponents i : ℤ)) (fun _ => ()) :=
  ⟨fun pp _ m _ j newMsg _ => CatalanoFioreVC.updateCommit_commit pp.base pp.exponents m j newMsg,
   fun pp _ m _ i j newMsg _ => CatalanoFioreVC.updateOpen_openAt pp.base pp.exponents m i j newMsg⟩

/-- **Stateless update preservation of `catalanoFioreVC`**: any accepting opening updates without
knowing the vector when `newMsg ∈ [0, e j)`. -/
theorem catalanoFioreVC_statelessUpdateCorrect {G : Type} [CommGroup G] [DecidableEq G] {q : ℕ}
    (setup : PMF (CFParams G q)) :
    (catalanoFioreVC setup).StatelessUpdateCorrectOn (fun _ => True)
      (fun pp i mi => 0 ≤ mi ∧ mi < (pp.exponents i : ℤ)) := by
  intro pp _ C i j mi oldMsg newMsg Λ hver hmatch hnew
  simp only [catalanoFioreVC, decide_eq_true_eq] at hver ⊢
  have hupd := hver.update pp.base pp.exponents j (newMsg - oldMsg)
    (fun hij => by
      subst hij
      rw [hmatch rfl, add_sub_cancel]
      exact hnew.1)
    (fun hij => by
      subst hij
      rw [hmatch rfl, add_sub_cancel]
      exact hnew.2)
  by_cases hij : i = j
  · subst hij
    have hm : mi = oldMsg := hmatch rfl
    simpa only [↓reduceIte, hm, add_sub_cancel] using hupd
  · simpa only [ite_eq_right hij] using hupd

/-- Deterministic root extractor wrapping `CatalanoFioreVC.extractRoot`. -/
@[expose] def catalanoFioreExtractRoot {G : Type} [CommGroup G] {q : ℕ}
    (pp : CFParams G q) (eqv : PositionEquivocation q ℤ G G) : CFRootWitness G q :=
  ⟨eqv.index, CatalanoFioreVC.extractRoot pp.base pp.exponents eqv.index
    eqv.msg₁ eqv.msg₂ eqv.proof₁ eqv.proof₂⟩

/-- Valid equivocations under coprime prime exponents extract an `e i`-th root of `base`. -/
theorem catalanoFioreExtractRoot_pow {G : Type} [CommGroup G] [DecidableEq G] {q : ℕ}
    (setup : PMF (CFParams G q)) {pp : CFParams G q} (hpp : pp.Valid)
    (eqv : PositionEquivocation q ℤ G G)
    (heqv : (catalanoFioreVC setup).IsPositionEquivocation pp eqv) :
    (catalanoFioreExtractRoot pp eqv).root ^ pp.exponents (catalanoFioreExtractRoot pp eqv).index =
      pp.base := by
  obtain ⟨hne, hv₁, hv₂⟩ := heqv
  simp only [catalanoFioreVC, decide_eq_true_eq] at hv₁ hv₂
  exact CatalanoFioreVC.extractRoot_pow_of_prime pp.base pp.exponents hpp.1 (hpp.2 eqv.index)
    hv₁ hv₂ hne

/-- **Concrete algebraic root-extraction bound for `catalanoFioreVC`**. -/
theorem succProbability_catalanoFioreVC_positionBindingGame_le {G : Type} [CommGroup G]
    [DecidableEq G] {q : ℕ} (setup : PMF (CFParams G q))
    (hvalid : ∀ pp ∈ setup.support, pp.Valid)
    (adversary : CFParams G q → ProbComp (PositionEquivocation q ℤ G G)) :
    Game.succProbability ((catalanoFioreVC setup).positionBindingGame adversary) ≤
      Game.succProbability
        (Game.witnessSearch setup id
          (fun pp w => decide (w.root ^ pp.exponents w.index = pp.base))
          (fun pp => catalanoFioreExtractRoot pp <$> adversary pp)) := by
  have h := (catalanoFioreVC setup).succProbability_positionBindingGame_le
    (fun pp w => decide (w.root ^ pp.exponents w.index = pp.base)) catalanoFioreExtractRoot
    (fun pp hpp eqv heqv =>
      decide_eq_true (catalanoFioreExtractRoot_pow setup (hvalid pp hpp) eqv heqv))
    adversary
  rwa [catalanoFioreVC_setup] at h

end CatalanoFiore

/-! ### KZG Lagrange-basis subvector commitment instantiation -/

section KZGVC

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {q d : ℕ}

private theorem natDegree_lagrangeInterpolate_le {F : Type*} [Field F]
    (ω : Fin q → F) (m : Fin q → F) (hqd : q ≤ d + 1) :
    (_root_.Lagrange.interpolate Finset.univ ω m).natDegree ≤ d := by
  by_cases h0 : _root_.Lagrange.interpolate Finset.univ ω m = 0
  · simp [h0]
  · have hlt : (_root_.Lagrange.interpolate Finset.univ ω m).degree <
        ((Finset.univ : Finset (Fin q)).card : WithBot ℕ) := by
      rw [← _root_.Lagrange.ringInterpolate_eq_interpolate]
      exact _root_.Lagrange.degree_ringInterpolate_lt m
    rw [Polynomial.degree_eq_natDegree h0, Finset.card_univ, Fintype.card_fin] at hlt
    have hnat : (_root_.Lagrange.interpolate Finset.univ ω m).natDegree < q :=
      WithBot.coe_lt_coe.mp hlt
    omega

private theorem lagrangeInterpolate_update {F : Type*} [Field F]
    (ω : Fin q → F) (m : Fin q → F) (j : Fin q) (newMsg : F) :
    _root_.Lagrange.interpolate Finset.univ ω (Function.update m j newMsg) =
      _root_.Lagrange.interpolate Finset.univ ω m +
        (newMsg - m j) • _root_.Lagrange.basis Finset.univ ω j := by
  have hupd : Function.update m j newMsg = m + (newMsg - m j) • Pi.single j 1 := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hupd, map_add, map_smul]
  congr 2
  rw [_root_.Lagrange.interpolate_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- KZG Lagrange-basis subvector commitment ([KateZaveruchaGoldberg2010], [BonehBunzFisch2019]). -/
@[expose] noncomputable def kzgSubvectorVC (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (τDist : PMF (ZMod (P.G₀.order desc))) (ω : Fin q → ZMod (P.G₀.order desc)) :
    SubvectorCommitment (KZGSRS P desc d) q (ZMod (P.G₀.order desc))
      (P.G₀.Carrier desc) (P.G₀.Carrier desc) Unit (P.G₀.Carrier desc) where
  setup := τDist.map (KZGSRS.setup P desc d)
  commit srs m := kzgCommit srs (_root_.Lagrange.interpolate Finset.univ ω m)
  openAt srs m i := (kzgOpenSingle srs (_root_.Lagrange.interpolate Finset.univ ω m) (ω i)).proof
  verify srs C i mi π := kzgVerifySingle srs C (ω i) mi π
  updateCommit srs C _ j oldMsg newMsg :=
    C + (newMsg - oldMsg) • kzgCommit srs (_root_.Lagrange.basis Finset.univ ω j)
  updateOpen srs π _ i j oldMsg newMsg :=
    π + (newMsg - oldMsg) • (kzgOpenSingle srs (_root_.Lagrange.basis Finset.univ ω j) (ω i)).proof
  openSubvector srs m I :=
    kzgOpenMulti srs (_root_.Lagrange.interpolate Finset.univ ω m) (I.image ω)
  verifySubvector srs C I vals π :=
    kzgVerifyMulti srs C (I.image ω) (Function.extend ω vals (fun _ => 0)) π

/-- The setup distribution of `kzgSubvectorVC` is `τDist.map (KZGSRS.setup P desc d)`. -/
@[simp, scoped grind =]
theorem kzgSubvectorVC_setup (τDist : PMF (ZMod (P.G₀.order desc)))
    (ω : Fin q → ZMod (P.G₀.order desc)) :
    (kzgSubvectorVC P desc d τDist ω).toVectorCommitment.setup =
      τDist.map (KZGSRS.setup P desc d) := rfl

/-- **Single-point completeness of `kzgSubvectorVC`** under `KZGSRS.setup` (`q ≤ d + 1`). -/
theorem kzgSubvectorVC_correct (τDist : PMF (ZMod (P.G₀.order desc)))
    {ω : Fin q → ZMod (P.G₀.order desc)} (hω : Function.Injective ω) (hqd : q ≤ d + 1) :
    (kzgSubvectorVC P desc d τDist ω).toVectorCommitment.CorrectOn
      (fun srs => ∃ τ, srs = KZGSRS.setup P desc d τ) (fun _ _ _ => True) := by
  rintro _ ⟨τ, rfl⟩ m _ i
  have hv := kzgVerifySingle_openSingle (P := P) (desc := desc) (d := d) τ
    (natDegree_lagrangeInterpolate_le ω m hqd) (ω i)
  simpa only [kzgSubvectorVC,
    _root_.Lagrange.eval_interpolate_at_node m hω.injOn (Finset.mem_univ i)] using hv

/-- **Subvector completeness of `kzgSubvectorVC`** under `KZGSRS.setup` (`q ≤ d`). -/
theorem kzgSubvectorVC_subvectorCorrect (τDist : PMF (ZMod (P.G₀.order desc)))
    {ω : Fin q → ZMod (P.G₀.order desc)} (hω : Function.Injective ω) (hqd : q ≤ d) :
    (kzgSubvectorVC P desc d τDist ω).SubvectorCorrectOn
      (fun srs => ∃ τ, srs = KZGSRS.setup P desc d τ) (fun _ _ _ => True) := by
  rintro _ ⟨τ, rfl⟩ m _ I
  have hcard : (I.image ω).card ≤ d :=
    Finset.card_image_le.trans ((I.card_le_univ.trans (by simp)).trans hqd)
  have hv := kzgVerifyMulti_openMulti (P := P) (desc := desc) (d := d) τ (S := I.image ω)
    (natDegree_lagrangeInterpolate_le ω m (Nat.le_succ_of_le hqd)) hcard
  have hinterp :
      _root_.Lagrange.interpolate (I.image ω) id (Function.extend ω m (fun _ => 0)) =
        _root_.Lagrange.interpolate (I.image ω) id
          (fun z => (_root_.Lagrange.interpolate Finset.univ ω m).eval z) := by
    refine _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun z hz => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [hω.extend_apply, _root_.Lagrange.eval_interpolate_at_node m hω.injOn (Finset.mem_univ i)]
  dsimp only [kzgSubvectorVC]
  rw [kzgVerifyMulti_eq_true_iff] at hv ⊢
  rwa [hinterp]

/-- Singleton `kzgSubvectorVC.verifySubvector` equals `verify` for `1 ≤ d` and injective `ω`. -/
theorem kzgSubvectorVC_verifySubvector_singleton (τDist : PMF (ZMod (P.G₀.order desc)))
    {ω : Fin q → ZMod (P.G₀.order desc)} (hω : Function.Injective ω) (hd : 1 ≤ d)
    (τ : ZMod (P.G₀.order desc)) (C : P.G₀.Carrier desc) (i : Fin q)
    (vals : Fin q → ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) :
    (kzgSubvectorVC P desc d τDist ω).verifySubvector (KZGSRS.setup P desc d τ) C {i} vals π =
      (kzgSubvectorVC P desc d τDist ω).verify (KZGSRS.setup P desc d τ) C i (vals i) π := by
  dsimp only [kzgSubvectorVC]
  rw [Finset.image_singleton, kzgVerifyMulti_singleton τ hd, hω.extend_apply]

/-- **Lagrange-basis incremental update correctness of `kzgSubvectorVC`** (hint-free). -/
theorem kzgSubvectorVC_updateCorrect (τDist : PMF (ZMod (P.G₀.order desc)))
    (ω : Fin q → ZMod (P.G₀.order desc)) :
    (kzgSubvectorVC P desc d τDist ω).toVectorCommitment.UpdateCorrectOn
      (fun _ => True) (fun _ _ _ => True) (fun _ => ()) :=
  ⟨fun _ _ _ _ _ _ _ => by simp only [kzgSubvectorVC, lagrangeInterpolate_update, kzgCommit_add,
      kzgCommit_smul],
   fun _ _ _ _ _ _ _ _ => by simp only [kzgSubvectorVC, lagrangeInterpolate_update,
      kzgOpenSingle_add_proof, kzgOpenSingle_smul_proof]⟩

/-- **Stateless update preservation of `kzgSubvectorVC`**: any accepting opening `(C, π)` at `i`
updates without knowing `m` and continues to verify under `KZGSRS.setup P desc d τ`
(`q ≤ d + 1`). -/
theorem kzgSubvectorVC_statelessUpdateCorrect (τDist : PMF (ZMod (P.G₀.order desc)))
    {ω : Fin q → ZMod (P.G₀.order desc)} (hω : Function.Injective ω) (hqd : q ≤ d + 1) :
    (kzgSubvectorVC P desc d τDist ω).toVectorCommitment.StatelessUpdateCorrectOn
      (fun srs => ∃ τ, srs = KZGSRS.setup P desc d τ) (fun _ _ _ => True) := by
  rintro _ ⟨τ, rfl⟩ C i j mi oldMsg newMsg π hver hmatch _
  set srs := KZGSRS.setup P desc d τ
  set L := _root_.Lagrange.basis Finset.univ ω j
  set δ := newMsg - oldMsg
  have hLdeg : L.natDegree ≤ d := by
    rw [_root_.Lagrange.natDegree_basis hω.injOn (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hLver := kzgVerifySingle_openSingle (P := P) (desc := desc) (d := d) τ hLdeg (ω i)
  dsimp only [kzgSubvectorVC] at hver ⊢
  rw [kzgVerifySingle_eq_true_iff] at hver hLver ⊢
  have hLval : L.eval (ω i) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simpa using _root_.Lagrange.eval_basis_self hω.injOn (Finset.mem_univ i)
    · simpa [hij] using
        _root_.Lagrange.eval_basis_of_ne (v := ω) (Ne.symm hij) (Finset.mem_univ i)
  have hval : (if i = j then newMsg else mi) = mi + δ * L.eval (ω i) := by
    by_cases hij : i = j
    · subst hij
      simp [hLval, δ, hmatch rfl]
    · simp [hij, hLval]
  have hleft :
      C + δ • kzgCommit srs L - (if i = j then newMsg else mi) • P.G₀.generator desc =
        (C - mi • P.G₀.generator desc) +
          δ • (kzgCommit srs L - L.eval (ω i) • P.G₀.generator desc) := by
    rw [hval, add_smul, smul_sub, smul_smul]
    abel
  rw [hleft, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hver, hLver,
    ← LinearMap.smul_apply, ← map_smul, ← LinearMap.add_apply, ← map_add]

/-- Shifted `1`-SDH trapdoor witness `(point, witness)` from a KZG position equivocation. -/
@[ext] structure KZGTrapdoorWitness (P : PairingGroupFamily) (desc : P.G₀.Desc) where
  /-- Evaluation point `z = ω i`. -/
  point : ZMod (P.G₀.order desc)
  /-- Extracted group element `(τ - z)⁻¹ • g₀`. -/
  witness : P.G₀.Carrier desc

/-- Deterministic trapdoor extractor for `kzgSubvectorVC`, wrapping `KZG.kzgExtractTrapdoor`. -/
@[expose] def kzgVCExtractTrapdoor (ω : Fin q → ZMod (P.G₀.order desc))
    (eqv : PositionEquivocation q (ZMod (P.G₀.order desc))
      (P.G₀.Carrier desc) (P.G₀.Carrier desc)) :
    KZGTrapdoorWitness P desc where
  point := ω eqv.index
  witness := kzgExtractTrapdoor eqv.msg₁ eqv.proof₁ eqv.msg₂ eqv.proof₂

/-- **Algebraic `1`-SDH trapdoor extraction bound for `kzgSubvectorVC`** under `KZGSRS.setup`. -/
theorem succProbability_kzgSubvectorVC_positionBindingGame_le
    (τDist : PMF (ZMod (P.G₀.order desc))) (ω : Fin q → ZMod (P.G₀.order desc))
    (adversary : KZGSRS P desc d →
      ProbComp (PositionEquivocation q (ZMod (P.G₀.order desc))
        (P.G₀.Carrier desc) (P.G₀.Carrier desc))) :
    Game.succProbability
        ((kzgSubvectorVC P desc d τDist ω).toVectorCommitment.positionBindingGame adversary) ≤
      Game.succProbability
        (Game.witnessSearch τDist (KZGSRS.setup P desc d)
          (fun τ (w : KZGTrapdoorWitness P desc) =>
            decide (τ ≠ w.point ∧ w.witness = (τ - w.point)⁻¹ • P.G₀.generator desc))
          (fun srs => kzgVCExtractTrapdoor ω <$> adversary srs)) := by
  have heq :
      (kzgSubvectorVC P desc d τDist ω).toVectorCommitment.positionBindingGame adversary =
        Game.witnessSearch τDist (KZGSRS.setup P desc d)
          (fun τ eqv =>
            (kzgSubvectorVC P desc d τDist ω).toVectorCommitment.isPositionEquivocation
              (KZGSRS.setup P desc d τ) eqv)
          adversary := by
    simp only [VectorCommitment.positionBindingGame, Game.witnessSearch, kzgSubvectorVC_setup,
      Game.withSetup, PMF.bind_map, Function.comp_def, id_eq]
  rw [heq]
  refine Game.succProbability_witnessSearch_le (fun _ eqv => kzgVCExtractTrapdoor ω eqv)
    (fun τ _ eqv h => ?_) adversary
  have ⟨hne, hv₁, hv₂⟩ :=
    ((kzgSubvectorVC P desc d τDist ω).toVectorCommitment.isPositionEquivocation_eq_true_iff
      (KZGSRS.setup P desc d τ) eqv).mp h
  obtain ⟨hτ, hw, _⟩ := extractTrapdoor_of_equivocation (P := P) (desc := desc) (d := d) τ
    eqv.commitment (ω eqv.index) eqv.msg₁ eqv.proof₁ eqv.msg₂ eqv.proof₂ hne hv₁ hv₂
  exact decide_eq_true ⟨hτ, hw⟩

/-- **Algebraic multi-point subvector equivocation relation for `kzgSubvectorVC`**: any accepting
subvector equivocation under `KZGSRS.setup` satisfies the batch KZG exponent identity. -/
theorem kzgSubvectorVC_subvectorEquivocation_relation
    (τDist : PMF (ZMod (P.G₀.order desc))) (ω : Fin q → ZMod (P.G₀.order desc))
    (τ : ZMod (P.G₀.order desc))
    (eqv : SubvectorEquivocation q (ZMod (P.G₀.order desc))
      (P.G₀.Carrier desc) (P.G₀.Carrier desc))
    (heqv : (kzgSubvectorVC P desc d τDist ω).IsSubvectorEquivocation
      (KZGSRS.setup P desc d τ) eqv) :
    (_root_.Lagrange.nodal (eqv.indices.image ω) id).eval τ • (eqv.proof₁ - eqv.proof₂) =
      ((_root_.Lagrange.interpolate (eqv.indices.image ω) id
            (Function.extend ω eqv.values₂ (fun _ => 0)) -
        _root_.Lagrange.interpolate (eqv.indices.image ω) id
            (Function.extend ω eqv.values₁ (fun _ => 0))).eval
          τ) • P.G₀.generator desc :=
  kzgVerifyMulti_equivocation_relation τ eqv.commitment (eqv.indices.image ω)
    (Function.extend ω eqv.values₁ (fun _ => 0)) (Function.extend ω eqv.values₂ (fun _ => 0))
    eqv.proof₁ eqv.proof₂ heqv.2.1 heqv.2.2

end KZGVC

/-! ### Two-level Verkle trees over vector commitments -/

section Verkle

/-- Leaf index `(outer, inner)` in a 2-level Verkle tree ([Kuszmaul2019]). -/
@[ext] structure VerkleIndex (B₁ B₂ : ℕ) where
  /-- Index of the child subtree under the root. -/
  outer : Fin B₁
  /-- Index of the leaf within the selected child subtree. -/
  inner : Fin B₂

/-- Root-to-leaf opening proof in a 2-level Verkle tree ([Kuszmaul2019]). -/
@[ext] structure VerkleProof (CommitBot ProofTop ProofBot : Type) where
  /-- Commitment to the intermediate child node. -/
  childCommit : CommitBot
  /-- Top-level VC opening proof binding `childCommit` to the Verkle root at `outer`. -/
  topProof : ProofTop
  /-- Leaf-level VC opening proof binding the leaf message to `childCommit` at `inner`. -/
  botProof : ProofBot

/-- Candidate position equivocation for a 2-level Verkle tree at leaf position `index`. -/
@[ext] structure VerkleEquivocation (B₁ B₂ : ℕ)
    (Msg CommitTop CommitBot ProofTop ProofBot : Type) where
  /-- Verkle root commitment. -/
  root : CommitTop
  /-- Target 2-level leaf index `(outer, inner)`. -/
  index : VerkleIndex B₁ B₂
  /-- First claimed leaf message. -/
  msg₁ : Msg
  /-- Second claimed leaf message. -/
  msg₂ : Msg
  /-- Root-to-leaf Verkle proof for `msg₁`. -/
  proof₁ : VerkleProof CommitBot ProofTop ProofBot
  /-- Root-to-leaf Verkle proof for `msg₂`. -/
  proof₂ : VerkleProof CommitBot ProofTop ProofBot

/-- A 2-level **Verkle tree** ([Kuszmaul2019]) over shared-parameter top and leaf VCs. -/
structure VerkleTree (Params : Type) (B₁ B₂ : ℕ)
    (Msg CommitTop CommitBot ProofTop ProofBot HintTop HintBot : Type) where
  /-- Top-level VC committing to the vector of `B₁` child commitments. -/
  top : VectorCommitment Params B₁ CommitBot CommitTop ProofTop HintTop
  /-- Leaf-level VC committing to each chunk of `B₂` leaf messages. -/
  bot : VectorCommitment Params B₂ Msg CommitBot ProofBot HintBot
  /-- Both levels share the same public-parameter setup distribution. -/
  setup_eq : top.setup = bot.setup

namespace VerkleTree

variable {Params : Type} {B₁ B₂ : ℕ}
  {Msg CommitTop CommitBot ProofTop ProofBot HintTop HintBot : Type}
  (vt : VerkleTree Params B₁ B₂ Msg CommitTop CommitBot ProofTop ProofBot HintTop HintBot)

/-- Homogeneous 2-level Verkle tree built from a single `VectorCommitment` with `Msg = Commit`. -/
@[expose] def homogeneous {B : ℕ} {Commit Proof Hint : Type}
    (vc : VectorCommitment Params B Commit Commit Proof Hint) :
    VerkleTree Params B B Commit Commit Commit Proof Proof Hint Hint :=
  ⟨vc, vc, rfl⟩

/-- The top VC of `VerkleTree.homogeneous vc` is `vc`. -/
@[simp, scoped grind =]
theorem homogeneous_top {B : ℕ} {Commit Proof Hint : Type}
    (vc : VectorCommitment Params B Commit Commit Proof Hint) :
    (VerkleTree.homogeneous vc).top = vc := rfl

/-- Child-node commitment for subtree `i : Fin B₁`. -/
@[expose] def childCommit (pp : Params) (leaves : Fin B₁ → Fin B₂ → Msg) (i : Fin B₁) :
    CommitBot :=
  vt.bot.commit pp (leaves i)

/-- Verkle tree root commitment over the `B₁ × B₂` table of leaves. -/
@[expose] def commit (pp : Params) (leaves : Fin B₁ → Fin B₂ → Msg) : CommitTop :=
  vt.top.commit pp (vt.childCommit pp leaves)

/-- Root-to-leaf Verkle opening proof at `idx = (outer, inner)`. -/
@[expose] def openAt (pp : Params) (leaves : Fin B₁ → Fin B₂ → Msg) (idx : VerkleIndex B₁ B₂) :
    VerkleProof CommitBot ProofTop ProofBot :=
  ⟨vt.childCommit pp leaves idx.outer,
   vt.top.openAt pp (vt.childCommit pp leaves) idx.outer,
   vt.bot.openAt pp (leaves idx.outer) idx.inner⟩

/-- Root-to-leaf Verkle verification checking both top-level and leaf-level VC openings. -/
@[expose] def verify (pp : Params) (root : CommitTop) (idx : VerkleIndex B₁ B₂) (msg : Msg)
    (proof : VerkleProof CommitBot ProofTop ProofBot) : Bool :=
  vt.top.verify pp root idx.outer proof.childCommit proof.topProof &&
    vt.bot.verify pp proof.childCommit idx.inner msg proof.botProof

/-- **Verkle root-to-leaf opening correctness**: honest Verkle openings verify against the root. -/
theorem verify_openAt {ValidP : Params → Prop}
    {ValidTop : Params → Fin B₁ → CommitBot → Prop} {ValidBot : Params → Fin B₂ → Msg → Prop}
    (htop : vt.top.CorrectOn ValidP ValidTop) (hbot : vt.bot.CorrectOn ValidP ValidBot)
    {pp : Params} (hpp : ValidP pp) {leaves : Fin B₁ → Fin B₂ → Msg}
    (idx : VerkleIndex B₁ B₂) (hleaves : ∀ j, ValidBot pp j (leaves idx.outer j))
    (hchild : ∀ i, ValidTop pp i (vt.bot.commit pp (leaves i))) :
    vt.verify pp (vt.commit pp leaves) idx (leaves idx.outer idx.inner)
      (vt.openAt pp leaves idx) = true := by
  simp only [verify, openAt, commit, Bool.and_eq_true]
  exact ⟨htop pp hpp (vt.childCommit pp leaves) hchild idx.outer,
    hbot pp hpp (leaves idx.outer) hleaves idx.inner⟩

/-- Proposition that `eqv` breaks Verkle position binding under `pp`. -/
@[expose] def IsEquivocation (pp : Params)
    (eqv : VerkleEquivocation B₁ B₂ Msg CommitTop CommitBot ProofTop ProofBot) : Prop :=
  eqv.msg₁ ≠ eqv.msg₂ ∧
    vt.verify pp eqv.root eqv.index eqv.msg₁ eqv.proof₁ = true ∧
    vt.verify pp eqv.root eqv.index eqv.msg₂ eqv.proof₂ = true

instance [DecidableEq Msg] (pp : Params)
    (eqv : VerkleEquivocation B₁ B₂ Msg CommitTop CommitBot ProofTop ProofBot) :
    Decidable (vt.IsEquivocation pp eqv) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Computable Boolean check for `VerkleTree.IsEquivocation`. -/
@[expose] def isEquivocation [DecidableEq Msg] (pp : Params)
    (eqv : VerkleEquivocation B₁ B₂ Msg CommitTop CommitBot ProofTop ProofBot) : Bool :=
  decide (vt.IsEquivocation pp eqv)

/-- `VerkleTree.isEquivocation` accepts iff `VerkleTree.IsEquivocation` holds. -/
@[simp, scoped grind =]
theorem isEquivocation_eq_true_iff [DecidableEq Msg] (pp : Params)
    (eqv : VerkleEquivocation B₁ B₂ Msg CommitTop CommitBot ProofTop ProofBot) :
    vt.isEquivocation pp eqv = true ↔ vt.IsEquivocation pp eqv :=
  decide_eq_true_iff

/-- **2-level Verkle position-binding game** under shared setup `vt.top.setup`. -/
@[expose] noncomputable def positionBindingGame [DecidableEq Msg]
    (adversary : Params →
      ProbComp (VerkleEquivocation B₁ B₂ Msg CommitTop CommitBot ProofTop ProofBot)) : Game :=
  Game.witnessSearch vt.top.setup id vt.isEquivocation adversary

/-- Project a Verkle equivocation onto a top-level VC `PositionEquivocation`. -/
@[expose] def verkleExtractTop
    (eqv : VerkleEquivocation B₁ B₂ Msg CommitTop CommitBot ProofTop ProofBot) :
    PositionEquivocation B₁ CommitBot CommitTop ProofTop :=
  ⟨eqv.root, eqv.index.outer, eqv.proof₁.childCommit, eqv.proof₂.childCommit,
   eqv.proof₁.topProof, eqv.proof₂.topProof⟩

/-- Project a Verkle equivocation onto a leaf-level VC `PositionEquivocation`. -/
@[expose] def verkleExtractBot
    (eqv : VerkleEquivocation B₁ B₂ Msg CommitTop CommitBot ProofTop ProofBot) :
    PositionEquivocation B₂ Msg CommitBot ProofBot :=
  ⟨eqv.proof₁.childCommit, eqv.index.inner, eqv.msg₁, eqv.msg₂,
   eqv.proof₁.botProof, eqv.proof₂.botProof⟩

/-- Deterministic extractor for a homogeneous Verkle tree (`Msg = Commit`, `B₁ = B₂`). -/
@[expose] def verkleExtractHomogeneous {B : ℕ} {Commit Proof : Type} [DecidableEq Commit]
    (eqv : VerkleEquivocation B B Commit Commit Commit Proof Proof) :
    PositionEquivocation B Commit Commit Proof :=
  if eqv.proof₁.childCommit = eqv.proof₂.childCommit then verkleExtractBot eqv
  else verkleExtractTop eqv

/-- **2-level Verkle position-binding reduction to node VCs** ([Kuszmaul2019]): every equivocation
either breaks `vt.top` (distinct child commitments) or `vt.bot` (same child commitment). -/
theorem succProbability_positionBindingGame_le [DecidableEq Msg] [DecidableEq CommitBot]
    (adversary : Params →
      ProbComp (VerkleEquivocation B₁ B₂ Msg CommitTop CommitBot ProofTop ProofBot)) :
    Game.succProbability (vt.positionBindingGame adversary) ≤
      Game.succProbability
        (vt.top.positionBindingGame (fun pp => verkleExtractTop <$> adversary pp)) +
      Game.succProbability
        (vt.bot.positionBindingGame (fun pp => verkleExtractBot <$> adversary pp)) := by
  simp only [positionBindingGame, VectorCommitment.positionBindingGame, Game.witnessSearch,
    ← vt.setup_eq, Game.withSetup, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def]
  refine Game.succProbability_bind_le_add_on_support vt.top.setup fun pp _ => ?_
  refine Game.succProbability_bind_pure_le_add (ProbComp.eval (adversary pp)) fun eqv _ hwin => ?_
  have ⟨hne, hv₁, hv₂⟩ := (vt.isEquivocation_eq_true_iff pp eqv).mp hwin
  simp only [verify, Bool.and_eq_true] at hv₁ hv₂
  by_cases hc : eqv.proof₁.childCommit = eqv.proof₂.childCommit
  · right
    rw [vt.bot.isPositionEquivocation_eq_true_iff]
    exact ⟨hne, hv₁.2, by simpa only [verkleExtractBot, hc] using hv₂.2⟩
  · left
    rw [vt.top.isPositionEquivocation_eq_true_iff]
    exact ⟨hc, hv₁.1, hv₂.1⟩

/-- **Tight loss-1 binding reduction for a homogeneous 2-level Verkle tree** over `vc`. -/
theorem succProbability_positionBindingGame_le_homogeneous {B : ℕ} {Commit Proof Hint : Type}
    [DecidableEq Commit] (vc : VectorCommitment Params B Commit Commit Proof Hint)
    (adversary : Params →
      ProbComp (VerkleEquivocation B B Commit Commit Commit Proof Proof)) :
    Game.succProbability ((VerkleTree.homogeneous vc).positionBindingGame adversary) ≤
      Game.succProbability
        (vc.positionBindingGame (fun pp => verkleExtractHomogeneous <$> adversary pp)) := by
  rw [positionBindingGame, VectorCommitment.positionBindingGame, homogeneous_top]
  refine Game.succProbability_witnessSearch_le (fun _ eqv => verkleExtractHomogeneous eqv)
    (fun pp _ eqv h => ?_) adversary
  have ⟨hne, hv₁, hv₂⟩ := ((VerkleTree.homogeneous vc).isEquivocation_eq_true_iff pp eqv).mp h
  simp only [verify, homogeneous, Bool.and_eq_true] at hv₁ hv₂
  rw [vc.isPositionEquivocation_eq_true_iff, verkleExtractHomogeneous]
  split_ifs with hc
  · exact ⟨hne, hv₁.2, by simpa only [verkleExtractBot, hc] using hv₂.2⟩
  · exact ⟨hc, hv₁.1, hv₂.1⟩

end VerkleTree

end Verkle

/-! ### Checked negative-attack and non-vacuity witnesses -/

section Witnesses

private noncomputable def constSubvectorVC (q : ℕ) (Msg : Type) :
    SubvectorCommitment Unit q Msg Unit Unit Unit Unit where
  setup := PMF.pure ()
  commit _ _ := ()
  openAt _ _ _ := ()
  verify _ _ _ _ _ := true
  updateCommit _ _ _ _ _ _ := ()
  updateOpen _ _ _ _ _ _ _ := ()
  openSubvector _ _ _ := ()
  verifySubvector _ _ _ _ _ := true

private example (q : ℕ) (Msg : Type) :
    (constSubvectorVC q Msg).toVectorCommitment.CorrectOn (fun _ => True) (fun _ _ _ => True) ∧
      (constSubvectorVC q Msg).SubvectorCorrectOn (fun _ => True) (fun _ _ _ => True) ∧
      (constSubvectorVC q Msg).toVectorCommitment.StatelessUpdateCorrectOn
        (fun _ => True) (fun _ _ _ => True) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

private def constPositionEquivocator {q : ℕ} (hq : 0 < q) :
    Unit → ProbComp (PositionEquivocation q Bool Unit Unit) :=
  fun _ => pure ⟨(), ⟨0, hq⟩, false, true, (), ()⟩

private def constSubvectorEquivocator {q : ℕ} (hq : 0 < q) :
    Unit → ProbComp (SubvectorEquivocation q Bool Unit Unit) :=
  fun _ => pure ⟨(), {⟨0, hq⟩}, fun _ => false, fun _ => true, (), ()⟩

private def constVerkleEquivocator {B₁ B₂ : ℕ} (h₁ : 0 < B₁) (h₂ : 0 < B₂) :
    Unit → ProbComp (VerkleEquivocation B₁ B₂ Bool Unit Unit Unit Unit) :=
  fun _ => pure ⟨(), ⟨⟨0, h₁⟩, ⟨0, h₂⟩⟩, false, true, ⟨(), (), ()⟩, ⟨(), (), ()⟩⟩

private example {q : ℕ} (hq : 0 < q) :
    let g := (constSubvectorVC q Bool).toVectorCommitment.positionBindingGame
      (constPositionEquivocator hq)
    Game.succProbability g = 1 ∧ Game.advantage g (PMF.pure false) = 1 ∧ Pr[g] = 1 := by
  intro g
  have hg : g = PMF.pure true := by
    simp [g, VectorCommitment.positionBindingGame, Game.witnessSearch, constSubvectorVC,
      constPositionEquivocator, VectorCommitment.isPositionEquivocation,
      VectorCommitment.IsPositionEquivocation]
  simp [hg, Game.advantage_pure_false, Game.succProbability]

private example {q : ℕ} (hq : 0 < q) :
    let g := (constSubvectorVC q Bool).subvectorBindingGame (constSubvectorEquivocator hq)
    Game.succProbability g = 1 ∧ Game.advantage g (PMF.pure false) = 1 ∧ Pr[g] = 1 := by
  intro g
  have hg : g = PMF.pure true := by
    simp [g, SubvectorCommitment.subvectorBindingGame, Game.witnessSearch, constSubvectorVC,
      constSubvectorEquivocator, SubvectorCommitment.isSubvectorEquivocation,
      SubvectorCommitment.IsSubvectorEquivocation]
  simp [hg, Game.advantage_pure_false, Game.succProbability]

private example {B₁ B₂ : ℕ} (h₁ : 0 < B₁) (h₂ : 0 < B₂) :
    let vt : VerkleTree Unit B₁ B₂ Bool Unit Unit Unit Unit Unit Unit :=
      ⟨(constSubvectorVC B₁ Unit).toVectorCommitment,
       (constSubvectorVC B₂ Bool).toVectorCommitment, rfl⟩
    let g := vt.positionBindingGame (constVerkleEquivocator h₁ h₂)
    Game.succProbability g = 1 ∧ Game.advantage g (PMF.pure false) = 1 ∧ Pr[g] = 1 := by
  intro vt g
  have hg : g = PMF.pure true := by
    simp [g, vt, VerkleTree.positionBindingGame, Game.witnessSearch, constSubvectorVC,
      constVerkleEquivocator, VerkleTree.isEquivocation, VerkleTree.IsEquivocation,
      VerkleTree.verify]
  simp [hg, Game.advantage_pure_false, Game.succProbability]

private noncomputable def exactSubvectorVC (q : ℕ) (Msg : Type) [DecidableEq Msg] :
    SubvectorCommitment Unit q Msg (Fin q → Msg) Unit Unit Unit where
  setup := PMF.pure ()
  commit _ m := m
  openAt _ _ _ := ()
  verify _ C i mi _ := decide (C i = mi)
  updateCommit _ C _ j _ newMsg := Function.update C j newMsg
  updateOpen _ _ _ _ _ _ _ := ()
  openSubvector _ _ _ := ()
  verifySubvector _ C I vals _ := decide (∀ i ∈ I, C i = vals i)

private example (q : ℕ) (Msg : Type) [DecidableEq Msg] :
    (exactSubvectorVC q Msg).toVectorCommitment.CorrectOn (fun _ => True) (fun _ _ _ => True) ∧
      (exactSubvectorVC q Msg).SubvectorCorrectOn (fun _ => True) (fun _ _ _ => True) ∧
      (exactSubvectorVC q Msg).toVectorCommitment.StatelessUpdateCorrectOn
        (fun _ => True) (fun _ _ _ => True) := by
  refine ⟨fun _ _ _ _ _ => by simp [exactSubvectorVC],
    fun _ _ _ _ _ => by simp [exactSubvectorVC], ?_⟩
  intro _ _ C i j mi _ newMsg _ hver _ _
  simp only [exactSubvectorVC, decide_eq_true_eq] at hver ⊢
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne hij, ite_eq_right hij]
    exact hver

private theorem exactSubvectorVC_perfectPositionBinding (q : ℕ) (Msg : Type) [DecidableEq Msg] :
    (exactSubvectorVC q Msg).toVectorCommitment.PerfectPositionBinding :=
  fun _ _ eqv ⟨hne, hv₁, hv₂⟩ => by
    simp only [exactSubvectorVC, decide_eq_true_eq] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

private example (q : ℕ) (Msg : Type) [DecidableEq Msg]
    (adversary : Unit → ProbComp (PositionEquivocation q Msg (Fin q → Msg) Unit)) :
    let g := (exactSubvectorVC q Msg).toVectorCommitment.positionBindingGame adversary
    Game.succProbability g = 0 ∧ Game.succProbability g < 1 := by
  have h0 := VectorCommitment.succProbability_positionBindingGame_eq_zero
    (exactSubvectorVC_perfectPositionBinding q Msg) adversary
  exact ⟨h0, h0.symm ▸ zero_lt_one⟩

private example (q : ℕ) (Msg : Type) [DecidableEq Msg]
    (adversary : Unit → ProbComp (SubvectorEquivocation q Msg (Fin q → Msg) Unit)) :
    let g := (exactSubvectorVC q Msg).subvectorBindingGame adversary
    Game.succProbability g = 0 ∧ Game.succProbability g < 1 := by
  have hbind : (exactSubvectorVC q Msg).PerfectSubvectorBinding :=
    fun _ _ eqv ⟨⟨i, hi, hne⟩, hv₁, hv₂⟩ => by
      simp only [exactSubvectorVC, decide_eq_true_eq] at hv₁ hv₂
      exact hne ((hv₁ i hi).symm.trans (hv₂ i hi))
  have h0 := SubvectorCommitment.succProbability_subvectorBindingGame_eq_zero hbind adversary
  exact ⟨h0, h0.symm ▸ zero_lt_one⟩

private example (B₁ B₂ : ℕ) (Msg : Type) [DecidableEq Msg]
    (adversary : Unit →
      ProbComp (VerkleEquivocation B₁ B₂ Msg
        (Fin B₁ → Fin B₂ → Msg) (Fin B₂ → Msg) Unit Unit)) :
    let vt : VerkleTree Unit B₁ B₂ Msg (Fin B₁ → Fin B₂ → Msg) (Fin B₂ → Msg) Unit Unit Unit Unit :=
      ⟨(exactSubvectorVC B₁ (Fin B₂ → Msg)).toVectorCommitment,
       (exactSubvectorVC B₂ Msg).toVectorCommitment, rfl⟩
    Game.succProbability (vt.positionBindingGame adversary) = 0 ∧
      Game.succProbability (vt.positionBindingGame adversary) < 1 := by
  intro vt
  have hle := vt.succProbability_positionBindingGame_le adversary
  have htop := VectorCommitment.succProbability_positionBindingGame_eq_zero
    (exactSubvectorVC_perfectPositionBinding B₁ (Fin B₂ → Msg))
    (fun pp => VerkleTree.verkleExtractTop <$> adversary pp)
  have hbot := VectorCommitment.succProbability_positionBindingGame_eq_zero
    (exactSubvectorVC_perfectPositionBinding B₂ Msg)
    (fun pp => VerkleTree.verkleExtractBot <$> adversary pp)
  have h0 : Game.succProbability (vt.positionBindingGame adversary) = 0 :=
    le_antisymm (by simpa [vt, htop, hbot] using hle) zero_le
  exact ⟨h0, h0.symm ▸ zero_lt_one⟩

end Witnesses

end Cslib.Crypto.Primitives.Accumulator
