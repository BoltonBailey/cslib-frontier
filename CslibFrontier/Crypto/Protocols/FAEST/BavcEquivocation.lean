/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.BavcVole

/-!
# Deterministic Sequential-Fold Collision Extraction and OneTree Opening Consistency

Complements `CslibFrontier.Crypto.Protocols.FAEST.BavcVole` with universe-polymorphic
deterministic collision-extraction and OneTree opening-consistency lemmas toward #4987:

1. **Sequential-fold collision extraction** (`bavcFoldComPoly`, `IsFoldTraceCollision`,
   `findFoldHashCollision`): for an abstract sequential left-fold combiner `combine : D → C → D`,
   a computable single-pass linear scan over `Fin n` extracts an explicit trace-restricted colliding
   input pair whenever two distinct commitment tables yield the same digest
   (`findFoldHashCollision_sound`, `findFoldHashCollision_some_of_ne_eq`,
   `findFoldHashCollision_self`, `bavcFoldComPoly_collision_of_ne_eq`).
2. **Two-level OneTree opening consistency** (`multiTreeBavcFoldRoot`, `OneTreeOpening`,
   `oneTreeOpeningComs`, `oneTreeBavc_opening_collision_or_agree`): two syntactic OneTree openings
   over abstract `(Digest, Com, Seed, Salt)` types sharing the same sequential-fold root digest
   either agree on every shared non-challenged reconstructed leaf seed or witness a fold-trace
   collision in `combineRoot`/`combineTree` or a salted leaf-commitment collision in `leafCommit`.

## Scope and Abstractions

This module proves deterministic collision-disjunction lemmas — NOT computational or game-based
binding or hiding security (no `IsPPT`, adversary game, or computational PRG/RO assumptions).
In particular:
* `multiTreeBavcFoldRoot` models tree and root hashing via a two-level sequential left fold
  `bavcFoldComPoly` rather than single multi-input `H₁` calls, and `oneTreeOpeningComs` takes an
  abstract `leafCommit salt i j sd` rather than joint `(sd, com)` derivation with tweak `i + L - 1`.
* `OneTreeOpening` is a syntactic opening record without embedding
  `tOpenAccepted p op.iDelta = true`.

## Main definitions

* `Cslib.Crypto.FAEST.bavcFoldComPoly`, `Cslib.Crypto.FAEST.bavcFoldPrefix`,
  `Cslib.Crypto.FAEST.bavcFoldStepPair`, `Cslib.Crypto.FAEST.IsFoldTraceCollision`,
  `Cslib.Crypto.FAEST.findFoldHashCollision`, `Cslib.Crypto.FAEST.IsSaltedLeafCommitCollision`:
  trace-restricted sequential-fold collision predicates and computable single-pass collision finder.
* `Cslib.Crypto.FAEST.multiTreeBavcFoldRoot`, `Cslib.Crypto.FAEST.OneTreeOpening`,
  `Cslib.Crypto.FAEST.oneTreeOpeningComs`: universe-polymorphic two-level sequential-fold
  commitment root, syntactic OneTree opening record, and reconstructed leaf-commitment table.

## Main results

* `Cslib.Crypto.FAEST.findFoldHashCollision_sound`,
  `Cslib.Crypto.FAEST.findFoldHashCollision_some_of_ne_eq`,
  `Cslib.Crypto.FAEST.findFoldHashCollision_self`,
  `Cslib.Crypto.FAEST.bavcFoldComPoly_collision_of_ne_eq`,
  `Cslib.Crypto.FAEST.multiTreeBavcFoldRoot_collision_of_ne_eq`: unconditional soundness,
  completeness, self-`none` property, and deterministic two-level fold-trace collision extraction.
* `Cslib.Crypto.FAEST.oneTreeOpeningComs_honest_eq`,
  `Cslib.Crypto.FAEST.oneTreeBavc_opening_collision_or_agree`: honest OneTree opening completeness
  and deterministic OneTree opening collision-or-agreement disjunction.

## References

* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST], Version 2.0 (2025),
  Sections 5.1-5.3 (BAVC building blocks, `BAVC.Commit`, `BAVC.Open`, `BAVC.Reconstruct`,
  Figures 5.2-5.5, Proposition 5.1, printed/PDF pp. 26-31) and Section 9.4.1 (Binding of
  `VOLECommit`, Lemma 9.15, printed/PDF pp. 72-76).
* `CslibFrontier.Crypto.Protocols.FAEST.BavcVole`.
-/

public section

namespace Cslib.Crypto.FAEST

open Cslib

/-! ### 1. Deterministic Sequential-Fold Collision Extraction -/

/-- Polymorphic sequential left-fold accumulator over `Fin n` leaf commitments `C` with digest `D`.
-/
@[expose] def bavcFoldComPoly {D C : Type*} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) : D :=
  Fin.foldl n (fun acc j => combine acc (coms j)) iv

/-- Prefix fold of `bavcFoldComPoly` over the first `min k n` commitments. -/
@[expose] def bavcFoldPrefix {D C : Type*} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) : ℕ → D
  | 0 => iv
  | k + 1 =>
    if hk : k < n then
      combine (bavcFoldPrefix combine iv coms k) (coms ⟨k, hk⟩)
    else
      bavcFoldPrefix combine iv coms k

/-- Exact step input pair `(prefix_digest, commitment)` fed to `combine` at step `j : Fin n`. -/
@[expose] def bavcFoldStepPair {D C : Type*} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) (j : Fin n) : D × C :=
  (bavcFoldPrefix combine iv coms j.val, coms j)

/-- Trace-restricted collision predicate for `bavcFoldComPoly`: there exists a step `j : Fin n`
where the actual fold traces of `coms₁` and `coms₂` feed distinct input pairs that collide under
`combine`. False whenever `coms₁ = coms₂`, so it cannot hold by pigeonhole. -/
@[expose] def IsFoldTraceCollision {D C : Type*} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms₁ coms₂ : Fin n → C) : Prop :=
  ∃ j : Fin n,
    bavcFoldStepPair combine iv coms₁ j ≠ bavcFoldStepPair combine iv coms₂ j ∧
    combine (bavcFoldStepPair combine iv coms₁ j).1 (bavcFoldStepPair combine iv coms₁ j).2 =
      combine (bavcFoldStepPair combine iv coms₂ j).1 (bavcFoldStepPair combine iv coms₂ j).2

/-- Opening-pinned collision witness predicate for salted leaf commitment derivation
`leafCommit salt treeIdx leafIdx seed = com` on `salt` and actual seed pair `seedPair x` guarded
by `active x`. False whenever `seedPair` pairs identical seeds. -/
@[expose] def IsSaltedLeafCommitCollision {Salt Node Com ι : Type*}
    (leafCommit : Salt → ℕ → ℕ → Node → Com) (salt : Salt) (active : ι → Prop)
    (treeIdx leafIdx : ι → ℕ) (seedPair : ι → Node × Node) : Prop :=
  ∃ x : ι, active x ∧
    (seedPair x).1 ≠ (seedPair x).2 ∧
    leafCommit salt (treeIdx x) (leafIdx x) (seedPair x).1 =
      leafCommit salt (treeIdx x) (leafIdx x) (seedPair x).2

private def findFoldStep {D C : Type*} [DecidableEq D] [DecidableEq C]
    (combine : D → C → D) (c₁ c₂ : C)
    (st : D × D × Option ((D × C) × (D × C))) :
    D × D × Option ((D × C) × (D × C)) :=
  let (acc₁, acc₂, found) := st
  let acc₁' := combine acc₁ c₁
  let acc₂' := combine acc₂ c₂
  match found with
  | some res => (acc₁', acc₂', some res)
  | none =>
    let p₁ : D × C := (acc₁, c₁)
    let p₂ : D × C := (acc₂, c₂)
    if p₁ ≠ p₂ ∧ acc₁' = acc₂' then (acc₁', acc₂', some (p₁, p₂))
    else (acc₁', acc₂', none)

/-- Computable single-pass linear-scan fold-trace collision finder returning the first colliding
input pair `(p₁, p₂) : (D × C) × (D × C)` encountered along the execution traces of `coms₁` and
`coms₂` over `Fin n`. -/
def findFoldHashCollision {D C : Type*} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C) :
    Option ((D × C) × (D × C)) :=
  match Fin.foldl n (fun st j => findFoldStep combine (coms₁ j) (coms₂ j) st) (iv, iv, none) with
  | (_, _, found) => found

private theorem bavcFoldPrefix_succ_of_lt {D C : Type*} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) {k : ℕ} (hk : k < n) :
    bavcFoldPrefix combine iv coms (k + 1) =
      combine (bavcFoldPrefix combine iv coms k) (coms ⟨k, hk⟩) := by
  dsimp only [bavcFoldPrefix]
  rw [dite_eq_left hk]

private theorem bavcFoldPrefix_eq_foldl {D C : Type*} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) :
    ∀ (m : ℕ) (hm : m ≤ n),
      bavcFoldPrefix combine iv coms m =
        Fin.foldl m (fun acc (j : Fin m) => combine acc (coms ⟨j.val, lt_of_lt_of_le j.isLt hm⟩))
          iv
  | 0, _ => rfl
  | k + 1, hk1 => by
    rw [bavcFoldPrefix_succ_of_lt combine iv coms hk1, Fin.foldl_succ_last,
      bavcFoldPrefix_eq_foldl combine iv coms k (Nat.le_of_lt hk1)]
    rfl

private theorem findFoldHashCollision_fold_inv {D C : Type*} [DecidableEq D] [DecidableEq C]
    {n : ℕ} (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C) :
    ∀ (m : ℕ) (hm : m ≤ n),
      match Fin.foldl m
        (fun st (j : Fin m) =>
          findFoldStep combine (coms₁ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
            (coms₂ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) st) (iv, iv, none) with
      | (acc₁, acc₂, found) =>
        acc₁ = bavcFoldPrefix combine iv coms₁ m ∧
        acc₂ = bavcFoldPrefix combine iv coms₂ m ∧
        (∀ p₁ p₂, found = some (p₁, p₂) →
          p₁ ≠ p₂ ∧ combine p₁.1 p₁.2 = combine p₂.1 p₂.2 ∧
          ∃ j : Fin n,
            p₁ = bavcFoldStepPair combine iv coms₁ j ∧ p₂ = bavcFoldStepPair combine iv coms₂ j) ∧
        (found = none → acc₁ = acc₂ →
          ∀ j : Fin n, j.val < m → coms₁ j = coms₂ j)
  | 0, _ => ⟨rfl, rfl, fun _ _ h => (nomatch h), fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    have hprevInv := findFoldHashCollision_fold_inv combine iv coms₁ coms₂ k (Nat.le_of_lt hk)
    dsimp only
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    generalize hprev : Fin.foldl k
      (fun st (j : Fin k) =>
        findFoldStep combine (coms₁ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)⟩)
          (coms₂ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)⟩) st) (iv, iv, none) = prev
    rw [hprev] at hprevInv
    rcases prev with ⟨acc₁, acc₂, found⟩
    obtain ⟨h1, h2, hsound, hcomp⟩ := hprevInv
    let j₀ : Fin n := ⟨k, hk⟩
    have h1' : combine acc₁ (coms₁ j₀) = bavcFoldPrefix combine iv coms₁ (k + 1) := by
      rw [bavcFoldPrefix_succ_of_lt _ _ _ hk, h1]
    have h2' : combine acc₂ (coms₂ j₀) = bavcFoldPrefix combine iv coms₂ (k + 1) := by
      rw [bavcFoldPrefix_succ_of_lt _ _ _ hk, h2]
    dsimp only [findFoldStep]
    cases found with
    | some res =>
      exact ⟨h1', h2', fun p₁ p₂ h => hsound p₁ p₂ (by simpa only [Option.some.injEq] using h),
        fun h => (nomatch h)⟩
    | none =>
      split_ifs with hcol
      · refine ⟨h1', h2', fun p₁ p₂ h => ?_, fun h => (nomatch h)⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨hcol.1, hcol.2, j₀, by simp only [bavcFoldStepPair, h1, j₀],
          by simp only [bavcFoldStepPair, h2, j₀]⟩
      · refine ⟨h1', h2', fun _ _ h => (nomatch h), fun _ heq' j hj => ?_⟩
        have hpeq : ((acc₁, coms₁ j₀) : D × C) = (acc₂, coms₂ j₀) := by
          by_contra hne
          exact hcol ⟨hne, heq'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heqk
        · exact hcomp rfl (congrArg Prod.fst hpeq) j hlt
        · exact (Fin.ext heqk : j = j₀) ▸ congrArg Prod.snd hpeq

/-- **Unconditional soundness of `findFoldHashCollision`**: any `some (p₁, p₂)` returned by
`findFoldHashCollision` (with no preconditions on `coms₁` or `coms₂`) is a distinct colliding
input pair drawn from the exact fold traces at some step `j : Fin n`. -/
theorem findFoldHashCollision_sound {D C : Type*} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C) {p₁ p₂ : D × C}
    (hsome : findFoldHashCollision combine iv coms₁ coms₂ = some (p₁, p₂)) :
    p₁ ≠ p₂ ∧ combine p₁.1 p₁.2 = combine p₂.1 p₂.2 ∧
      ∃ j : Fin n,
        p₁ = bavcFoldStepPair combine iv coms₁ j ∧
        p₂ = bavcFoldStepPair combine iv coms₂ j := by
  have hinv := findFoldHashCollision_fold_inv combine iv coms₁ coms₂ n le_rfl
  dsimp only [findFoldHashCollision] at hsome
  rcases hfold : Fin.foldl n _ (iv, iv, none) with ⟨acc₁, acc₂, found⟩
  rw [hfold] at hinv hsome
  exact hinv.2.2.1 p₁ p₂ hsome

/-- **Completeness of `findFoldHashCollision`**: whenever `coms₁ ≠ coms₂` yield the same folded
digest, `findFoldHashCollision` returns `some (p₁, p₂)` witnessing an explicit
`IsFoldTraceCollision`. -/
theorem findFoldHashCollision_some_of_ne_eq {D C : Type*} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C)
    (hne : coms₁ ≠ coms₂)
    (heq : bavcFoldComPoly combine iv coms₁ = bavcFoldComPoly combine iv coms₂) :
    ∃ p₁ p₂ : D × C,
      findFoldHashCollision combine iv coms₁ coms₂ = some (p₁, p₂) ∧
      p₁ ≠ p₂ ∧ combine p₁.1 p₁.2 = combine p₂.1 p₂.2 ∧
      ∃ j : Fin n,
        p₁ = bavcFoldStepPair combine iv coms₁ j ∧
        p₂ = bavcFoldStepPair combine iv coms₂ j := by
  cases hres : findFoldHashCollision combine iv coms₁ coms₂ with
  | some p => exact ⟨p.1, p.2, rfl, findFoldHashCollision_sound combine iv coms₁ coms₂ hres⟩
  | none =>
    exfalso
    have hinv := findFoldHashCollision_fold_inv combine iv coms₁ coms₂ n le_rfl
    dsimp only [findFoldHashCollision] at hres
    rcases hfold : Fin.foldl n _ (iv, iv, none) with ⟨acc₁, acc₂, found⟩
    rw [hfold] at hinv hres
    obtain ⟨h1, h2, _, hcomp⟩ := hinv
    apply hne
    funext j
    refine hcomp hres ?_ j j.isLt
    rw [h1, h2, bavcFoldPrefix_eq_foldl _ _ _ n le_rfl, bavcFoldPrefix_eq_foldl _ _ _ n le_rfl]
    exact heq

/-- On identical commitment tables, `findFoldHashCollision` always returns `none`. -/
theorem findFoldHashCollision_self {D C : Type*} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (iv : D) (coms : Fin n → C) :
    findFoldHashCollision combine iv coms coms = none := by
  cases hres : findFoldHashCollision combine iv coms coms with
  | none => rfl
  | some p =>
    rcases p with ⟨p₁, p₂⟩
    obtain ⟨hpne, _, _, rfl, rfl⟩ := findFoldHashCollision_sound combine iv coms coms hres
    exact absurd rfl hpne

/-- Deterministic trace-collision disjunction for `bavcFoldComPoly`: two distinct commitment tables
sharing a folded digest yield an `IsFoldTraceCollision` witness. -/
theorem bavcFoldComPoly_collision_of_ne_eq {D C : Type*} {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C) (hne : coms₁ ≠ coms₂)
    (heq : bavcFoldComPoly combine iv coms₁ = bavcFoldComPoly combine iv coms₂) :
    IsFoldTraceCollision combine iv coms₁ coms₂ := by
  classical
  obtain ⟨_, _, _, hpne, hpcomb, j, rfl, rfl⟩ :=
    findFoldHashCollision_some_of_ne_eq combine iv coms₁ coms₂ hne heq
  exact ⟨j, hpne, hpcomb⟩

/-! ### 2. Two-Level Sequential-Fold Root and OneTree Opening Consistency -/

/-- Two-level sequential-fold `τ`-tree BAVC root hash over abstract `Digest` and `Com` types. -/
@[expose] def multiTreeBavcFoldRoot {Digest Com : Type*} (p : FaestBavcParams)
    (combineRoot : Digest → Digest → Digest)
    (combineTree : Digest → Com → Digest)
    (ivRoot : Digest) (ivTree : Fin p.tau → Digest)
    (coms : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → Com) : Digest :=
  bavcFoldComPoly combineRoot ivRoot fun i => bavcFoldComPoly combineTree (ivTree i) (coms i)

/-- Deterministic two-level sequential-fold collision disjunction: two distinct commitment tables
sharing a `multiTreeBavcFoldRoot` yield an `IsFoldTraceCollision` in either `combineRoot` or
`combineTree`. -/
theorem multiTreeBavcFoldRoot_collision_of_ne_eq {Digest Com : Type*} (p : FaestBavcParams)
    (combineRoot : Digest → Digest → Digest)
    (combineTree : Digest → Com → Digest)
    (ivRoot : Digest) (ivTree : Fin p.tau → Digest)
    (coms₁ coms₂ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → Com)
    (hne : coms₁ ≠ coms₂)
    (heq : multiTreeBavcFoldRoot p combineRoot combineTree ivRoot ivTree coms₁ =
      multiTreeBavcFoldRoot p combineRoot combineTree ivRoot ivTree coms₂) :
    IsFoldTraceCollision combineRoot ivRoot
        (fun i => bavcFoldComPoly combineTree (ivTree i) (coms₁ i))
        (fun i => bavcFoldComPoly combineTree (ivTree i) (coms₂ i)) ∨
      ∃ i : Fin p.tau, IsFoldTraceCollision combineTree (ivTree i) (coms₁ i) (coms₂ i) := by
  classical
  let h1 : Fin p.tau → Digest := fun i =>
    bavcFoldComPoly combineTree (ivTree i) (coms₁ i)
  let h2 : Fin p.tau → Digest := fun i =>
    bavcFoldComPoly combineTree (ivTree i) (coms₂ i)
  by_cases hroots : h1 = h2
  · right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, bavcFoldComPoly_collision_of_ne_eq combineTree (ivTree i) (coms₁ i) (coms₂ i) hi
      (congrFun hroots i)⟩
  · left
    exact bavcFoldComPoly_collision_of_ne_eq combineRoot ivRoot h1 h2 hroots heq

/-- Syntactic OneTree BAVC opening payload for challenge `iDelta`: co-path node seeds plus one
`hiddenCom i` per challenged leaf `iDelta i` (does not embed `tOpenAccepted p iDelta = true`). -/
structure OneTreeOpening (p : FaestBavcParams) (Seed Com : Type*) where
  /-- Decoded non-grinding leaf indices `iDelta : ∀ i < τ, Fin (2 ^ d_i)`. -/
  iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)
  /-- Co-path node seeds supplying every node in `copathSiblings L (M(iDelta))`. -/
  copathVal : Fin (2 * p.totalLeavesL - 1) → Seed
  /-- Submitted leaf commitments at the `τ` unopened positions `iDelta i`. -/
  hiddenCom : Fin p.tau → Com

/-- Leaf-commitment table reconstructed by the verifier from a `OneTreeOpening` under abstract
`leafCommit salt i j sd`. -/
@[expose] def oneTreeOpeningComs {Seed Com Salt : Type*} (p : FaestBavcParams)
    (expand : Seed → ℕ → Seed × Seed)
    (leafCommit : Salt → ℕ → ℕ → Seed → Com)
    (salt : Salt) (op : OneTreeOpening p Seed Com) :
    ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → Com :=
  let M := markedSet p.totalLeavesL (challengedLeafSet p op.iDelta)
  fun i j =>
    if j = op.iDelta i then op.hiddenCom i
    else
      let sd := reconstructOneTreeSeed expand M op.copathVal (posInTreeFin p i j)
      leafCommit salt i.val j.val sd

/-- **Honest OneTree opening completeness**: when `op.copathVal` agrees with `oneTreeSeed` on
`copathSiblings` and `op.hiddenCom` supplies the honest leaf commitments at `op.iDelta`,
`oneTreeOpeningComs` reproduces the full honest leaf-commitment table at every `(i, j)`. -/
theorem oneTreeOpeningComs_honest_eq {Seed Com Salt : Type*} (p : FaestBavcParams)
    (expand : Seed → ℕ → Seed × Seed) (rootSeed : Seed)
    (leafCommit : Salt → ℕ → ℕ → Seed → Com) (salt : Salt)
    (op : OneTreeOpening p Seed Com)
    (hcop : ∀ x ∈ copathSiblings p.totalLeavesL
      (markedSet p.totalLeavesL (challengedLeafSet p op.iDelta)),
      op.copathVal x = oneTreeSeed expand rootSeed x)
    (hhid : ∀ i : Fin p.tau,
      op.hiddenCom i = leafCommit salt i.val (op.iDelta i).val
        (oneTreeSeed expand rootSeed (posInTreeFin p i (op.iDelta i)))) :
    ∀ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)),
      oneTreeOpeningComs p expand leafCommit salt op i j =
        leafCommit salt i.val j.val (oneTreeSeed expand rootSeed (posInTreeFin p i j)) := by
  intro i j
  dsimp only [oneTreeOpeningComs]
  split_ifs with hji
  · subst hji
    exact hhid i
  · congr 1
    exact reconstructOneTreeSeed_eq_oneTreeSeed expand rootSeed
      (fun _ => root_mem_of_isMarkedClosure
        (isMarkedClosure_markedSet (challengedLeafSet_leaves p op.iDelta))
        (challengedLeafSet_nonempty p op.iDelta))
      op.copathVal hcop (posInTreeFin p i j)
      (posInTreeFin_not_mem_markedSet p op.iDelta hji)

/-- Deterministic OneTree opening collision-or-agreement disjunction: if two `OneTreeOpening`
payloads `op₁` and `op₂` yield the same sequential-fold `multiTreeBavcFoldRoot`, then either an
`IsFoldTraceCollision` exists in `combineRoot` or `combineTree`, or an
`IsSaltedLeafCommitCollision` exists in `leafCommit` at `salt`, or both openings reconstruct
identical leaf seeds at every shared non-challenged leaf `(i, j)`. -/
theorem oneTreeBavc_opening_collision_or_agree {Digest Com Seed Salt : Type*} (p : FaestBavcParams)
    (expand : Seed → ℕ → Seed × Seed)
    (leafCommit : Salt → ℕ → ℕ → Seed → Com)
    (combineRoot : Digest → Digest → Digest)
    (combineTree : Digest → Com → Digest)
    (ivRoot : Digest) (ivTree : Fin p.tau → Digest)
    (salt : Salt) (op₁ op₂ : OneTreeOpening p Seed Com)
    (hroot :
      multiTreeBavcFoldRoot p combineRoot combineTree ivRoot ivTree
        (oneTreeOpeningComs p expand leafCommit salt op₁) =
      multiTreeBavcFoldRoot p combineRoot combineTree ivRoot ivTree
        (oneTreeOpeningComs p expand leafCommit salt op₂)) :
    IsFoldTraceCollision combineRoot ivRoot
        (fun i => bavcFoldComPoly combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op₁ i))
        (fun i => bavcFoldComPoly combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op₂ i)) ∨
      (∃ i : Fin p.tau,
        IsFoldTraceCollision combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op₁ i)
          (oneTreeOpeningComs p expand leafCommit salt op₂ i)) ∨
      IsSaltedLeafCommitCollision leafCommit salt
        (fun q : Σ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) =>
          q.2 ≠ op₁.iDelta q.1 ∧ q.2 ≠ op₂.iDelta q.1)
        (fun q => q.1.val) (fun q => q.2.val)
        (fun q =>
          (reconstructOneTreeSeed expand
             (markedSet p.totalLeavesL (challengedLeafSet p op₁.iDelta))
             op₁.copathVal (posInTreeFin p q.1 q.2),
           reconstructOneTreeSeed expand
             (markedSet p.totalLeavesL (challengedLeafSet p op₂.iDelta))
             op₂.copathVal (posInTreeFin p q.1 q.2))) ∨
      (∀ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)),
        j ≠ op₁.iDelta i → j ≠ op₂.iDelta i →
          reconstructOneTreeSeed expand (markedSet p.totalLeavesL (challengedLeafSet p op₁.iDelta))
            op₁.copathVal (posInTreeFin p i j) =
          reconstructOneTreeSeed expand (markedSet p.totalLeavesL (challengedLeafSet p op₂.iDelta))
            op₂.copathVal (posInTreeFin p i j)) := by
  by_cases hct : ∀ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)),
      oneTreeOpeningComs p expand leafCommit salt op₁ i j =
        oneTreeOpeningComs p expand leafCommit salt op₂ i j
  · by_cases hsd : ∀ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)),
        j ≠ op₁.iDelta i → j ≠ op₂.iDelta i →
          reconstructOneTreeSeed expand (markedSet p.totalLeavesL (challengedLeafSet p op₁.iDelta))
            op₁.copathVal (posInTreeFin p i j) =
          reconstructOneTreeSeed expand (markedSet p.totalLeavesL (challengedLeafSet p op₂.iDelta))
            op₂.copathVal (posInTreeFin p i j)
    · exact Or.inr (Or.inr (Or.inr hsd))
    · right
      right
      left
      push Not at hsd
      obtain ⟨i, j, hj1, hj2, hne⟩ := hsd
      have hceq := hct i j
      dsimp only [oneTreeOpeningComs] at hceq
      simp only [hj1, hj2, ↓reduceIte] at hceq
      exact ⟨⟨i, j⟩, ⟨hj1, hj2⟩, hne, hceq⟩
  · have hneComs : oneTreeOpeningComs p expand leafCommit salt op₁ ≠
        oneTreeOpeningComs p expand leafCommit salt op₂ :=
      fun h => hct fun i j => congrFun (congrFun h i) j
    rcases multiTreeBavcFoldRoot_collision_of_ne_eq p combineRoot combineTree ivRoot ivTree
        (oneTreeOpeningComs p expand leafCommit salt op₁)
        (oneTreeOpeningComs p expand leafCommit salt op₂) hneComs hroot with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

-- Concrete `findFoldHashCollision` extraction witness on a colliding parity combiner over `Fin 2`.
private example :
    let combine : ℕ → ℕ → ℕ := fun acc x => (acc + x) % 2
    let c₁ : Fin 2 → ℕ := ![0, 1]
    let c₂ : Fin 2 → ℕ := ![2, 1]
    bavcFoldComPoly combine 0 c₁ = bavcFoldComPoly combine 0 c₂ ∧
    findFoldHashCollision combine 0 c₁ c₂ = some ((0, 0), (0, 2)) ∧
    findFoldHashCollision combine 0 c₁ c₁ = none := by
  decide

-- Concrete `L = 4` (`λ = 2`, `τ = 2`, `w = 0`) witness exercising `multiTreeBavcFoldRoot` and
-- `findFoldHashCollision` at `λ < 8` (polymorphic operation with no byte truncation).
private example :
    let p : FaestBavcParams :=
      { chal := { securityBits := 2, repetitions := 2, grindingBits := 0,
                  repetitions_pos := by decide, grindingBits_le := by decide,
                  repetitions_le := by decide }
        tOpen := 2 }
    let combine : ℕ → ℕ → ℕ := fun acc x => (acc + x) % 2
    let c₁ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → ℕ :=
      fun _ j => if j.val = 0 then 0 else 1
    let c₂ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → ℕ :=
      fun _ j => if j.val = 0 then 2 else 1
    multiTreeBavcFoldRoot p combine combine 0 (fun _ => 0) c₁ =
      multiTreeBavcFoldRoot p combine combine 0 (fun _ => 0) c₂ ∧
    findFoldHashCollision combine 0 (c₁ ⟨0, by decide⟩) (c₂ ⟨0, by decide⟩) =
      some ((0, 0), (0, 2)) := by
  decide

-- Non-vacuity check: when `op₁ = op₂`, all three collision disjuncts in
-- `oneTreeBavc_opening_collision_or_agree` are provably false regardless of the combiners.
private example {Digest Com Seed Salt : Type*} (p : FaestBavcParams)
    (expand : Seed → ℕ → Seed × Seed)
    (leafCommit : Salt → ℕ → ℕ → Seed → Com)
    (combineRoot : Digest → Digest → Digest)
    (combineTree : Digest → Com → Digest)
    (ivRoot : Digest) (ivTree : Fin p.tau → Digest)
    (salt : Salt) (op : OneTreeOpening p Seed Com) :
    ¬ IsFoldTraceCollision combineRoot ivRoot
        (fun i => bavcFoldComPoly combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op i))
        (fun i => bavcFoldComPoly combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op i)) ∧
      (∀ i : Fin p.tau,
        ¬ IsFoldTraceCollision combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op i)
          (oneTreeOpeningComs p expand leafCommit salt op i)) ∧
      ¬ IsSaltedLeafCommitCollision leafCommit salt
        (fun q : Σ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) =>
          q.2 ≠ op.iDelta q.1 ∧ q.2 ≠ op.iDelta q.1)
        (fun q => q.1.val) (fun q => q.2.val)
        (fun q =>
          (reconstructOneTreeSeed expand
             (markedSet p.totalLeavesL (challengedLeafSet p op.iDelta))
             op.copathVal (posInTreeFin p q.1 q.2),
           reconstructOneTreeSeed expand
             (markedSet p.totalLeavesL (challengedLeafSet p op.iDelta))
             op.copathVal (posInTreeFin p q.1 q.2))) :=
  ⟨fun ⟨_, hne, _⟩ => hne rfl, fun _ ⟨_, hne, _⟩ => hne rfl, fun ⟨_, _, hne, _⟩ => hne rfl⟩

end Cslib.Crypto.FAEST
