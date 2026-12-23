/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.TwoChannelStability
public import CslibFrontier.Crypto.Protocols.BCS.ROM.State

/-!
# Compressed-Oracle BCS Trace Bridge, Unordered Bad Events, and Readout Soundness Engine

This module bridges two-channel compressed random-oracle databases
(`CslibFrontier.Crypto.Quantum.QROM.TwoChannelStability`) to `Cslib.Crypto.Protocols.BCS`
straight-line extraction and
round-by-round soundness / knowledge soundness ([CMS2019]; [Zhandry2019]; [CFHL2021]).

## Main definitions

* `Cslib.Crypto.QROM.dbToTrace`: canonical association-list trace projection from a compressed
  Merkle database.
* `Cslib.Crypto.QROM.bcsBadColl`, `Cslib.Crypto.QROM.bcsBadFSAtWith`,
  `Cslib.Crypto.QROM.bcsBadDBWith`, `Cslib.Crypto.QROM.bcsBadFSAt`, `Cslib.Crypto.QROM.bcsBadFS`,
  `Cslib.Crypto.QROM.bcsBadDB`: pure unordered compressed-database bad events capturing Merkle
  collisions and round-by-round escapes (both generic in a per-round table extractor and
  specialized to `bcsExtractTable`).
## Main results

* `Cslib.Crypto.QROM.bcsExtractTable_update_eq_of_avoid`,
  `Cslib.Crypto.QROM.bcsExtractTranscript_update_eq_of_avoid`: arbitrary-position insertion
  invariance
  for straight-line Merkle extraction.
* `Cslib.Crypto.QROM.norm_projTwoDB_bcsBadDBWith_le`,
  `Cslib.Crypto.QROM.bcsBadDB_stable_MT`, `Cslib.Crypto.QROM.bcsBadDB_stable_FS`,
  `Cslib.Crypto.QROM.norm_projTwoDB_bcsBadDB_le`: compressed-oracle stability bounds for generic
  per-round-extractor bad events and for `bcsBadDB`.

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021 (full version
  `arXiv:2010.11658v4`: Section 4.2, Corollary 4.2, PDF p. 10; Section 5.1, Definition 5.5,
  Lemma 5.6, and Theorem 5.7, PDF pp. 14-15).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### Unordered trace projection from compressed databases & insertion invariance -/

section TraceBridge

/-- Canonical association-list Merkle trace of `D_MT : OracleDB ι_MT (BitString σ)`. -/
@[expose] noncomputable def dbToTrace {ι_MT : Type*} [Fintype ι_MT] {σ : ℕ}
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) :
    List (List Bool × List Bool) :=
  (univ : Finset ι_MT).toList.filterMap fun q =>
    (D_MT q).map fun y => (toBits q, List.ofFn y)

private noncomputable def dbToFsTrace {ι_FS : Type*} {Stmt Chal : Type} [Fintype ι_FS]
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (D_FS : OracleDB ι_FS Chal) :
    List (BCSFSQuery Stmt Chal × Chal) :=
  (univ : Finset ι_FS).toList.filterMap fun z =>
    (D_FS z).map fun c => (fsDecode z, c)

/-- Membership characterization for `dbToTrace`. -/
theorem mem_dbToTrace_iff {ι_MT : Type*} [Fintype ι_MT] {σ : ℕ}
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ))
    (p : List Bool × List Bool) :
    p ∈ dbToTrace toBits D_MT ↔
      ∃ q : ι_MT, ∃ y : BitString σ, D_MT q = some y ∧ (toBits q, List.ofFn y) = p := by
  simp only [dbToTrace, List.mem_filterMap, Finset.mem_toList, mem_univ, true_and,
    Option.map_eq_some_iff]

private theorem length_filterMap_db_eq_card_support {ι α β : Type*} [Fintype ι]
    (D : OracleDB ι α) (f : ι → α → β) :
    ((univ : Finset ι).toList.filterMap fun x => (D x).map (f x)).length =
      (dbSupport D).card := by
  classical
  have haux (l : List ι) :
      (l.filterMap fun x => (D x).map (f x)).length = (l.filter fun x => (D x).isSome).length := by
    induction l with
    | nil => rfl
    | cons x xs ih => cases h : D x <;> simp [h, ih]
  rw [haux, ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  exact congrArg Finset.card (Finset.ext fun x => by simp [dbSupport, Option.isSome_iff_ne_none])

/-- Length of `dbToTrace` equals `(dbSupport D_MT).card`. -/
theorem length_dbToTrace {ι_MT : Type*} [Fintype ι_MT] {σ : ℕ}
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) :
    (dbToTrace toBits D_MT).length = (dbSupport D_MT).card :=
  length_filterMap_db_eq_card_support D_MT fun q y => (toBits q, List.ofFn y)

private theorem findQueryInTrace_filterMap_update_eq {ι_MT : Type*} [DecidableEq ι_MT]
    {σ : ℕ} (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ))
    (q₀ : ι_MT) (y₀ : BitString σ) {digest : List Bool} (hne : List.ofFn y₀ ≠ digest)
    (l : List ι_MT) :
    findQueryInTrace (l.filterMap fun q =>
        (Function.update D_MT q₀ (some y₀) q).map fun y => (toBits q, List.ofFn y)) digest =
      findQueryInTrace (l.filterMap fun q =>
        (Function.update D_MT q₀ none q).map fun y => (toBits q, List.ofFn y)) digest := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    by_cases hq : q = q₀
    · subst hq
      simp only [List.filterMap_cons, Function.update_self, Option.map_some, Option.map_none]
      rw [findQueryInTrace_cons_of_ne _ _ hne, ih]
    · simp only [List.filterMap_cons, Function.update_of_ne hq]
      cases D_MT q with
      | none => exact ih
      | some y =>
        simp only [Option.map_some, findQueryInTrace, List.find?_cons]
        cases List.ofFn y == digest <;> first | exact ih | rfl

private theorem extractNodeFromTrace_update_eq_of_avoid {ι_MT : Type*}
    [Fintype ι_MT] [DecidableEq ι_MT]
    {σ : ℕ} (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT)
    (y₀ : BitString σ) (d : ℕ) (rt : List Bool) (i : ℕ)
    (hrt : List.ofFn y₀ ≠ rt)
    (hchildren : ∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
      List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) :
    extractNodeFromTrace (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) d rt i =
      extractNodeFromTrace (dbToTrace toBits (Function.update D_MT q₀ none)) d rt i := by
  induction d generalizing rt with
  | zero => rfl
  | succ d ih =>
    simp only [extractNodeFromTrace_succ, findPreimageInTrace]
    rw [show findQueryInTrace (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rt =
        findQueryInTrace (dbToTrace toBits (Function.update D_MT q₀ none)) rt from
      findQueryInTrace_filterMap_update_eq toBits D_MT q₀ y₀ hrt _]
    cases hq : findQueryInTrace (dbToTrace toBits (Function.update D_MT q₀ none)) rt with
    | none => rfl
    | some qbits =>
      have hch := hchildren (qbits, rt) (mem_of_findQueryInTrace_eq_some hq)
      simp only [Option.map_some, Option.bind_some]
      split_ifs <;> [exact ih _ hch.1; exact ih _ hch.2]

/-- Arbitrary-position `bcsExtractTable` invariance under single-slot Merkle DB update. -/
theorem bcsExtractTable_update_eq_of_avoid {ι_MT : Type*} [Fintype ι_MT] [DecidableEq ι_MT]
    {σ d : ℕ} {Sym : Type} (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT)
    (y₀ : BitString σ) (rt : List Bool)
    (hrt : List.ofFn y₀ ≠ rt)
    (hchildren : ∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
      List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) :
    bcsExtractTable decSym defaultSym
        (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) d rt =
      bcsExtractTable decSym defaultSym
        (dbToTrace toBits (Function.update D_MT q₀ none)) d rt := by
  funext idx
  simp only [bcsExtractTable, extractLeafFromTrace,
    extractNodeFromTrace_update_eq_of_avoid toBits D_MT q₀ y₀ d rt idx.val hrt hchildren]
  cases hnode : extractNodeFromTrace (dbToTrace toBits (Function.update D_MT q₀ none)) d rt idx.val
    with
  | none => rfl
  | some digest =>
    have hne : List.ofFn y₀ ≠ digest := by
      rcases eq_or_mem_of_extractNodeFromTrace_eq_some hnode with rfl | ⟨p, hp, rfl | rfl⟩ <;>
        first | exact hrt | exact (hchildren p hp).1 | exact (hchildren p hp).2
    simp only [Option.bind_some, dbToTrace,
      findQueryInTrace_filterMap_update_eq toBits D_MT q₀ y₀ hne]

/-- Arbitrary-position `bcsExtractTranscript` invariance under single-slot Merkle DB update. -/
theorem bcsExtractTranscript_update_eq_of_avoid {ι_MT : Type*} [Fintype ι_MT] [DecidableEq ι_MT]
    {σ d : ℕ} {Sym Chal : Type} (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT)
    (y₀ : BitString σ) (rts : List (List Bool)) (chals : List Chal)
    (hrts : ∀ rt ∈ rts, List.ofFn y₀ ≠ rt)
    (hchildren : ∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
      List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) :
    bcsExtractTranscript decSym defaultSym d
        (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rts chals =
      bcsExtractTranscript decSym defaultSym d
        (dbToTrace toBits (Function.update D_MT q₀ none)) rts chals :=
  List.map_congr_left fun ⟨rt, _⟩ hmem =>
    congrArg (·, _) (bcsExtractTable_update_eq_of_avoid decSym defaultSym toBits D_MT q₀ y₀ rt
      (hrts rt (List.of_mem_zip hmem).1) hchildren)

/-- `bcsExtractTranscript` on length-`m` prefixes of `List.ofFn roots` and `List.ofFn chals`
matches `(List.ofFn fun i => (bcsExtractOracles ... i, chals i)).take m`. -/
theorem bcsExtractTranscript_take_ofFn {r d : ℕ} {Sym Chal : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym) (tr_MT : List (List Bool × List Bool))
    (roots : Fin r → List Bool) (chals : Fin r → Chal) (m : ℕ) :
    bcsExtractTranscript decSym defaultSym d tr_MT
        ((List.ofFn roots).take m) ((List.ofFn chals).take m) =
      (List.ofFn fun i : Fin r =>
        (bcsExtractOracles decSym defaultSym tr_MT d roots i, chals i)).take m := by
  rw [← bcsExtractTranscript_ofFn, bcsExtractTranscript, bcsExtractTranscript, ← List.map_take]
  exact congrArg (List.map _) (List.ext_getElem (by simp) fun _ _ _ => by simp)

end TraceBridge

/-! ### Pure unordered compressed-database bad events and stability bounds -/

section BcsBadDB

variable {r d σ : ℕ} {Stmt Sym Chal : Type}
variable {ι_MT ι_FS : Type*} [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]

/-- Merkle-channel collision bad event on a compressed database `D_MT`: two entries with distinct
bit-string encodings share the same `σ`-bit digest. -/
@[expose] def bcsBadColl (toBits : ι_MT → List Bool)
    (D_MT : OracleDB ι_MT (BitString σ)) : Prop :=
  ∃ q₁ q₂ : ι_MT, ∃ y : BitString σ,
    D_MT q₁ = some y ∧ D_MT q₂ = some y ∧ toBits q₁ ≠ toBits q₂

omit [DecidableEq ι_MT] in
/-- Avoiding `bcsBadColl` ensures `TraceCollisionFree (dbToTrace toBits D_MT)`. -/
theorem traceCollisionFree_dbToTrace_of_not_bcsBadColl (toBits : ι_MT → List Bool)
    {D_MT : OracleDB ι_MT (BitString σ)} (hno : ¬ bcsBadColl toBits D_MT) :
    TraceCollisionFree (dbToTrace toBits D_MT) := by
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨q₁, y₁, hD₁, rfl⟩ := (mem_dbToTrace_iff toBits D_MT p₁).mp hp₁
  obtain ⟨q₂, y₂, hD₂, rfl⟩ := (mem_dbToTrace_iff toBits D_MT p₂).mp hp₂
  obtain rfl := List.ofFn_injective heq
  by_contra hne
  exact hno ⟨q₁, q₂, y₁, hD₁, hD₂, hne⟩

/-- Single Fiat–Shamir slot round-by-round escape predicate parameterized by a per-round table
extractor `extractTable i tr rt` (where `i` is the zero-based round index). -/
@[expose] def bcsBadFSAtWith (r : ℕ)
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (D_MT : OracleDB ι_MT (BitString σ)) (z : ι_FS) (c : Chal) : Prop :=
  let (x, rts, prevChals) := fsDecode z
  1 ≤ rts.length ∧ rts.length ≤ r ∧ prevChals.length + 1 = rts.length ∧
    let tr_MT := dbToTrace toBits D_MT
    let pref := (rts.dropLast.zip prevChals).mapIdx fun i (rt, c') => (extractTable i tr_MT rt, c')
    let π := extractTable (rts.length - 1) tr_MT (rts.getLastD [])
    doomed x pref ∧ ¬ goodStep x pref π c

/-- Combined unordered compressed-database bad event `bcsBadColl ∨ ∃ z c, D_FS z = some c ∧
bcsBadFSAtWith ...`, parameterized by a per-round table extractor `extractTable`. -/
@[expose] def bcsBadDBWith (r : ℕ)
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) : Prop :=
  bcsBadColl toBits Ds.1 ∨
    ∃ z : ι_FS, ∃ c : Chal, Ds.2 z = some c ∧
      bcsBadFSAtWith r extractTable toBits fsDecode doomed goodStep Ds.1 z c

/-- Single Fiat–Shamir slot round-by-round escape predicate relative to `D_MT`. -/
@[expose] noncomputable def bcsBadFSAt (r d : ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (D_MT : OracleDB ι_MT (BitString σ)) (z : ι_FS) (c : Chal) : Prop :=
  let (x, rts, prevChals) := fsDecode z
  1 ≤ rts.length ∧ rts.length ≤ r ∧ prevChals.length + 1 = rts.length ∧
    let tr_MT := dbToTrace toBits D_MT
    let pref := bcsExtractTranscript decSym defaultSym d tr_MT rts.dropLast prevChals
    let π := bcsExtractTable decSym defaultSym tr_MT d (rts.getLastD [])
    doomed x pref ∧ ¬ goodStep x pref π c

/-- Unordered Fiat–Shamir RBR escape bad event on `(D_MT, D_FS)`. -/
@[expose] noncomputable def bcsBadFS (r d : ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) : Prop :=
  ∃ z : ι_FS, ∃ c : Chal, Ds.2 z = some c ∧
    bcsBadFSAt r d decSym defaultSym toBits fsDecode doomed goodStep Ds.1 z c

/-- Combined pure unordered compressed-database bad event `bcsBadColl ∨ bcsBadFS`. -/
@[expose] noncomputable def bcsBadDB (r d : ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) : Prop :=
  bcsBadColl toBits Ds.1 ∨
    bcsBadFS r d decSym defaultSym toBits fsDecode doomed goodStep Ds

omit [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS] in
/-- `bcsBadDB` is false on the pair of empty compressed databases. -/
theorem not_bcsBadDB_empty (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop) :
    ¬ bcsBadDB (σ := σ) r d decSym defaultSym toBits fsDecode doomed goodStep
        (fun _ => none, fun _ => none) := by
  rintro (⟨q₁, _, _, hD, _, _⟩ | ⟨z, _, hD, _⟩) <;> cases hD

private theorem exists_stable_of_iff {α : Type*} {B : ℝ} {P Q : Option α → Prop}
    (hPQ : ∀ d, P d ↔ Q d)
    (h : ∃ F : Finset α, (F.card : ℝ) ≤ B ∧
      ((∀ d, (∀ y ∈ F, d ≠ some y) → ¬ Q d) ∨ (∀ d, (∀ y ∈ F, d ≠ some y) → Q d))) :
    ∃ F : Finset α, (F.card : ℝ) ≤ B ∧
      ((∀ d, (∀ y ∈ F, d ≠ some y) → ¬ P d) ∨ (∀ d, (∀ y ∈ F, d ≠ some y) → P d)) :=
  let ⟨F, hFc, hst⟩ := h
  ⟨F, hFc, hst.imp (fun h d hav hp => h d hav ((hPQ d).mp hp))
    (fun h d hav => (hPQ d).mpr (h d hav))⟩

private theorem bcsBadColl_update_iff_of_avoid (toBits : ι_MT → List Bool)
    (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT) (y₀ : BitString σ)
    (havoid : ∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none), p.2 ≠ List.ofFn y₀) :
    bcsBadColl toBits (Function.update D_MT q₀ (some y₀)) ↔
      bcsBadColl toBits (Function.update D_MT q₀ none) := by
  have hno : ∀ q, q ≠ q₀ → D_MT q ≠ some y₀ := fun q hq h =>
    havoid _ ((mem_dbToTrace_iff _ _ _).mpr ⟨q, y₀, by rwa [Function.update_of_ne hq], rfl⟩) rfl
  constructor <;> rintro ⟨q₁, q₂, y, h1, h2, hne⟩ <;> exact ⟨q₁, q₂, y, by grind, by grind, hne⟩

omit [DecidableEq ι_FS] in
private theorem bcsBadFSWith_update_iff_of_avoid
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal)
    (q₀ : ι_MT) (y₀ : BitString σ)
    (hextract : ∀ (i : ℕ) (rt : List Bool), List.ofFn y₀ ≠ rt →
      extractTable i (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rt =
        extractTable i (dbToTrace toBits (Function.update D_MT q₀ none)) rt)
    (hfs_roots : List.ofFn y₀ ∉
      (dbToFsTrace fsDecode D_FS).flatMap (fun ((_, rts, _), _) => rts.take r)) :
    (∃ z c, D_FS z = some c ∧ bcsBadFSAtWith r extractTable toBits fsDecode doomed goodStep
        (Function.update D_MT q₀ (some y₀)) z c) ↔
      (∃ z c, D_FS z = some c ∧ bcsBadFSAtWith r extractTable toBits fsDecode doomed goodStep
        (Function.update D_MT q₀ none) z c) := by
  refine exists_congr fun z => exists_congr fun c => and_congr_right fun hDz => ?_
  unfold bcsBadFSAtWith
  rcases hdec : fsDecode z with ⟨x, rts, prevChals⟩
  dsimp only
  refine and_congr_right fun hlen1 => and_congr_right fun hlen2 => and_congr_right fun _ => ?_
  have hrts : ∀ rt ∈ rts, List.ofFn y₀ ≠ rt := fun rt hrt heq =>
    hfs_roots (List.mem_flatMap.mpr ⟨((x, rts, prevChals), c),
      List.mem_filterMap.mpr ⟨z, Finset.mem_toList.mpr (mem_univ _), by simp [hDz, hdec]⟩,
      by simpa [List.take_of_length_le hlen2, heq] using hrt⟩)
  have hlast_mem : rts.getLastD [] ∈ rts := by
    rw [← List.dropLast_append_getLast (List.ne_nil_of_length_pos hlen1), List.getLastD_concat]
    simp
  let tr₁ := dbToTrace toBits (Function.update D_MT q₀ (some y₀))
  let tr₀ := dbToTrace toBits (Function.update D_MT q₀ none)
  have hpref :
      (rts.dropLast.zip prevChals).mapIdx (fun i (rt, c') => (extractTable i tr₁ rt, c')) =
        (rts.dropLast.zip prevChals).mapIdx (fun i (rt, c') => (extractTable i tr₀ rt, c')) :=
    List.ext_getElem (by simp) fun i _ _ => by
      simp only [List.getElem_mapIdx, List.getElem_zip]
      rw [hextract i _ (hrts _ (List.dropLast_subset rts (List.getElem_mem _)))]
  rw [hpref, hextract (rts.length - 1) _ (hrts _ hlast_mem)]

omit [DecidableEq ι_FS] in
private theorem bcsBadDBWith_stable_MT
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (hextract : ∀ (i : ℕ) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT) (y₀ : BitString σ)
      (rt : List Bool), List.ofFn y₀ ≠ rt →
      (∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
        List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) →
      extractTable i (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rt =
        extractTable i (dbToTrace toBits (Function.update D_MT q₀ none)) rt)
    (t_MT t_FS : ℕ) (q₀ : ι_MT) (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal)
    (h1 : (dbSupport D_MT).card ≤ t_MT) (h2 : (dbSupport D_FS).card ≤ t_FS) :
    ∃ F : Finset (BitString σ), (F.card : ℝ) ≤ 3 * (t_MT : ℝ) + (r : ℝ) * (t_FS : ℝ) ∧
      ((∀ d₀ : Option (BitString σ), (∀ y ∈ F, d₀ ≠ some y) →
          ¬ bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
              (Function.update D_MT q₀ d₀, D_FS)) ∨
       (∀ d₀ : Option (BitString σ), (∀ y ∈ F, d₀ ≠ some y) →
          bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
              (Function.update D_MT q₀ d₀, D_FS))) := by
  let D_MT₀ := Function.update D_MT q₀ none
  let forb := bcsForbiddenDigests r (dbToTrace toBits D_MT₀, dbToFsTrace fsDecode D_FS)
  let F : Finset (BitString σ) := univ.filter fun y => List.ofFn y ∈ forb
  have hFcard : (F.card : ℝ) ≤ 3 * (t_MT : ℝ) + (r : ℝ) * (t_FS : ℝ) := by
    have hsub : (dbSupport D_MT₀).card ≤ t_MT := (card_le_card fun q hq => by
      simp only [dbSupport, mem_filter, mem_univ, true_and, D_MT₀] at hq ⊢
      grind).trans h1
    exact_mod_cast ((card_le_card_of_injOn List.ofFn
      (fun _ h => List.mem_toFinset.mpr (mem_filter.mp h).2)
      (fun _ _ _ _ h => List.ofFn_injective h)).trans (List.toFinset_card_le _)).trans <|
      (length_bcsForbiddenDigests_le r _).trans <| by
        rw [length_dbToTrace, dbToFsTrace, length_filterMap_db_eq_card_support]
        exact Nat.add_le_add (Nat.mul_le_mul_left 3 hsub) (Nat.mul_le_mul_left r h2)
  have hiff : ∀ d₀ : Option (BitString σ), (∀ y ∈ F, d₀ ≠ some y) →
      (bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
          (Function.update D_MT q₀ d₀, D_FS) ↔
        bcsBadDBWith r extractTable toBits fsDecode doomed goodStep (D_MT₀, D_FS))
    | none, _ => Iff.rfl
    | some y₀, hav => by
      obtain ⟨hcoll, hchild, hfs⟩ := mem_bcsForbiddenDigests_not_elim fun hmem =>
        hav y₀ (mem_filter.mpr ⟨mem_univ _, hmem⟩) rfl
      exact or_congr (bcsBadColl_update_iff_of_avoid toBits D_MT q₀ y₀ hcoll)
        (bcsBadFSWith_update_iff_of_avoid extractTable toBits fsDecode doomed goodStep
          D_MT D_FS q₀ y₀ (fun i rt hrt => hextract i D_MT q₀ y₀ rt hrt hchild) hfs)
  exact ⟨F, hFcard, (Classical.em (bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
      (D_MT₀, D_FS))).elim
    (fun hb => Or.inr fun d₀ hav => (hiff d₀ hav).mpr hb)
    (fun hnb => Or.inl fun d₀ hav h => hnb ((hiff d₀ hav).mp h))⟩

omit [DecidableEq ι_MT] [Fintype ι_FS] in
private theorem bcsBadDBWith_stable_FS [Fintype Chal]
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    [∀ x pref π, DecidablePred (goodStep x pref π)]
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (z₀ : ι_FS) (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal) :
    ∃ F : Finset Chal, (F.card : ℝ) ≤ ε * (Fintype.card Chal : ℝ) ∧
      ((∀ d₀ : Option Chal, (∀ c ∈ F, d₀ ≠ some c) →
          ¬ bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
              (D_MT, Function.update D_FS z₀ d₀)) ∨
       (∀ d₀ : Option Chal, (∀ c ∈ F, d₀ ≠ some c) →
          bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
              (D_MT, Function.update D_FS z₀ d₀))) := by
  classical
  by_cases hbase : bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
      (D_MT, Function.update D_FS z₀ none)
  · exact ⟨∅, by simpa using mul_nonneg hε0 (Nat.cast_nonneg (Fintype.card Chal)),
      Or.inr fun d₀ _ => hbase.imp_right fun ⟨z, c, hD, hat⟩ => ⟨z, c, by grind, hat⟩⟩
  · refine ⟨univ.filter (bcsBadFSAtWith r extractTable toBits fsDecode doomed goodStep D_MT z₀),
      ?_, Or.inl fun d₀ hav hbad => hbad.elim (fun h => hbase (Or.inl h)) fun ⟨z, c, hD, hat⟩ =>
        if hzz : z = z₀ then hav c (mem_filter.mpr ⟨mem_univ _, hzz ▸ hat⟩) (by grind)
        else hbase (Or.inr ⟨z, c, by grind, hat⟩)⟩
    rcases hdec : fsDecode z₀ with ⟨x, rts, prevChals⟩
    by_cases hdom : doomed x ((rts.dropLast.zip prevChals).mapIdx fun i (rt, c') =>
        (extractTable i (dbToTrace toBits D_MT) rt, c'))
    · exact (Nat.cast_le.mpr (card_le_card fun c hc => by
          have h := (mem_filter.mp hc).2
          unfold bcsBadFSAtWith at h
          rw [hdec] at h
          exact mem_filter.mpr ⟨mem_univ _, h.2.2.2.2⟩)).trans
        (hε x _ (extractTable (rts.length - 1) (dbToTrace toBits D_MT) (rts.getLastD [])) hdom)
    · rw [filter_eq_empty_iff.mpr fun c _ h => by
          unfold bcsBadFSAtWith at h
          rw [hdec] at h
          exact hdom h.2.2.2.1, card_empty, Nat.cast_zero]
      positivity

/-- Global two-channel compressed-oracle stability bound for any bad event `Bad` equivalent to
`bcsBadDBWith` for a per-round table extractor `extractTable` that is invariant under single-slot
Merkle-database updates avoiding the target root and existing trace children. -/
theorem norm_projTwoDB_bcsBadDBWith_le [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal]
    {W : Type*} [Fintype W] (R_FS : QromRange Chal)
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    [∀ x pref π, DecidablePred (goodStep x pref π)]
    (hextract : ∀ (i : ℕ) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT) (y₀ : BitString σ)
      (rt : List Bool), List.ofFn y₀ ≠ rt →
      (∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
        List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) →
      extractTable i (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rt =
        extractTable i (dbToTrace toBits (Function.update D_MT q₀ none)) rt)
    {Bad : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal → Prop} [DecidablePred Bad]
    (hBad : ∀ Ds, Bad Ds ↔ bcsBadDBWith r extractTable toBits fsDecode doomed goodStep Ds)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (k : ℕ) :
    ‖projTwoDB Bad (compTwoRun A k)‖ ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) * ‖A.init‖ := by
  simpa only [show (Fintype.card (BitString σ) : ℝ) = (2 : ℝ) ^ σ by
        rw [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat],
      show 6 * (ε * (Fintype.card Chal : ℝ)) / (Fintype.card Chal : ℝ) = 6 * ε by
        field_simp [(Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card Chal).ne']] using
    norm_projTwoDB_compTwoRun_le (bitStringQromRange σ) R_FS Bad
      (fun h => by rcases (hBad _).mp h with ⟨_, _, _, hD, _, _⟩ | ⟨_, _, hD, _⟩ <;> cases hD)
      A k (3 * (schedCountChan1 A.sched k : ℝ) + (r : ℝ) * (schedCountChan2 A.sched k : ℝ))
      (ε * (Fintype.card Chal : ℝ))
      (fun q₀ D_MT D_FS h1 h2 => exists_stable_of_iff (fun d₀ => hBad _)
        (bcsBadDBWith_stable_MT extractTable toBits fsDecode doomed goodStep hextract _ _ q₀ D_MT
          D_FS h1 h2))
      (fun z₀ D_MT D_FS _ _ => exists_stable_of_iff (fun d₀ => hBad _)
        (bcsBadDBWith_stable_FS extractTable toBits fsDecode doomed goodStep hε0 hε z₀ D_MT D_FS))

omit [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS] in
private theorem bcsBadDB_iff_bcsBadDBWith (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) :
    bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep Ds ↔
      bcsBadDBWith r (fun _ tr rt => bcsExtractTable decSym defaultSym tr d rt)
        toBits fsDecode doomed goodStep Ds := by
  refine or_congr_right (exists_congr fun z => exists_congr fun c => and_congr_right fun _ => ?_)
  unfold bcsBadFSAt bcsBadFSAtWith bcsExtractTranscript
  rcases fsDecode z with ⟨x, rts, prevChals⟩
  dsimp only
  have hmap : (rts.dropLast.zip prevChals).mapIdx
        (fun _ (rt, c') => (bcsExtractTable decSym defaultSym (dbToTrace toBits Ds.1) d rt, c')) =
      (rts.dropLast.zip prevChals).map
        (fun (rt, c') => (bcsExtractTable decSym defaultSym (dbToTrace toBits Ds.1) d rt, c')) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [hmap]

omit [DecidableEq ι_FS] in
/-- **Merkle-channel stability of `bcsBadDB`**: reusing
`Cslib.Crypto.Protocols.BCS.bcsForbiddenDigests`, on any database pair `(D_MT, D_FS)` with
`|dom(D_MT)| ≤ t_MT` and `|dom(D_FS)| ≤ t_FS`, there exists a forbidden digest set
`F : Finset (BitString σ)` of size `≤ 3 * t_MT + r * t_FS` outside which updating slot `q₀`
preserves `bcsBadDB`. -/
theorem bcsBadDB_stable_MT (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (t_MT t_FS : ℕ) (q₀ : ι_MT) (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal)
    (h1 : (dbSupport D_MT).card ≤ t_MT) (h2 : (dbSupport D_FS).card ≤ t_FS) :
    ∃ F : Finset (BitString σ), (F.card : ℝ) ≤ 3 * (t_MT : ℝ) + (r : ℝ) * (t_FS : ℝ) ∧
      ((∀ d₀ : Option (BitString σ), (∀ y ∈ F, d₀ ≠ some y) →
          ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep
              (Function.update D_MT q₀ d₀, D_FS)) ∨
       (∀ d₀ : Option (BitString σ), (∀ y ∈ F, d₀ ≠ some y) →
          bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep
              (Function.update D_MT q₀ d₀, D_FS))) :=
  exists_stable_of_iff
    (fun _ => bcsBadDB_iff_bcsBadDBWith decSym defaultSym toBits fsDecode doomed goodStep _)
    (bcsBadDBWith_stable_MT (fun _ tr rt => bcsExtractTable decSym defaultSym tr d rt) toBits
      fsDecode doomed goodStep (fun _ => bcsExtractTable_update_eq_of_avoid decSym defaultSym
        toBits) t_MT t_FS q₀ D_MT D_FS h1 h2)

open Classical in
omit [DecidableEq ι_MT] [Fintype ι_FS] in
/-- **Fiat–Shamir-channel stability of `bcsBadDB`**: if every doomed prefix escapes under `goodStep`
with probability at most `ε` (`|bad challenges| ≤ ε * |Chal|`), then `bcsBadDB` is stable on the
Fiat–Shamir channel with forbidden-set budget `ε * |Chal|`. -/
theorem bcsBadDB_stable_FS [Fintype Chal] (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (z₀ : ι_FS) (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal) :
    ∃ F : Finset Chal, (F.card : ℝ) ≤ ε * (Fintype.card Chal : ℝ) ∧
      ((∀ d₀ : Option Chal, (∀ c ∈ F, d₀ ≠ some c) →
          ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep
              (D_MT, Function.update D_FS z₀ d₀)) ∨
       (∀ d₀ : Option Chal, (∀ c ∈ F, d₀ ≠ some c) →
          bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep
              (D_MT, Function.update D_FS z₀ d₀))) :=
  exists_stable_of_iff
    (fun _ => bcsBadDB_iff_bcsBadDBWith decSym defaultSym toBits fsDecode doomed goodStep _)
    (bcsBadDBWith_stable_FS (fun _ tr rt => bcsExtractTable decSym defaultSym tr d rt) toBits
      fsDecode doomed goodStep hε0 hε z₀ D_MT D_FS)

open Classical in
/-- **Global Compressed-Oracle Stability Bound for `bcsBadDB`**: after `k` interleaved queries with
`Q_MT = schedCountChan1 A.sched k` and `Q_FS = schedCountChan2 A.sched k`,
`‖projTwoDB bcsBadDB (compTwoRun A k)‖` is at most
`(Q_MT * √(6 * (3 * Q_MT + r * Q_FS) / 2^σ) + Q_FS * √(6 * ε)) * ‖A.init‖`. -/
theorem norm_projTwoDB_bcsBadDB_le [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal]
    {W : Type*} [Fintype W] (R_FS : QromRange Chal)
    (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (k : ℕ) :
    ‖projTwoDB (bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep)
        (compTwoRun A k)‖ ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) * ‖A.init‖ :=
  norm_projTwoDB_bcsBadDBWith_le (r := r) R_FS
    (fun _ tr rt => bcsExtractTable decSym defaultSym tr d rt) toBits fsDecode doomed goodStep
    (fun _ => bcsExtractTable_update_eq_of_avoid decSym defaultSym toBits)
    (bcsBadDB_iff_bcsBadDBWith decSym defaultSym toBits fsDecode doomed goodStep) hε0 hε A k

end BcsBadDB

end Cslib.Crypto.QROM
