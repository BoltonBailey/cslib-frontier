/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Level-3 DFS Subtree Lookup Environment and `O(1)` Probe Program

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.6,
`arXiv:2310.20536v1`). Defines the level-3 DFS runtime environment (`DfsEnv`), subtree snapshot
matching invariant (`Sub3SubtreeMatches`), lookup-table representation (`DfsLookupTabRep`), and the
`O(1)` subtree probe routine (`dfsProbeGenProg`) reading only the three level-descriptor fields
needed on a hit (`cost ≤ 10`, empty modifies-set).

`DfsEnv`, `DfsProbeArgs`, `DfsProbeResult`, `DfsProbeReady`, `DfsProbePre`, `Sub3SubtreeMatches`,
`DfsLookupEntrySpec`, `DfsLookupTabRep`, and the `Memory.FramedTriple` / `Realizes .exact`
certificates are original formalization infrastructure over `DfsLevelDesc` and `InnerStorageTable`.

## Main definitions

* `DfsEnv`, `encDfsEnv`: `23`-word DFS runtime environment and faithful register encoding.
* `mkCanonicalDfsEnv`: canonical `DfsEnv` record for a schedule `TreeSchedule`.
* `Sub3SubtreeMatches`: invariant asserting that a `< 2 ^ sub3TotalBits`-bit word encodes the seeds,
  inner storage metadata, and leaf domain subsets of a level-3 subtree.
* `DfsLookupEntrySpec`, `DfsLookupTabRep`: entry-level and table-wide representation invariants for
  the precomputed level-3 DFS lookup table.
* `DfsProbeArgs`, `encDfsProbeArgs`, `DfsProbeResult`, `encDfsProbeResult`: `26`-word probe input
  and `4`-word probe output records with faithful register encodings.
* `dfsProbeGenProg`, `DfsProbeReady`, `DfsProbePre`: parameter-free `O(1)` level-3 subtree probe
  program and its structured safety domain.

## Main results

* `sub3SubtreeMatches_of_slice`: constructs `Sub3SubtreeMatches` from single-slice agreement via
  `extractNodeSeed_congr_of_slice` and `InnerTableMetaRep.congr`.
* `DfsLookupTabRep.congr`: bitstream slice congruence for `DfsLookupTabRep`.
* `realizes_dfsProbeGen`: uniform `Realizes .exact` certificate for `dfsProbeGenProg`.
* `dfsProbe_clientResult_of_ready`, `dfsProbe_clientResult_of_pre`: `DfsProbeReady` and
  `DfsProbePre`-level `clientResult` / bounds specifications for `dfsProbeGenProg`.
* `dfsProbe_framedTriple`: `Memory.FramedTriple` specification (`cost ≤ 10`, frame `∅`) establishing
  miss/hit-level correctness for `dfsProbeGenProg` (under `WellFormedPadded`, any hit level
  recovers `d x` via `nodeQuery_match_eq_of_mem_nodeDom`, and uniquely equals `storeLvl x` for
  active keys via `storeLvl_eq_of_mem_nodeDom`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc

/-! ## Section 1: Runtime `DfsEnv` and `Sub3SubtreeMatches` -/

/-- `23`-word runtime environment bundling shared evaluation scalars, level-descriptor table layout,
level-3 subtree slice layout, DFS lookup table geometry, and leaf subset-ranking parameters. -/
structure DfsEnv where
  /-- Shared machine-word and Four-Russians scalar bundle. -/
  sc : SharedEvalScalars
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  /-- Base bit offset of the `LevelDesc` table in `streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width per field of each `LevelDesc` record. -/
  descFieldBits : ℕ
  /-- Cumulative branching bits up to level `3`. -/
  cumBranchBits3 : ℕ
  /-- Level-3 compressed ID bit width `idBits 3`. -/
  idBits3 : ℕ
  /-- Base bit offset of the packed level-3 subtree array in `streamBase`. -/
  sub3BaseOff : ℕ
  /-- Total bit width of a single level-3 subtree slice. -/
  sub3TotalBits : ℕ
  /-- Base bit offset of scratch storage used while building level-3 subtrees. -/
  dfsScratchOff : ℕ
  /-- Base bit offset of the precomputed level-3 DFS lookup table. -/
  dfsTabOff : ℕ
  /-- Bit width of the hit-level tag inside each DFS table entry. -/
  tagBits : ℕ
  /-- Total bit width of each DFS table entry (`tagBits + idBits3`). -/
  dfsEntryBits : ℕ
  /-- Bit width of ranked leaf domain subsets. -/
  leafSubBits : ℕ
  /-- Binomial coefficient `(2 ^ idBits depth).choose (nLow depth)`. -/
  leafChooseUn : ℕ
  /-- Leaf ID universe `2 ^ idBits depth`. -/
  leafU : ℕ
  /-- Base bit offset of the auxiliary leaf subset-lookup table. -/
  leafSubTabOff : ℕ
  /-- Entry bit width of the auxiliary leaf subset-lookup table. -/
  leafSubEntryBits : ℕ
  deriving DecidableEq

/-- Faithful `23`-word register encoding of `DfsEnv`. -/
word_enc_structure encDfsEnv : DfsEnv where
  sc : encSharedEvalScalars, depth : wordWords, descBaseOff : wordWords,
  descFieldBits : wordWords, cumBranchBits3 : wordWords, idBits3 : wordWords,
  sub3BaseOff : wordWords, sub3TotalBits : wordWords, dfsScratchOff : wordWords,
  dfsTabOff : wordWords, tagBits : wordWords, dfsEntryBits : wordWords,
  leafSubBits : wordWords, leafChooseUn : wordWords, leafU : wordWords,
  leafSubTabOff : wordWords, leafSubEntryBits : wordWords

instance : WordEncoding DfsEnv := ⟨23, encDfsEnv⟩

/-- Canonical `DfsEnv` for schedule `P`. -/
@[expose] def mkCanonicalDfsEnv (P : TreeSchedule)
    (w streamBase clmulBase scratchBase n_clmul
      descBaseOff descFieldBits sub3BaseOff dfsScratchOff dfsTabOff
      leafSubBits leafSubTabOff leafSubEntryBits : ℕ) : DfsEnv :=
  let tagB := Nat.clog 2 (P.cap + P.depth + 2)
  let uLeaf := 2 ^ P.idBits P.depth
  let nLeaf := P.nLow P.depth
  { sc := mkCanonicalScalars P w streamBase clmulBase scratchBase n_clmul
    depth := P.depth
    descBaseOff := descBaseOff
    descFieldBits := descFieldBits
    cumBranchBits3 := P.cumBranchBits 3
    idBits3 := P.idBits 3
    sub3BaseOff := sub3BaseOff
    sub3TotalBits := sub3TotalBits P leafSubBits
    dfsScratchOff := dfsScratchOff
    dfsTabOff := dfsTabOff
    tagBits := tagB
    dfsEntryBits := tagB + P.idBits 3
    leafSubBits := leafSubBits
    leafChooseUn := uLeaf.choose nLeaf
    leafU := uLeaf
    leafSubTabOff := leafSubTabOff
    leafSubEntryBits := leafSubEntryBits }

/-- Level-`j` subtree node index `(u₃ <<< cumBranchFrom P 3 j) + v_rel` lies in
`Fin (P.numNodes j)`. -/
theorem sub3_u_val_lt (P : TreeSchedule) {j : ℕ} (h3j : 3 ≤ j)
    (u₃ : Fin (P.numNodes 3)) {v_rel : ℕ} (hv_rel : v_rel < 2 ^ cumBranchFrom P 3 j) :
    (u₃.val <<< cumBranchFrom P 3 j) + v_rel < P.numNodes j :=
  Nat.shiftLeft_eq _ _ ▸ (Nat.add_lt_add_left hv_rel _).trans_le (subtreeBase_add_count_le P h3j u₃)

/-- Relation asserting that the `< 2 ^ sub3TotalBits`-bit integer `M` matches the seeds, inner
storage-table metadata, and leaf domain subsets of `(st, u₃)` across all `3 ≤ j ≤ depth`. -/
@[expose] def Sub3SubtreeMatches (P : TreeSchedule)
    (n_clmul w streamBase leafSubBits : ℕ)
    (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (M : ℕ) : Prop :=
  M < 2 ^ sub3TotalBits P leafSubBits ∧
  ∀ (off₀ : ℕ) (mem : ℕ → ℕ),
    readBitsAt streamBase off₀ (sub3TotalBits P leafSubBits) w mem = M →
    ∀ (j : ℕ) (h3j : 3 ≤ j) (hjd : j ≤ P.depth) (v_rel : ℕ)
      (hv_rel : v_rel < 2 ^ cumBranchFrom P 3 j),
      let u_j : Fin (P.numNodes j) :=
        ⟨(u₃.val <<< cumBranchFrom P 3 j) + v_rel, sub3_u_val_lt P h3j u₃ hv_rel⟩
      let nodeOff := off₀ + sub3RelOff P leafSubBits j + v_rel * sub3NodeBits P leafSubBits j
      st.seeds.seed j hjd u_j = extractNodeSeed P j streamBase nodeOff n_clmul w mem ∧
      (if hj_lt : j < P.depth then
        InnerTableMetaRep
          { w := w
            streamBase := streamBase
            idBits := P.idBits j
            cap := P.tableCap j
            quotBits := 0
            valBits := 0
            metaBitOff := nodeOff + P.nodeHashSeedBits j
            payloadBitOff := 0 }
          (st.inner j (by omega) hj_lt u_j).table.tableMeta mem
      else
        have hjeq : j = P.depth := by omega
        readBitsAt streamBase (nodeOff + P.nodeHashSeedBits j) leafSubBits w mem =
          (Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)
            ⟨(st.leaves (hjeq ▸ u_j)).dom, (st.leaves (hjeq ▸ u_j)).card_dom⟩).val)

/-- Builds `Sub3SubtreeMatches` from per-node agreement at a single slice offset `baseOff`,
transferring across arbitrary `off₀` and `mem` via `extractNodeSeed_congr_of_slice`,
`InnerTableMetaRep.congr`, and `readBitsAt_congr_of_slice`. -/
theorem sub3SubtreeMatches_of_slice {P : TreeSchedule}
    {n_clmul w streamBase leafSubBits baseOff : ℕ}
    {st : P.TreeState} {u₃ : Fin (P.numNodes 3)} {mem₀ : ℕ → ℕ}
    (hlen : sub3TotalBits P leafSubBits ≤ w)
    (hseed : ∀ (j : ℕ) (h3j : 3 ≤ j) (hjd : j ≤ P.depth) (v_rel : ℕ)
      (hv_rel : v_rel < 2 ^ cumBranchFrom P 3 j),
      let u_j : Fin (P.numNodes j) :=
        ⟨(u₃.val <<< cumBranchFrom P 3 j) + v_rel, sub3_u_val_lt P h3j u₃ hv_rel⟩
      let nodeOff := baseOff + sub3RelOff P leafSubBits j + v_rel * sub3NodeBits P leafSubBits j
      st.seeds.seed j hjd u_j = extractNodeSeed P j streamBase nodeOff n_clmul w mem₀ ∧
      (if hj_lt : j < P.depth then
        InnerTableMetaRep
          { w := w
            streamBase := streamBase
            idBits := P.idBits j
            cap := P.tableCap j
            quotBits := 0
            valBits := 0
            metaBitOff := nodeOff + P.nodeHashSeedBits j
            payloadBitOff := 0 }
          (st.inner j (by omega) hj_lt u_j).table.tableMeta mem₀
      else
        have hjeq : j = P.depth := by omega
        readBitsAt streamBase (nodeOff + P.nodeHashSeedBits j) leafSubBits w mem₀ =
          (Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)
            ⟨(st.leaves (hjeq ▸ u_j)).dom, (st.leaves (hjeq ▸ u_j)).card_dom⟩).val)) :
    Sub3SubtreeMatches P n_clmul w streamBase leafSubBits st u₃
      (readBitsAt streamBase baseOff (sub3TotalBits P leafSubBits) w mem₀) := by
  refine ⟨readBitsAt_lt _ _ _ _ _, fun off₀ mem heq j h3j hjd v_rel hv_rel => ?_⟩
  obtain ⟨hs0, hm0⟩ := hseed j h3j hjd v_rel hv_rel
  have hrel_le : sub3RelOff P leafSubBits j + v_rel * sub3NodeBits P leafSubBits j +
      sub3NodeBits P leafSubBits j ≤ sub3TotalBits P leafSubBits := by
    stride_omega [sub3RelOff_add_level_le_total P leafSubBits h3j hjd,
      numNodes_div_eq_two_pow_cumBranchFrom P h3j ▸ hv_rel]
  refine ⟨hs0.trans (by
    simpa only [Nat.add_assoc] using (extractNodeSeed_congr_of_slice hlen
      ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans hrel_le) heq).symm), ?_⟩
  split_ifs at hm0 ⊢ with hj_lt
  · let mkEnv (off : ℕ) : InnerTableEnv :=
      ⟨w, streamBase, off + sub3RelOff P leafSubBits j +
        v_rel * sub3NodeBits P leafSubBits j + P.nodeHashSeedBits j,
        0, P.tableCap j, P.idBits j, 0, 0⟩
    refine @InnerTableMetaRep.congr (mkEnv baseOff) (mkEnv off₀) _ _ _ le_rfl rfl rfl hm0 ?_
    have : P.nodeHashSeedBits j + P.tableCap j * (P.idBits j + 4) =
        sub3NodeBits P leafSubBits j := by simp only [sub3NodeBits, ite_eq_left hj_lt]
    simpa only [innerMetaBits, mkEnv, Nat.add_assoc] using
      readBitsAt_congr_of_slice hlen (by omega) heq
  · refine Eq.trans ?_ hm0
    simpa only [Nat.add_assoc] using readBitsAt_congr_of_slice hlen
      (by simp only [sub3NodeBits, ite_eq_right hj_lt] at hrel_le ⊢; omega) heq

/-! ## Section 2: Level-3 DFS lookup table representation -/

/-- Entry-level specification for a packed DFS lookup entry `entry` at `(M, id3)`. -/
@[expose] def DfsLookupEntrySpec (P : TreeSchedule) (e : DfsEnv) (n_clmul : ℕ)
    (h3 : 3 ≤ P.depth) (id3 : Fin (2 ^ P.idBits 3)) (M entry : ℕ) : Prop :=
  let tag := entry &&& (2 ^ e.tagBits - 1)
  let payload := entry >>> e.tagBits
  tag ≤ P.depth - 2 ∧
  ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (q₃ : Fin (P.quotUniv 3)),
    Sub3SubtreeMatches P n_clmul e.sc.w e.sc.streamBase e.leafSubBits st u₃ M →
    let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩
    (tag = 0 ∧
      ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjd : j ≤ P.depth),
        st.seeds.idAt j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∉
          st.nodeDom j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd (st.seeds.nodeAt j hjd x)) ∨
    (1 ≤ tag ∧
      let j₀ := tag + 2
      ∃ (hj3 : 3 ≤ j₀) (hjd : j₀ ≤ P.depth),
        let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) payload
        (st.seeds.nodeAt j₀ hjd x).val = (u₃.val <<< cumBranchFrom P 3 j₀) + c.node ∧
        (st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = c.id ∧
        (st.seeds.quotAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val =
          (q₃.val <<< cumRemFrom P 3 j₀) + c.quot ∧
        st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈
          st.nodeDom j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
            (st.seeds.nodeAt j₀ hjd x))

/-- Representation invariant for the Section 5.6 precomputed level-3 DFS lookup table at
`e.dfsTabOff` (`3 ≤ depth`). -/
@[expose] def DfsLookupTabRep (P : TreeSchedule)
    (e : DfsEnv) (n_clmul : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (h3 : 3 ≤ P.depth) (M : ℕ), M < 2 ^ e.sub3TotalBits →
    ∀ (id3 : Fin (2 ^ P.idBits 3)),
      DfsLookupEntrySpec P e n_clmul h3 id3 M
        (readBitsAt e.sc.streamBase
          (e.dfsTabOff + ((M <<< P.idBits 3) + id3.val) * e.dfsEntryBits)
          e.dfsEntryBits e.sc.w mem)

/-- Bitstream slice congruence for `DfsLookupTabRep`. -/
theorem DfsLookupTabRep.congr {P : TreeSchedule}
    {e : DfsEnv} {n_clmul : ℕ} {mem mem' : ℕ → ℕ}
    (h : DfsLookupTabRep P e n_clmul mem)
    (heq : ∀ off, e.dfsTabOff ≤ off →
      off + e.dfsEntryBits ≤
        e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits →
      readBitsAt e.sc.streamBase off e.dfsEntryBits e.sc.w mem' =
        readBitsAt e.sc.streamBase off e.dfsEntryBits e.sc.w mem) :
    DfsLookupTabRep P e n_clmul mem' := by
  intro h3 M hM id3
  have hidx_lt : (M <<< P.idBits 3) + id3.val < 2 ^ (e.sub3TotalBits + P.idBits 3) := by
    simp only [Nat.shiftLeft_eq, Nat.pow_add]; stride_omega
  exact (heq (e.dfsTabOff + ((M <<< P.idBits 3) + id3.val) * e.dfsEntryBits)
    (Nat.le_add_right _ _) (by stride_omega)).symm ▸ h h3 M hM id3

/-! ## Section 3: `O(1)` subtree probe program and specifications -/

/-- `26`-word register argument bundle `(env, u3, id3, q3)` for `dfsProbeGenProg`. -/
structure DfsProbeArgs where
  /-- DFS runtime environment. -/
  env : DfsEnv
  /-- Level-3 node index `u₃`. -/
  u3 : ℕ
  /-- Level-3 compressed ID `id₃`. -/
  id3 : ℕ
  /-- Level-3 quotient `q₃`. -/
  q3 : ℕ
  deriving DecidableEq

/-- Faithful `26`-word register encoding of `DfsProbeArgs`. -/
word_enc_structure encDfsProbeArgs : DfsProbeArgs where
  env : encDfsEnv, u3 : wordWords, id3 : wordWords, q3 : wordWords

instance : WordEncoding DfsProbeArgs := ⟨26, encDfsProbeArgs⟩

/-- `4`-word output bundle `(level, node, id, quot)` returned by `dfsProbeGenProg` (`level = 0` on
miss; otherwise `3 ≤ level ≤ depth` and the hit-level coordinates at `level`). -/
structure DfsProbeResult where
  /-- Hit level `j₀` (`0` on subtree miss). -/
  level : ℕ
  /-- Node index at `level`. -/
  node : ℕ
  /-- Compressed ID at `level`. -/
  id : ℕ
  /-- Quotient at `level`. -/
  quot : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `DfsProbeResult`. -/
word_enc_structure encDfsProbeResult : DfsProbeResult where
  level : wordWords, node : wordWords, id : wordWords, quot : wordWords

instance : WordEncoding DfsProbeResult := ⟨4, encDfsProbeResult⟩

private structure DfsProbeHitArgs where
  env : DfsEnv
  u3 : ℕ
  q3 : ℕ
  entry : ℕ
  tag : ℕ
  deriving DecidableEq

private word_enc_structure encDfsProbeHitArgs : DfsProbeHitArgs where
  env : encDfsEnv, u3 : wordWords, q3 : wordWords, entry : wordWords, tag : wordWords

private instance : WordEncoding DfsProbeHitArgs := ⟨27, encDfsProbeHitArgs⟩

private def dfsProbeHitProg (h : DfsProbeHitArgs) : Memory.Prog DfsProbeResult := do
  let e := h.env
  let j0 := h.tag + 2
  let payload := h.entry >>> e.tagBits
  let off0 := e.descBaseOff + j0 * (24 * e.descFieldBits)
  let cbJ ← readBitsAtGenProg ⟨e.sc.streamBase, off0, e.descFieldBits, e.sc.w⟩
  let idBitsJ ← readBitsAtGenProg
    ⟨e.sc.streamBase, off0 + 4 * e.descFieldBits, e.descFieldBits, e.sc.w⟩
  let cumRem3J ← readBitsAtGenProg
    ⟨e.sc.streamBase, off0 + 6 * e.descFieldBits, e.descFieldBits, e.sc.w⟩
  let cb3 := cbJ - e.cumBranchBits3
  let vRel := payload &&& ((1 <<< cb3) - 1)
  let rest := payload >>> cb3
  let idJ := rest &&& ((1 <<< idBitsJ) - 1)
  let rqJ := rest >>> idBitsJ
  let uJ := (h.u3 <<< cb3) + vRel
  let qJ := (h.q3 <<< cumRem3J) + rqJ
  pure ⟨j0, uJ, idJ, qJ⟩

/-- Constant-time (`cost ≤ 10`) `Memory.Prog` level-3 subtree probe mapping
`(env, u3, id3, q3)` to `(level, node, id, quot)` (`level = 0` on miss, `3 ≤ level ≤ depth` on
hit). -/
def dfsProbeGenProg (a : DfsProbeArgs) : Memory.Prog DfsProbeResult := do
  let e := a.env
  let mOff := e.sub3BaseOff + a.u3 * e.sub3TotalBits
  let M ← readBitsAtGenProg ⟨e.sc.streamBase, mOff, e.sub3TotalBits, e.sc.w⟩
  let idx := (M <<< e.idBits3) + a.id3
  let entry ← readBitsAtGenProg
    ⟨e.sc.streamBase, e.dfsTabOff + idx * e.dfsEntryBits, e.dfsEntryBits, e.sc.w⟩
  let tag := entry &&& ((1 <<< e.tagBits) - 1)
  if tag = 0 then
    pure ⟨0, 0, 0, 0⟩
  else
    dfsProbeHitProg ⟨e, a.u3, a.q3, entry, tag⟩

/-- Structural readiness bundle for `dfsProbeGenProg` at schedule `P`, descriptor layout `lo`,
machine state `s`, and word width `w`. -/
structure DfsProbeReady (P : TreeSchedule) (lo : LayoutOffsets)
    (e : DfsEnv) (w totalBits n_clmul : ℕ) (s : Memory.State) : Prop where
  /-- Environment word width agrees with `w`. -/
  w_eq : e.sc.w = w
  /-- Level-3 DFS table applies when `3 ≤ P.depth`. -/
  depth_ge : 3 ≤ P.depth
  /-- Environment `cumBranchBits3` matches `P.cumBranchBits 3`. -/
  cumBranch3_eq : e.cumBranchBits3 = P.cumBranchBits 3
  /-- Environment `idBits3` matches `P.idBits 3`. -/
  idBits3_eq : e.idBits3 = P.idBits 3
  /-- Environment `sub3TotalBits` matches `sub3TotalBits P lo.leafSubBits`. -/
  sub3Total_eq : e.sub3TotalBits = sub3TotalBits P lo.leafSubBits
  /-- Environment `leafSubBits` matches `lo.leafSubBits`. -/
  leafSubBits_eq : e.leafSubBits = lo.leafSubBits
  /-- Entry width splits into `tagBits + P.idBits 3`. -/
  dfsEntry_eq : e.dfsEntryBits = e.tagBits + P.idBits 3
  /-- Tag field width is positive. -/
  tagBits_pos : 0 < e.tagBits
  /-- Mask shift `1 <<< e.tagBits` fits below `2 ^ w`. -/
  tagBits_lt : e.tagBits < w
  /-- Entry width fits in one machine word. -/
  dfsEntry_le_w : e.dfsEntryBits ≤ w
  /-- Descriptor field width fits in one machine word. -/
  descField_le_w : e.descFieldBits ≤ w
  /-- Leaf quotient universe fits in one machine word. -/
  quotUniv_fit : Fits w (P.quotUniv P.depth)
  /-- Level-descriptor table lies within `[0, totalBits)`. -/
  desc_bound : e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) ≤ totalBits
  /-- Level-descriptor table end bit offset fits in one machine word. -/
  desc_fit : Fits w (e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits))
  /-- Level-3 subtree table lies within `[0, totalBits)`. -/
  sub3_bound : e.sub3BaseOff + P.numNodes 3 * e.sub3TotalBits ≤ totalBits
  /-- Level-3 subtree table end bit offset fits in one machine word. -/
  sub3_fit : Fits w (e.sub3BaseOff + P.numNodes 3 * e.sub3TotalBits)
  /-- DFS lookup table lies within `[0, totalBits)`. -/
  dfsTab_bound : e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ totalBits
  /-- DFS lookup table end bit offset fits in one machine word. -/
  dfsTab_fit : Fits w (e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits)
  /-- Packed stream lies strictly below `s.frontier`. -/
  frontier_le : e.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier
  /-- Descriptor table holds canonical `mkCanonicalLevelDesc` records. -/
  descTableRep :
    LevelDescTableRep P lo e.sc.streamBase e.descBaseOff e.descFieldBits w n_clmul s.mem

/-- Safety precondition for `dfsProbeGenProg`. -/
@[expose] def DfsProbePre (w : ℕ) (a : DfsProbeArgs) (s : Memory.State) : Prop :=
  ∃ totalBits P lo n_clmul,
    DfsProbeReady P lo a.env w totalBits n_clmul s ∧
    a.u3 < P.numNodes 3 ∧ a.id3 < 2 ^ P.idBits 3 ∧ a.q3 < P.quotUniv 3 ∧
    (readBitsAt a.env.sc.streamBase
      (a.env.dfsTabOff +
        ((readBitsAt a.env.sc.streamBase (a.env.sub3BaseOff + a.u3 * a.env.sub3TotalBits)
            a.env.sub3TotalBits w s.mem <<< P.idBits 3) + a.id3) * a.env.dfsEntryBits)
      a.env.dfsEntryBits w s.mem &&& (2 ^ a.env.tagBits - 1)) ≤ P.depth - 2

private theorem quotUniv_mul_cumRemFrom (P : TreeSchedule) {ℓ₀ j : ℕ}
    (h1 : 1 ≤ ℓ₀) (hle : ℓ₀ ≤ j) :
    P.quotUniv j = P.quotUniv ℓ₀ * 2 ^ cumRemFrom P ℓ₀ j := by
  induction j, hle using Nat.le_induction with
  | base => simp [cumRemFrom]
  | succ m hm ih =>
    rw [P.quotUniv_succ_of_pos (by omega), ih, cumRemFrom_succ P hm, Nat.pow_add, mul_assoc]

private theorem levelDesc_probeFields_eq {P : TreeSchedule} {lo : LayoutOffsets}
    {streamBase descBaseOff fb w n_clmul j : ℕ} {mem : ℕ → ℕ}
    (hrep : LevelDescTableRep P lo streamBase descBaseOff fb w n_clmul mem)
    (h3 : 3 ≤ j) (hjd : j ≤ P.depth) :
    let off0 := descBaseOff + j * (24 * fb)
    readBitsAt streamBase off0 fb w mem = P.cumBranchBits j ∧
    readBitsAt streamBase (off0 + 4 * fb) fb w mem = P.idBits j ∧
    readBitsAt streamBase (off0 + 6 * fb) fb w mem = cumRemFrom P 3 j :=
  ⟨by simpa only [readLevelDescPure, mkCanonicalLevelDesc, Nat.zero_mul, Nat.add_zero] using
      congrArg LevelDesc.cumBranchBits (hrep j hjd),
    by simpa only [readLevelDescPure, mkCanonicalLevelDesc, ite_eq_left (by omega : 1 ≤ j)] using
      congrArg LevelDesc.idBits (hrep j hjd),
    by simpa only [readLevelDescPure, mkCanonicalLevelDesc, ite_eq_left h3] using
      congrArg LevelDesc.cumRemFrom3 (hrep j hjd)⟩

private theorem DfsProbeReady.idxBits_lt_w {P : TreeSchedule} {lo : LayoutOffsets}
    {e : DfsEnv} {w totalBits n_clmul : ℕ} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s) :
    e.sub3TotalBits + P.idBits 3 < w :=
  (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp <|
    (Nat.le_mul_of_pos_right _ (by grind [hr.dfsEntry_eq, hr.tagBits_pos])).trans_lt
      ((Nat.le_add_left _ _).trans_lt hr.dfsTab_fit)

private theorem DfsProbeReady.numNodes_fit {P : TreeSchedule} {lo : LayoutOffsets}
    {e : DfsEnv} {w totalBits n_clmul : ℕ} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s) :
    Fits w (P.numNodes P.depth) := by
  have hnd_pos : 0 < sub3NodeBits P lo.leafSubBits P.depth := by
    simp only [sub3NodeBits, TreeSchedule.nodeHashSeedBits, Nat.lt_irrefl, ↓reduceIte, Nat.zero_add,
      ite_eq_right (by grind [hr.depth_ge] : P.depth ≠ 0),
      FeistelPerm.idCompressorSeedBits_eq, Cslib.Probability.trinomialDeg]
    exact Nat.add_pos_left
      (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))) _
  have hmul := Nat.mul_le_mul_left (P.numNodes 3) ((Nat.le_mul_of_pos_right _ hnd_pos).trans
    ((Nat.le_add_left _ _).trans (hr.sub3Total_eq ▸
      sub3RelOff_add_level_le_total P lo.leafSubBits hr.depth_ge le_rfl)))
  rw [numNodes_div_eq_two_pow_cumBranchFrom P hr.depth_ge,
    ← numNodes_eq_mul_two_pow_cumBranchFrom P hr.depth_ge] at hmul
  exact hmul.trans_lt ((Nat.le_add_left _ _).trans_lt hr.sub3_fit)

private theorem dfsProbe_index_bounds {P : TreeSchedule} {lo : LayoutOffsets}
    {e : DfsEnv} {w totalBits n_clmul : ℕ} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s)
    {u3 id3 : ℕ} (hu3 : u3 < P.numNodes 3) (hid3 : id3 < 2 ^ P.idBits 3) :
    let M := readBitsAt e.sc.streamBase (e.sub3BaseOff + u3 * e.sub3TotalBits)
      e.sub3TotalBits w s.mem
    let idx := (M <<< P.idBits 3) + id3
    0 < e.sub3TotalBits ∧
    e.sub3TotalBits ≤ w ∧
    e.sub3BaseOff + u3 * e.sub3TotalBits + e.sub3TotalBits ≤ totalBits ∧
    e.sub3BaseOff + u3 * e.sub3TotalBits + e.sub3TotalBits < 2 ^ w ∧
    M < 2 ^ e.sub3TotalBits ∧
    (M <<< P.idBits 3) < 2 ^ w ∧
    idx < 2 ^ (e.sub3TotalBits + P.idBits 3) ∧
    idx < 2 ^ w ∧
    0 < e.dfsEntryBits ∧
    e.dfsTabOff + idx * e.dfsEntryBits + e.dfsEntryBits ≤ totalBits ∧
    e.dfsTabOff + idx * e.dfsEntryBits + e.dfsEntryBits < 2 ^ w := by
  set M := readBitsAt e.sc.streamBase (e.sub3BaseOff + u3 * e.sub3TotalBits)
    e.sub3TotalBits w s.mem
  have hM_lt : M < 2 ^ e.sub3TotalBits := readBitsAt_lt _ _ _ _ _
  have hpow_le := Nat.pow_le_pow_right Nat.two_pos hr.idxBits_lt_w.le
  have hidx_lt : (M <<< P.idBits 3) + id3 < 2 ^ (e.sub3TotalBits + P.idBits 3) := by
    simp only [Nat.shiftLeft_eq, Nat.pow_add]; stride_omega
  refine ⟨hr.sub3Total_eq ▸ sub3TotalBits_pos P lo.leafSubBits hr.depth_ge,
    by grind [hr.idxBits_lt_w], ?_, ?_, hM_lt, by omega, hidx_lt, by omega,
    by grind [hr.dfsEntry_eq, hr.tagBits_pos], ?_, ?_⟩ <;>
    stride_omega [hr.sub3_bound, hr.sub3_fit, hr.dfsTab_bound, hr.dfsTab_fit]

private def DfsProbeHitPre (w : ℕ) (h : DfsProbeHitArgs) (s : Memory.State) : Prop :=
  ∃ totalBits P lo n_clmul,
    DfsProbeReady P lo h.env w totalBits n_clmul s ∧
    h.u3 < P.numNodes 3 ∧ h.q3 < P.quotUniv 3 ∧
    1 ≤ h.tag ∧ h.tag ≤ P.depth - 2 ∧ h.entry < 2 ^ h.env.dfsEntryBits

private theorem dfsProbe_hit_step_bounds {P : TreeSchedule} {lo : LayoutOffsets}
    {e : DfsEnv} {w totalBits n_clmul : ℕ} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s)
    {u3 q3 entry tag : ℕ} (hu3 : u3 < P.numNodes 3) (hq3 : q3 < P.quotUniv 3)
    (ht1 : 1 ≤ tag) (htle : tag ≤ P.depth - 2) (hent_lt : entry < 2 ^ e.dfsEntryBits) :
    let j0 := tag + 2
    let payload := entry >>> e.tagBits
    let cb3 := cumBranchFrom P 3 j0
    let vRel := payload &&& (2 ^ cb3 - 1)
    let rqJ := (payload >>> cb3) >>> P.idBits j0
    3 ≤ j0 ∧ j0 ≤ P.depth ∧ e.cumBranchBits3 ≤ P.cumBranchBits j0 ∧
    cb3 < w ∧ P.idBits j0 < w ∧ cumRemFrom P 3 j0 < w ∧
    (u3 <<< cb3) + vRel < P.numNodes j0 ∧
    (q3 <<< cumRemFrom P 3 j0) + rqJ < P.quotUniv j0 := by
  have htele := telescoping_coord_bits P (by decide : 1 ≤ 3) (by omega)
    (by grind [hr.depth_ge] : tag + 2 ≤ P.depth)
  refine ⟨by omega, by grind [hr.depth_ge], hr.cumBranch3_eq ▸ P.cumBranchBits_mono (by omega),
    by grind [hr.idxBits_lt_w], by grind [hr.idxBits_lt_w], by grind [hr.idxBits_lt_w],
    sub3_u_val_lt P (by omega) ⟨u3, hu3⟩
      (Nat.and_two_pow_sub_one_eq_mod _ _ ▸ Nat.mod_lt _ (Nat.two_pow_pos _)), ?_⟩
  have hrq_lt : ((entry >>> e.tagBits) >>> cumBranchFrom P 3 (tag + 2)) >>> P.idBits (tag + 2) <
      2 ^ cumRemFrom P 3 (tag + 2) := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact Nat.div_lt_of_lt_mul (by
      rwa [← Nat.pow_add, add_assoc e.tagBits, add_assoc e.tagBits, htele, ← hr.dfsEntry_eq])
  rw [Nat.shiftLeft_eq, quotUniv_mul_cumRemFrom P (by decide : 1 ≤ 3) (by omega)]
  exact (Nat.add_lt_add_left hrq_lt _).trans_le
    ((Nat.succ_mul q3 _).symm ▸ Nat.mul_le_mul_right _ hq3)

private theorem realizes_dfsProbeHit :
    Realizes .exact dfsProbeHitProg WordEncoding.encode WordEncoding.encode
      DfsProbeHitPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals (
    obtain ⟨totalBits, P, lo, n_clmul, hr, hu3, hq3, ht1, htle, hent_lt⟩ := h
    obtain ⟨hj0_ge, hj0_le, hcb_mono, hcb3_w, hidJ_w, hcr3_w, huJ_lt, hqJ_lt⟩ :=
      dfsProbe_hit_step_bounds hr hu3 hq3 ht1 htle hent_lt
    have hnum_fit : P.numNodes (d.tag + 2) < 2 ^ w :=
      (Nat.pow_le_pow_right Nat.two_pos (P.cumBranchBits_mono hj0_le)).trans_lt hr.numNodes_fit
    have hquot_fit : P.quotUniv (d.tag + 2) < 2 ^ w := (quotUniv_mul_cumRemFrom P (by omega)
      hj0_le ▸ Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt hr.quotUniv_fit
    obtain ⟨hcbJ, hidBitsJ, hcumRem3J⟩ := levelDesc_probeFields_eq hr.descTableRep hj0_ge hj0_le
    simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg, BitAccessPre,
      cumBranchFrom, hr.w_eq, hcbJ, hidBitsJ, hcumRem3J, hr.cumBranch3_eq,
      Nat.shiftLeft_eq (a := 1), one_mul, Nat.and_two_pow_sub_one_eq_mod] at *)
  all_goals first
    | wram_omega [hr.desc_fit, hr.desc_bound, hr.descTableRep.fieldBits_pos, hr.dfsEntry_le_w]
    | stride_omega [hr.desc_fit, hr.desc_bound, hr.descTableRep.fieldBits_pos]
    | exact ⟨totalBits, trivial, hr.tagBits_pos.trans hr.tagBits_lt, hr.descField_le_w,
        by stride_omega [hr.desc_bound, hr.descTableRep.fieldBits_pos], hr.frontier_le⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `dfsProbeGenProg`. -/
theorem realizes_dfsProbeGen :
    Realizes .exact dfsProbeGenProg WordEncoding.encode WordEncoding.encode
      DfsProbePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_dfsProbeHit]
  all_goals (
    obtain ⟨totalBits, P, lo, n_clmul, hr, hu3, hid3, hq3, htag_le⟩ := h
    obtain ⟨hsub3_pos, hsub3_w, hm_bd, hm_fit, hM_lt, hM_sh_w, hidx_lt, hidx_w,
      hent_pos, htab_bd, htab_fit⟩ := dfsProbe_index_bounds hr hu3 hid3
    try simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg, BitAccessPre,
      hr.w_eq, hr.idBits3_eq, Nat.shiftLeft_eq (a := 1), one_mul] at *)
  all_goals first
    | wram_omega [hr.tagBits_lt, hr.dfsEntry_le_w]
    | exact ⟨totalBits, trivial, hr.tagBits_pos.trans hr.tagBits_lt,
        by grind [hr.dfsEntry_le_w], by omega, hr.frontier_le⟩
    | exact ⟨totalBits, P, lo, n_clmul, hr, hu3, hq3, Nat.pos_of_ne_zero hc,
        htag_le, readBitsAt_lt _ _ _ _ _⟩

/-- Unconditional state-preservation for `dfsProbeGenProg`. -/
theorem clientState_dfsProbeGenProg (a : DfsProbeArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (dfsProbeGenProg a) = s := by
  simp only [dfsProbeGenProg, StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  split_ifs <;> first
    | exact StateTransitionSpec.clientState_pure _ _
    | simp only [dfsProbeHitProg, StateTransitionSpec.clientState_bind,
        clientState_readBitsAtGenProg, StateTransitionSpec.clientState_pure]

/-- Unconditional memory-cost upper bound (`≤ 10`) for `dfsProbeGenProg`. -/
theorem memoryCost_dfsProbeGenProg_le (a : DfsProbeArgs) (s : Memory.State) :
    memoryCost (dfsProbeGenProg a) s ≤ 10 := by
  prog_cost [dfsProbeGenProg, dfsProbeHitProg, memoryCost_readBitsAtGenProg,
    clientState_readBitsAtGenProg]

private theorem dfsProbe_hit_clientResult {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s)
    {u3 q3 entry tag : ℕ} (hu3 : u3 < P.numNodes 3) (hq3 : q3 < P.quotUniv 3)
    (ht1 : 1 ≤ tag) (htle : tag ≤ P.depth - 2) (hent_lt : entry < 2 ^ e.dfsEntryBits) :
    let j₀ := tag + 2
    let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) (entry >>> e.tagBits)
    let r := (Memory.spec 0).clientResult s (dfsProbeHitProg ⟨e, u3, q3, entry, tag⟩)
    r = ⟨j₀, (u3 <<< cumBranchFrom P 3 j₀) + c.node, c.id,
      (q3 <<< cumRemFrom P 3 j₀) + c.quot⟩ ∧
    3 ≤ r.level ∧ r.level ≤ P.depth ∧ r.node < P.numNodes r.level ∧
    r.id < 2 ^ P.idBits r.level ∧ r.quot < P.quotUniv r.level := by
  obtain ⟨hj0_ge, hj0_le, _, _, _, _, huJ_lt, hqJ_lt⟩ :=
    dfsProbe_hit_step_bounds hr hu3 hq3 ht1 htle hent_lt
  obtain ⟨hf0, hf4, hf6⟩ := levelDesc_probeFields_eq hr.descTableRep hj0_ge hj0_le
  simp only [dfsProbeHitProg, hr.w_eq, StateTransitionSpec.clientResult_bind,
    clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg,
    StateTransitionSpec.clientResult_pure, hf0, hf4, hf6, hr.cumBranch3_eq,
    unpackRelCoord, cumBranchFrom, Nat.shiftLeft_eq, one_mul] at huJ_lt hqJ_lt ⊢
  exact ⟨trivial, hj0_ge, hj0_le, huJ_lt,
    Nat.and_two_pow_sub_one_eq_mod _ _ ▸ Nat.mod_lt _ (Nat.two_pow_pos _), hqJ_lt⟩

/-- Exact `clientResult` formula and output bounds for `dfsProbeGenProg` under `DfsProbeReady`. -/
theorem dfsProbe_clientResult_of_ready {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {a : DfsProbeArgs} {s : Memory.State}
    (hr : DfsProbeReady P lo a.env w totalBits n_clmul s)
    (hu3 : a.u3 < P.numNodes 3) (hq3 : a.q3 < P.quotUniv 3)
    (htag_le :
      let M := readBitsAt a.env.sc.streamBase (a.env.sub3BaseOff + a.u3 * a.env.sub3TotalBits)
        a.env.sub3TotalBits w s.mem
      let entry := readBitsAt a.env.sc.streamBase
        (a.env.dfsTabOff + ((M <<< P.idBits 3) + a.id3) * a.env.dfsEntryBits)
        a.env.dfsEntryBits w s.mem
      (entry &&& (2 ^ a.env.tagBits - 1)) ≤ P.depth - 2) :
    let M := readBitsAt a.env.sc.streamBase (a.env.sub3BaseOff + a.u3 * a.env.sub3TotalBits)
      a.env.sub3TotalBits w s.mem
    let entry := readBitsAt a.env.sc.streamBase
      (a.env.dfsTabOff + ((M <<< P.idBits 3) + a.id3) * a.env.dfsEntryBits)
      a.env.dfsEntryBits w s.mem
    let tag := entry &&& (2 ^ a.env.tagBits - 1)
    let r := (Memory.spec 0).clientResult s (dfsProbeGenProg a)
    if tag = 0 then r = ⟨0, 0, 0, 0⟩
    else
      let j₀ := tag + 2
      let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) (entry >>> a.env.tagBits)
      r = ⟨j₀, (a.u3 <<< cumBranchFrom P 3 j₀) + c.node, c.id,
        (a.q3 <<< cumRemFrom P 3 j₀) + c.quot⟩ ∧
      3 ≤ r.level ∧ r.level ≤ P.depth ∧ r.node < P.numNodes r.level ∧
      r.id < 2 ^ P.idBits r.level ∧ r.quot < P.quotUniv r.level := by
  simp only [dfsProbeGenProg, hr.w_eq, StateTransitionSpec.clientResult_bind,
    clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg, hr.idBits3_eq,
    Nat.shiftLeft_eq (a := 1), one_mul]
  split_ifs with htag0
  · exact StateTransitionSpec.clientResult_pure _ _
  · exact dfsProbe_hit_clientResult hr hu3 hq3 (Nat.pos_of_ne_zero htag0) htag_le
      (readBitsAt_lt _ _ _ _ _)

/-- `DfsProbePre`-level result characterization and output bounds for `dfsProbeGenProg`. -/
theorem dfsProbe_clientResult_of_pre {w : ℕ} {a : DfsProbeArgs} {s : Memory.State}
    (hp : DfsProbePre w a s) :
    let r := (Memory.spec 0).clientResult s (dfsProbeGenProg a)
    r = ⟨0, 0, 0, 0⟩ ∨
    ∃ totalBits P lo n_clmul,
      DfsProbeReady P lo a.env w totalBits n_clmul s ∧
      3 ≤ r.level ∧ r.level ≤ P.depth ∧ r.node < P.numNodes r.level ∧
      r.id < 2 ^ P.idBits r.level ∧ r.quot < P.quotUniv r.level := by
  obtain ⟨totalBits, P, lo, n_clmul, hr, hu3, _, hq3, htag_le⟩ := hp
  have hres := dfsProbe_clientResult_of_ready hr hu3 hq3 htag_le
  dsimp only at hres
  split_ifs at hres <;> first
    | exact Or.inl hres
    | exact Or.inr ⟨totalBits, P, lo, n_clmul, hr, hres.2⟩

/-- `Memory.FramedTriple` specification (`cost ≤ 10`, empty modifies-set) establishing
miss/hit-level correctness for `dfsProbeGenProg` (under `WellFormedPadded`, any hit level recovers
`d x` via `nodeQuery_match_eq_of_mem_nodeDom`, and uniquely equals `storeLvl x` for active keys via
`storeLvl_eq_of_mem_nodeDom`). -/
theorem dfsProbe_framedTriple {P : TreeSchedule} {lo : LayoutOffsets} {e : DfsEnv}
    {w totalBits n_clmul : ℕ} {st : P.TreeState} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s)
    (htab : DfsLookupTabRep P e n_clmul s.mem)
    (u₃ : Fin (P.numNodes 3)) (id3 : Fin (2 ^ P.idBits 3)) (q₃ : Fin (P.quotUniv 3))
    (hsub : Sub3SubtreeMatches P n_clmul w e.sc.streamBase e.leafSubBits st u₃
      (readBitsAt e.sc.streamBase (e.sub3BaseOff + u₃.val * e.sub3TotalBits)
        e.sub3TotalBits w s.mem)) :
    Memory.FramedTriple w s (dfsProbeGenProg ⟨e, u₃.val, id3.val, q₃.val⟩) 10 ∅ fun r t =>
      t = s ∧
      let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) hr.depth_ge).symm ⟨u₃, id3, q₃⟩
      (r.level = 0 ∧
        ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjd : j ≤ P.depth),
          st.seeds.idAt j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∉
            st.nodeDom j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
              (st.seeds.nodeAt j hjd x)) ∨
      (∃ (hj3 : 3 ≤ r.level) (hjd : r.level ≤ P.depth),
        (st.seeds.nodeAt r.level hjd x).val = r.node ∧
        (st.seeds.idAt r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = r.id ∧
        (st.seeds.quotAt r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = r.quot ∧
        st.seeds.idAt r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈
          st.nodeDom r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
            (st.seeds.nodeAt r.level hjd x)) := by
  obtain ⟨_, _, hm_bd, _, hM_lt, _, _, _, _, htab_bd, _⟩ :=
    dfsProbe_index_bounds hr u₃.isLt id3.isLt
  obtain ⟨htag_le, hor⟩ := htab hr.depth_ge _ hM_lt id3
  rw [hr.w_eq] at htag_le hor
  have hres := dfsProbe_clientResult_of_ready (a := ⟨e, u₃.val, id3.val, q₃.val⟩)
    hr u₃.isLt q₃.isLt htag_le
  refine framedTriple_iff_realization.mpr ⟨?_, memoryCost_dfsProbeGenProg_le _ _,
    clientState_dfsProbeGenProg _ _ ▸ .refl _ _, clientState_dfsProbeGenProg _ _, ?_⟩
  · simp only [dfsProbeGenProg, dfsProbeHitProg, hr.w_eq, hr.idBits3_eq]
    valid_prog [fun {off width} hlt => (readBitsAtGenProg_framedTriple
      (a := ⟨e.sc.streamBase, off, width, w⟩) rfl (hr.tagBits_pos.trans hr.tagBits_lt) hlt
      hr.frontier_le).validHistory]
      with [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg]
    all_goals simp only [Nat.shiftLeft_eq (a := 1), one_mul] at *
    all_goals stride_omega [hr.desc_bound, hr.descTableRep.fieldBits_pos, hr.depth_ge]
  · dsimp only at hres
    split_ifs at hres with htag0
    · exact Or.inl ⟨congrArg DfsProbeResult.level hres,
        (hor st u₃ q₃ hsub).elim And.right fun ⟨h1, _⟩ => absurd htag0 (Nat.ne_of_gt h1)⟩
    · exact Or.inr (hres.1 ▸ (hor st u₃ q₃ hsub).elim (fun ⟨ht0, _⟩ => absurd ht0 htag0) And.right)

/-! ## Section 4: Non-vacuity witness with hit and miss -/

private def sampleSched : TreeSchedule :=
  { univ := 16, valBound := 2, cap := 16, depth := 3, branchBits := fun _ => 1,
    nFloor := fun | 0 => 16 | 1 => 8 | 2 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | 2 => 3 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl,
    inner_cap_le := fun ℓ _ _ => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun ℓ hℓ => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    delta_lt_nFloor := fun ℓ hℓ _ => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    nFloor_step_le := fun ℓ hℓ => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    idBits_step_le := fun ℓ h1 hℓ => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    nHigh_le_two_pow_idBits := fun ℓ h1 hℓ => by
      rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide }

private def sampleLo : LayoutOffsets where
  seedBaseOff := fun _ => 0
  waitBaseOff := fun _ => 0
  metaBaseOff := fun _ => 0
  cumPayloadQuotBits := fun _ => 0
  cumPayloadSlots := fun _ => 0
  leafSubBits := 8

private def sampleDescField (ℓ k : ℕ) : ℕ :=
  let d := mkCanonicalLevelDesc sampleSched sampleLo 0 ℓ
  match k with
  | 0 => d.cumBranchBits | 1 => d.branchBits | 2 => d.nLow | 3 => d.nHigh
  | 4 => d.idBits | 5 => d.remBits | 6 => d.cumRemFrom3 | 7 => d.quotBits
  | 8 => d.nodeHashSeedBits | 9 => d.idSeedBits | 10 => d.usesDoubleTab | 11 => d.dtCharBits
  | 12 => d.triRouterCeff | 13 => d.triRouterHalfLimbs | 14 => d.triRouterKdeg | 15 => d.triIdCeff
  | 16 => d.triIdHalfLimbs | 17 => d.seedBaseOff | 18 => d.waitBaseOff | 19 => d.tableCap
  | 20 => d.metaBaseOff | 21 => d.cumPayloadQuotBits | 22 => d.cumPayloadSlots
  | _ => d.sub3RelOff

private def sampleDescSum : ℕ :=
  ∑ k ∈ Finset.range 96, sampleDescField (k / 24) (k % 24)

private def sampleMem (a : ℕ) : ℕ :=
  if a < 96 then sampleDescField (a / 24) (a % 24) else if a = 98 then 1 else 0

private def sampleS3 : ℕ := sub3TotalBits sampleSched 8
private def sampleB : ℕ := 97 + 8 * sampleS3 + 2 ^ (sampleS3 + 2) + sampleDescSum
private def sampleW : ℕ := sampleB + sampleB + 2
private def sampleTotalBits : ℕ := sampleB * sampleW

private def sampleEnv : DfsEnv :=
  { mkCanonicalDfsEnv sampleSched sampleW 0 0 0 0 0 sampleW (96 * sampleW) 0 (97 * sampleW) 8 0 0
    with tagBits := sampleW - 2, dfsEntryBits := sampleW }

private theorem sample_w_ge : 196 ≤ sampleW ∧ 8 * sampleS3 ≤ sampleW := by
  have := Nat.two_pow_pos (sampleS3 + 2)
  simp only [sampleW, sampleB]; omega

private theorem sample_pow_total : sampleTotalBits < 2 ^ sampleW := by
  have hB : sampleB < 2 ^ sampleB := Nat.lt_two_pow_self
  have hW : sampleW < 2 ^ (sampleB + 2) := by simp only [sampleW, Nat.pow_add]; omega
  rw [show sampleW = sampleB + (sampleB + 2) by simp only [sampleW]; omega, Nat.pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt hB.le hW (Nat.two_pow_pos _)

private theorem sample_read_word (a : ℕ) :
    readBitsAt 0 (a * sampleW) sampleW sampleW sampleMem = sampleMem a := by
  have hbd : sampleMem a ≤ sampleB := by
    have := Nat.two_pow_pos (sampleS3 + 2)
    dsimp only [sampleMem, sampleB]
    split_ifs with h96 <;> first
      | exact (Finset.single_le_sum (f := fun k => sampleDescField (k / 24) (k % 24))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h96)).trans (Nat.le_add_left _ _)
      | omega
  simp [readBitsAt, readBitSlice, Nat.mul_div_cancel (n := sampleW) a (by grind [sample_w_ge]),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ((hbd.trans
      (by simp only [sampleW]; omega)).trans_lt (Nat.lt_two_pow_self (n := sampleW)))]

private theorem sample_ready :
    DfsProbeReady sampleSched sampleLo sampleEnv sampleW sampleTotalBits 0
      ⟨sampleMem, packedWords sampleTotalBits 1 sampleW⟩ := by
  have hw := sample_w_ge
  have := Nat.two_pow_pos (sampleS3 + 2)
  have hB : 97 + 8 * sampleS3 + 2 ^ (sampleS3 + 2) ≤ sampleB := Nat.le_add_right _ _
  have hrep : LevelDescTableRep sampleSched sampleLo 0 0 sampleW sampleW 0 sampleMem :=
    fun ℓ hℓ => by
    have hrow : ∀ k < 24, readBitsAt 0 (0 + ℓ * (24 * sampleW) + k * sampleW) sampleW sampleW
        sampleMem = sampleDescField ℓ k := fun k hk => by
      simp only [show 0 + ℓ * (24 * sampleW) + k * sampleW = (ℓ * 24 + k) * sampleW by ring,
        sample_read_word, sampleMem, ite_eq_left (by grind [sampleSched] : ℓ * 24 + k < 96),
        show (ℓ * 24 + k) / 24 = ℓ by omega, show (ℓ * 24 + k) % 24 = k by omega]
    dsimp only [readLevelDescPure]
    repeat rw [hrow _ (by decide)]
    rfl
  have htab_bd : 97 * sampleW + 2 ^ (sampleS3 + 2) * sampleW ≤ sampleTotalBits :=
    (Nat.add_mul 97 _ sampleW).symm.le.trans (Nat.mul_le_mul_right sampleW (by omega))
  have hdesc_bd : 0 + (3 + 1) * (24 * sampleW) ≤ sampleTotalBits := le_trans (by omega) htab_bd
  have hsub3_bd : 96 * sampleW + 8 * sampleS3 ≤ sampleTotalBits := le_trans (by omega) htab_bd
  exact ⟨rfl, by decide, rfl, rfl, rfl, rfl,
    by grind [sampleEnv, sampleSched], by grind [sampleEnv], by grind [sampleEnv], le_rfl, le_rfl,
    ((by decide : sampleSched.quotUniv 3 ≤ 196).trans hw.1).trans_lt Nat.lt_two_pow_self,
    hdesc_bd, hdesc_bd.trans_lt sample_pow_total, hsub3_bd, hsub3_bd.trans_lt sample_pow_total,
    htab_bd, htab_bd.trans_lt sample_pow_total, (Nat.zero_add _).le, hrep⟩

private theorem sample_entry (i : ℕ) :
    let M := readBitsAt sampleEnv.sc.streamBase
      (sampleEnv.sub3BaseOff + 0 * sampleEnv.sub3TotalBits)
      sampleEnv.sub3TotalBits sampleW sampleMem
    readBitsAt sampleEnv.sc.streamBase
      (sampleEnv.dfsTabOff + ((M <<< sampleSched.idBits 3) + i) * sampleEnv.dfsEntryBits)
      sampleEnv.dfsEntryBits sampleW sampleMem = sampleMem (97 + i) := by
  have hM0 : readBitsAt 0 (96 * sampleW) (sub3TotalBits sampleSched 8) sampleW sampleMem = 0 := by
    simp only [readBitsAt, Nat.mul_div_cancel (n := sampleW) _ (by grind [sample_w_ge]),
      Nat.mul_mod_left]
    exact readBitSlice_zero rfl rfl
  simp only [sampleEnv, mkCanonicalDfsEnv, mkCanonicalScalars, Nat.zero_mul, Nat.add_zero, hM0,
    show sampleSched.idBits 3 = 2 from rfl, Nat.zero_shiftLeft, Nat.zero_add, ← Nat.add_mul,
    sample_read_word]

private theorem sample_pre {i : ℕ} (hi : i < 2) (hbd : sampleMem (97 + i) ≤ 1) :
    DfsProbePre sampleW ⟨sampleEnv, 0, i, 0⟩
      ⟨sampleMem, packedWords sampleTotalBits 1 sampleW⟩ :=
  ⟨sampleTotalBits, sampleSched, sampleLo, 0, sample_ready, by decide +revert,
    lt_of_lt_of_le hi (by decide), by decide +revert, sample_entry i ▸ Nat.and_le_left.trans hbd⟩

private example :
    ∃ (w : ℕ) (e : DfsEnv) (mem : ℕ → ℕ) (fr : ℕ),
      DfsProbePre w ⟨e, 0, 0, 0⟩ ⟨mem, fr⟩ ∧
      ((Memory.spec 0).clientResult ⟨mem, fr⟩ (dfsProbeGenProg ⟨e, 0, 0, 0⟩)).level = 0 ∧
      DfsProbePre w ⟨e, 0, 1, 0⟩ ⟨mem, fr⟩ ∧
      ((Memory.spec 0).clientResult ⟨mem, fr⟩ (dfsProbeGenProg ⟨e, 0, 1, 0⟩)).level = 3 := by
  have htag1 : 1 &&& (2 ^ sampleEnv.tagBits - 1) = 1 :=
    (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (by decide) (Nat.le_self_pow sample_ready.tagBits_pos.ne' 2)))
  have h0 := dfsProbe_clientResult_of_ready sample_ready (a := ⟨sampleEnv, 0, 0, 0⟩)
    (by decide) (by decide) (by
      dsimp only []
      rw [sample_entry 0, show sampleMem 97 = 0 from rfl, Nat.zero_and]
      exact Nat.zero_le _)
  have h1 := dfsProbe_clientResult_of_ready sample_ready (a := ⟨sampleEnv, 0, 1, 0⟩)
    (by decide) (by decide) (by
      dsimp only []
      rw [sample_entry 1, show sampleMem 98 = 1 from rfl, htag1,
        show sampleSched.depth = 3 from rfl])
  dsimp only [] at h0 h1
  rw [sample_entry 0, show sampleMem 97 = 0 from rfl, Nat.zero_and, ite_eq_left rfl] at h0
  rw [sample_entry 1, show sampleMem 98 = 1 from rfl, htag1, ite_eq_right (by decide)] at h1
  exact ⟨sampleW, sampleEnv, sampleMem, packedWords sampleTotalBits 1 sampleW,
    sample_pre (by decide) (by decide), congrArg DfsProbeResult.level h0,
    sample_pre (by decide) (by decide), congrArg DfsProbeResult.level h1.1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
end
