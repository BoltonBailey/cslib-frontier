/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.DPF.Tree
public import CslibFrontier.Crypto.Protocols.VDAF.Basic
public import CslibFrontier.Crypto.Protocols.VDAF.FLP
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Foundations.Data.List.FixedWidth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases
import Mathlib.FieldTheory.Finite.Basic

/-!
# Mastic Verifiable Incremental Distributed Point Function (VIDPF) and VDAF Core

Formalization of the Mastic Verifiable Incremental Distributed Point Function (`VIDPF`) binary-tree
PRG expansion, incremental per-level correction-word (`CW`) evaluation, verification-tag (`H_proof`)
tree consistency checks, and the composed 2-aggregator `Mastic` VDAF (`VIDPF + FLP`), motivated by
`draft-mouris-cfrg-mastic` (Mouris, Patton, Tsoutsos; background context; locator not verified;
tracking issue `#18410`):

1. **Direct reuse of BGI GGM-tree DPF (`CslibFrontier.Crypto.Protocols.MPC.DPF`):**
   - Reuses `DPFCW`, `DPFNode`, `dpfStep`, `dpfEvalPrefix`, `dpfGenCW`, `dpfCWOut`, and
     `dpfLeafShare` for binary-tree seed and control-bit traversal.
   - `VIDPFPRG κ` pairs a length-doubling tree PRG `tree` with independent per-node output and
     verification pads `outPad`, `proofPad : BitString κ → BitString κ` (matching a `4κ + 2`-bit
     expanding PRG so incremental levels do not reuse child tree seeds for level masks).
2. **Incremental prefix evaluation and `H_proof` tree verification:**
   - `VIDPFLevelCW κ Out ν` bundles each level's `DPFCW κ`, incremental output correction word
     `outCW : Out`, and node-verification correction word `proofCW : BitString ν`.
   - `vidpfEvalLevel` evaluates party `b`'s additive share at any prefix depth `i : Fin n`,
     reconstructing `pointFn` on the `(i + 1)`-bit prefix (`vidpf_evalLevel_correct_of_seeds`,
     `vidpf_evalLevel_correct`).
   - `vidpfNodeProof` computes party `b`'s per-node verification share
     `H_node(prefix ++ [ctrl], outPad, proofPad) ⊕ (if ctrl then proofCW else 0)`, and
     `vidpfTreeTag` aggregates a query list `Q` via `H_proof`, proving exact honest-key
     verification completeness (`vidpf_nodeProof_eq_of_honest`, `vidpf_verify_honest`) and exact
     off-path cancellation under consistent node pads (`vidpf_offPath_zero_of_consistent`,
     `vidpf_closureQueries_offPath_zero`).
3. **2-aggregator Mastic VDAF (`masticVDAF`):**
   - Composes `VIDPF` (for attribute path `α : Fin (n + 1) → Bool` and weight
     `β : Fin inputLen → F`) with `Cslib.Crypto.Protocols.VDAF.FLP` (for weight validity
     `flp.circuit.Valid β`) into a 1-round 2-aggregator `Cslib.Crypto.Protocols.VDAF` (`s = 2`)
     combining three checks in the single preparation round:
     - VIDPF `H_proof` tag equality over the library-specific ancestor-and-sibling closure
       `vidpfClosureQueries queries` (always including both level-`0` children and all queried
       depth-`≥ 1` sibling pairs);
     - exact parent-child additive weight-conservation residual agreement
       (`vidpfConservationShare`, a library-specific addition) binding higher-level `outCW`
       evaluations to the level-`0` root weight share (`vidpfRootWeightShare`), with `d₀ = -d₁` on
       honest constant-weight reports so each server's received peer list equals its own locally
       computed list (no `masticVDAF` privacy or zero-knowledge theorem is proved here); and
     - FLP `decide` on the level-`0` root weight share.
   - Proves exact honest-run correctness (`mastic_correct`) for arbitrary query lists `queries`.

## Scope

This module covers the deterministic and probabilistic VIDPF tree specification, incremental
correctness, `H_proof` verification completeness, parent-child weight-conservation completeness,
and the Mastic (`VIDPF + FLP`) 2-aggregator VDAF core (`#18410`); `draft-mouris-cfrg-mastic` is
cited as background context (locator not verified) and security games, defensive counterexamples,
and CRHF/PRG/FLP reductions live in `DAP.Games` and `DAP.VIDPFSecurity`.

**Library-specific additions:** `vidpfClosureQueries`, `vidpfConservationShare`,
`MasticPrepShare.conservationResiduals`, and `MasticPrepMessage.conservationOk` are
library-specific additions to `masticVDAF` rather than verified `draft-mouris-cfrg-mastic` wire
fields.

**Scope & computational boundary (`#18410`):**
`DAP.VIDPFSecurity.vidpf_sameCtrlPadConsistency_negligible_of_crhf` is proved on the word-level
`vidpfSameCtrlPadConsistencyGame` (`VIDPFWordSubmission`), bridged to typed `DAP.VIDPF` evaluation
and `vidpfVerify` via `DAP.Games.vidpfWordSameCtrlPadInconsistent_false_typed` (while full
composition into typed `masticVDAF` / `vidpfClosureQueries` remains open under `#18410`),
whereas `DAP.VIDPFSecurity.mastic_rootConservation_robustness_le` is unconditional in
`nodeHash`/`proofHash` (it enforces level-`0` FLP validity plus additive parent-child conservation
without consuming `tagOk = true`). Conditionally on same-control-bit `outPad` consistency over
`vidpfClosureQueries queries` and at-most-one-active-sibling control bits,
`vidpf_closureQueries_offPath_zero` and
`DAP.VIDPFSecurity.mastic_outputs_of_rootConservation_and_closureConsistency` imply that every
queried output equals `0` or the FLP-valid level-`0` root weight. Because `vidpfNodeProof` binds
`st.ctrl` into `nodeHash` (`prefix ++ [st.ctrl]`), activating both siblings `L ≠ R` (`ctrl₀ ≠
ctrl₁` on both children) produces four pairwise-distinct `nodeHash` inputs (`(L, false)`,
`(L, true)`, `(R, false)`, `(R, true)`), making 4-XOR soundness of `H_node` (strictly stronger
than plain `CollisionResistant`) the remaining computational boundary for ruling out
two-active-sibling weight splits (`#18410`).

## Main definitions

* `Cslib.Crypto.Protocols.DAP.VIDPFPRG`, `Cslib.Crypto.Protocols.DAP.VIDPFLevelCW`,
  `Cslib.Crypto.Protocols.DAP.VIDPFPublicShare`, `Cslib.Crypto.Protocols.DAP.VIDPFKey`,
  `Cslib.Crypto.Protocols.DAP.VIDPFQuery`: structured Mastic VIDPF records.
* `Cslib.Crypto.Protocols.DAP.vidpfPrefixBits`, `Cslib.Crypto.Protocols.DAP.vidpfGenOfSeeds`,
  `Cslib.Crypto.Protocols.DAP.vidpfGen`, `Cslib.Crypto.Protocols.DAP.vidpfEvalNode`,
  `Cslib.Crypto.Protocols.DAP.vidpfEvalLevel`, `Cslib.Crypto.Protocols.DAP.vidpfNodeProof`,
  `Cslib.Crypto.Protocols.DAP.vidpfTreeTag`, `Cslib.Crypto.Protocols.DAP.vidpfVerify`:
  VIDPF key generation, incremental tree evaluation, and `H_proof` verification.
* `Cslib.Crypto.Protocols.DAP.MasticMeasurement`, `Cslib.Crypto.Protocols.DAP.MasticPublicShare`,
  `Cslib.Crypto.Protocols.DAP.MasticInputShare`, `Cslib.Crypto.Protocols.DAP.vidpfClosureQueries`,
  `Cslib.Crypto.Protocols.DAP.vidpfConservationShare`, `Cslib.Crypto.Protocols.DAP.masticVDAF`:
  composed 2-aggregator `VIDPF + FLP` VDAF with ancestor-sibling closure and weight conservation.

## Main results

* `Cslib.Crypto.Protocols.DAP.vidpf_evalNode_invariant`: on-path opposite control bits and
  off-path state equality at every prefix depth `i : Fin n`.
* `Cslib.Crypto.Protocols.DAP.vidpf_evalLevel_correct_of_seeds`,
  `Cslib.Crypto.Protocols.DAP.vidpf_evalLevel_correct`: exact incremental point-function
  reconstruction at every prefix depth `i : Fin n`.
* `Cslib.Crypto.Protocols.DAP.vidpf_nodeProof_eq_of_honest`,
  `Cslib.Crypto.Protocols.DAP.vidpf_verify_honest`: exact `H_proof` tree verification completeness
  on every query list `Q`.
* `Cslib.Crypto.Protocols.DAP.vidpf_offPath_zero_of_consistent`,
  `Cslib.Crypto.Protocols.DAP.vidpf_closureQueries_offPath_zero`: equal control bits and equal
  output pads force exact zero additive output, lifting same-control-bit pad consistency on
  `vidpfClosureQueries` to zero off-path siblings at level `0` and every depth `≥ 1`.
* `Cslib.Crypto.Protocols.DAP.vidpf_conservationShare_eq_iff`,
  `Cslib.Crypto.Protocols.DAP.vidpf_conservationShare_honest`: exact equivalence of residual
  agreement with parent-child additive weight conservation and honest completeness.
* `Cslib.Crypto.Protocols.DAP.mastic_correct`: exact honest-run correctness (`VDAF.IsCorrect`) of
  `masticVDAF`.

## References

* D. Mouris, C. Patton, N. G. Tsoutsos, *Mastic: Private Weighted Heavy-Hitters and
  Attribute-Based Metrics* (`draft-mouris-cfrg-mastic`, background context; locator not verified).
* L. de Castro, A. Polychroniadou, *Lightweight, Maliciously Secure Verifiable Function Secret
  Sharing*, EUROCRYPT 2022 (background context; locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.VDAF Cslib.Probability
open scoped BigOperators

/-! ### 1. VIDPF Parameters, Records, and Prefix Helpers -/

/-- Expanding PRG interface for Mastic VIDPF: maps a `κ`-bit seed to left/right child `(seed, ctrl)`
pairs for `MPC.dpfStep` together with independent `κ`-bit output and verification pads. -/
structure VIDPFPRG (κ : ℕ) where
  /-- Length-doubling GGM tree PRG reused with `Cslib.Crypto.Protocols.MPC.dpfStep`. -/
  tree : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool))
  /-- Per-node output-conversion pad derived from the node seed. -/
  outPad : BitString κ → BitString κ
  /-- Per-node verification-proof pad derived from the node seed. -/
  proofPad : BitString κ → BitString κ

/-- Per-level correction word for a Mastic VIDPF: pairs the BGI GGM-tree `DPFCW κ` with an
incremental output correction word `outCW` and a verification-tag correction word `proofCW`. -/
@[ext]
structure VIDPFLevelCW (κ : ℕ) (Out : Type) (ν : ℕ) where
  /-- Binary-tree seed and control-bit correction word from `MPC.DPF`. -/
  dpfCW : DPFCW κ
  /-- Incremental additive output-group correction word at this level. -/
  outCW : Out
  /-- Verification-tag correction word XOR-masked onto `H_node` along the active path. -/
  proofCW : BitString ν
  deriving DecidableEq

/-- Broadcast public share of a depth-`n` Mastic VIDPF: the `n` per-level correction words shared
by both aggregators. -/
@[ext]
structure VIDPFPublicShare (κ n : ℕ) (Out : Type) (ν : ℕ) where
  /-- Per-level correction words `levels 0, …, levels (n - 1)`. -/
  levels : Fin n → VIDPFLevelCW κ Out ν
  deriving DecidableEq

/-- Extract the underlying `DPFCW κ` vector from a `VIDPFPublicShare`. -/
@[expose] def VIDPFPublicShare.dpfCWs {κ n : ℕ} {Out : Type} {ν : ℕ}
    (pub : VIDPFPublicShare κ n Out ν) : Fin n → DPFCW κ :=
  fun i => (pub.levels i).dpfCW

/-- A party's full depth-`n` VIDPF key pairing its private root seed with the shared correction
words. -/
@[ext]
structure VIDPFKey (κ n : ℕ) (Out : Type) (ν : ℕ) where
  /-- Private root seed `s_b` of length `κ`. -/
  initSeed : BitString κ
  /-- Public correction-word hierarchy. -/
  pub : VIDPFPublicShare κ n Out ν
  deriving DecidableEq

/-- Query into a depth-`n` VIDPF specifying a target level `level : Fin n` (prefix length
`level.val + 1`) and evaluation path `path : Fin n → Bool`. -/
@[ext]
structure VIDPFQuery (n : ℕ) where
  /-- Prefix depth index `i` (evaluating prefix bits `0, …, i`). -/
  level : Fin n
  /-- Evaluation path whose prefix of length `level.val + 1` is queried. -/
  path : Fin n → Bool
  deriving DecidableEq

/-- Extract the `(k.val + 1)`-bit prefix `[x 0, …, x k]` of a path `x : Fin n → Bool`. -/
@[expose] def vidpfPrefixBits {n : ℕ} (x : Fin n → Bool) (k : Fin n) : List Bool :=
  (List.finRange (k.val + 1)).map fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩

/-- `vidpfPrefixBits x k` has exact length `k.val + 1`. -/
@[simp, scoped grind =] theorem length_vidpfPrefixBits {n : ℕ} (x : Fin n → Bool) (k : Fin n) :
    (vidpfPrefixBits x k).length = k.val + 1 := by
  simp only [vidpfPrefixBits, List.length_map, List.length_finRange]

/-- Two paths have identical `vidpfPrefixBits` at level `k` iff they agree on all indices
`j ≤ k`. -/
theorem vidpfPrefixBits_eq_iff {n : ℕ} {x y : Fin n → Bool} {k : Fin n} :
    vidpfPrefixBits x k = vidpfPrefixBits y k ↔ ∀ j : Fin n, j.val ≤ k.val → x j = y j := by
  constructor
  · intro h j hj
    have hlt : j.val < (vidpfPrefixBits x k).length := by
      rw [length_vidpfPrefixBits]
      exact Nat.lt_succ_of_le hj
    have hlt' : j.val < (vidpfPrefixBits y k).length := by
      rw [length_vidpfPrefixBits]
      exact Nat.lt_succ_of_le hj
    have hget : (vidpfPrefixBits x k)[j.val]'hlt = (vidpfPrefixBits y k)[j.val]'hlt' := by
      simp [h]
    simpa only [vidpfPrefixBits, List.getElem_map, List.getElem_finRange, Fin.val_cast,
      Fin.eta] using hget
  · intro h
    simp only [vidpfPrefixBits]
    refine List.map_congr_left fun j _ => ?_
    exact h ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ (Nat.lt_succ_iff.mp j.isLt)

/-- Node-level verification hash interface: maps `(domainBits, outPad, proofPad)` — where
`domainBits = prefixBits ++ [ctrl]` binds the node's control bit — to a `ν`-bit verification tag
share. -/
abbrev VIDPFNodeHash (κ ν : ℕ) := List Bool → BitString κ → BitString κ → BitString ν

/-! ### 2. VIDPF Key Generation, Incremental Evaluation, and `H_proof` Verification -/

/-- Level-by-level VIDPF correction-word generation starting from two node states `(st₀, st₁)` at
the current prefix `pref`, producing correction words for the remaining `m` bits of `α`. -/
@[expose] def vidpfGenLevels {κ ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν) :
    {m : ℕ} → List Bool → DPFNode κ → DPFNode κ → (Fin m → Bool) → (Fin m → Out) →
      Fin m → VIDPFLevelCW κ Out ν
  | 0, _, _, _, _, _ => Fin.elim0
  | _ + 1, pref, st₀, st₁, α, β =>
      let cw := dpfGenCW prg.tree st₀.seed st₁.seed (α 0)
      let st₀' := dpfStep prg.tree st₀ cw (α 0)
      let st₁' := dpfStep prg.tree st₁ cw (α 0)
      let pref' := pref ++ [α 0]
      let outCW := dpfCWOut convert ⟨prg.outPad st₀'.seed, st₀'.ctrl⟩
        ⟨prg.outPad st₁'.seed, st₁'.ctrl⟩ (β 0)
      let proofCW :=
        nodeHash (pref' ++ [st₀'.ctrl]) (prg.outPad st₀'.seed) (prg.proofPad st₀'.seed) +
        nodeHash (pref' ++ [st₁'.ctrl]) (prg.outPad st₁'.seed) (prg.proofPad st₁'.seed)
      let rest := vidpfGenLevels prg convert nodeHash pref' st₀' st₁' (Fin.tail α) (Fin.tail β)
      Fin.cons ⟨cw, outCW, proofCW⟩ rest

/-- Deterministic depth-`n` VIDPF key-pair generation from explicit root seeds `(s₀, s₁)`, target
path `α : Fin n → Bool`, and per-level payloads `β : Fin n → Out`. -/
@[expose] def vidpfGenOfSeeds {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν)
    (s₀ s₁ : BitString κ) (α : Fin n → Bool) (β : Fin n → Out) :
    VIDPFKey κ n Out ν × VIDPFKey κ n Out ν :=
  let pub : VIDPFPublicShare κ n Out ν :=
    ⟨vidpfGenLevels prg convert nodeHash [] ⟨s₀, false⟩ ⟨s₁, true⟩ α β⟩
  (⟨s₀, pub⟩, ⟨s₁, pub⟩)

/-- Probabilistic depth-`n` Mastic VIDPF key-pair generation sampling uniform root seeds
`s₀, s₁ ←$ BitString κ`. -/
@[expose] noncomputable def vidpfGen {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν)
    (α : Fin n → Bool) (β : Fin n → Out) :
    ProbComp (VIDPFKey κ n Out ν × VIDPFKey κ n Out ν) := do
  let s₀ ← ProbComp.uniform (BitString κ)
  let s₁ ← ProbComp.uniform (BitString κ)
  pure (vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β)

/-- Evaluate party `b`'s GGM-tree node state `(seed, ctrl)` at level `k : Fin n` (depth `k + 1`)
along path `x` by delegating directly to `MPC.dpfEvalPrefix`. -/
@[expose] def vidpfEvalNode {κ n ν : ℕ} {Out : Type}
    (prg : VIDPFPRG κ) (b : Bool) (key : VIDPFKey κ n Out ν)
    (x : Fin n → Bool) (k : Fin n) : DPFNode κ :=
  dpfEvalPrefix prg.tree ⟨key.initSeed, b⟩ key.pub.dpfCWs x (k.val + 1)

/-- Evaluate party `b`'s incremental additive output share at level `k : Fin n` along path `x`. -/
@[expose] def vidpfEvalLevel {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out)
    (b : Bool) (key : VIDPFKey κ n Out ν) (x : Fin n → Bool) (k : Fin n) : Out :=
  let st := vidpfEvalNode prg b key x k
  dpfLeafShare convert b ⟨prg.outPad st.seed, st.ctrl⟩ (key.pub.levels k).outCW

/-- Evaluate party `b`'s per-node verification proof share `π_b(x, k)` at level `k : Fin n`:
`H_node(prefix(x, k) ++ [ctrl_b], outPad(s_b), proofPad(s_b)) ⊕ (if ctrl_b then proofCW_k else 0)`.
Binding `st.ctrl` into the `nodeHash` input prevents equal-seed / zero-`proofCW` control-bit
bypasses. -/
@[expose] def vidpfNodeProof {κ n ν : ℕ} {Out : Type}
    (prg : VIDPFPRG κ) (nodeHash : VIDPFNodeHash κ ν)
    (b : Bool) (key : VIDPFKey κ n Out ν) (q : VIDPFQuery n) : BitString ν :=
  let st := vidpfEvalNode prg b key q.path q.level
  let h := nodeHash (vidpfPrefixBits q.path q.level ++ [st.ctrl])
    (prg.outPad st.seed) (prg.proofPad st.seed)
  if st.ctrl then h + (key.pub.levels q.level).proofCW else h

/-- Aggregate a party's per-node verification shares over query list `Q` via `proofHash`
(`H_proof`). -/
@[expose] def vidpfTreeTag {κ n ν : ℕ} {Out Tag : Type}
    (prg : VIDPFPRG κ) (nodeHash : VIDPFNodeHash κ ν)
    (proofHash : List (BitString ν) → Tag)
    (b : Bool) (key : VIDPFKey κ n Out ν) (queries : List (VIDPFQuery n)) : Tag :=
  proofHash (queries.map fun q => vidpfNodeProof prg nodeHash b key q)

/-- Two-server VIDPF tree-consistency verification check: accepts iff both servers derive the exact
same aggregated `H_proof` tag over `queries`. -/
@[expose] def vidpfVerify {κ n ν : ℕ} {Out Tag : Type} [DecidableEq Tag]
    (prg : VIDPFPRG κ) (nodeHash : VIDPFNodeHash κ ν)
    (proofHash : List (BitString ν) → Tag)
    (k₀ k₁ : VIDPFKey κ n Out ν) (queries : List (VIDPFQuery n)) : Bool :=
  decide (vidpfTreeTag prg nodeHash proofHash false k₀ queries =
    vidpfTreeTag prg nodeHash proofHash true k₁ queries)

/-! ### 3. Incremental Tree Invariant, Correctness, and `H_proof` Completeness -/

private theorem vidpfPrefixBits_zero {m : ℕ} (x : Fin (m + 1) → Bool) :
    vidpfPrefixBits x 0 = [x 0] := by
  simp only [vidpfPrefixBits, Fin.val_zero, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil]
  rfl

private theorem vidpfPrefixBits_cons {m : ℕ} (x : Fin (m + 1) → Bool) (j : Fin m) :
    vidpfPrefixBits x j.succ = x 0 :: vidpfPrefixBits (Fin.tail x) j := by
  simp only [vidpfPrefixBits, Fin.val_succ, List.finRange_succ, List.map_cons, List.map_map]
  rfl

private theorem vidpfGenLevels_spec {κ ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν) :
    ∀ {m : ℕ} (pref : List Bool) (st₀ st₁ : DPFNode κ), xor st₀.ctrl st₁.ctrl = true →
      ∀ (α x : Fin m → Bool) (β : Fin m → Out) (k : Fin m),
        let levels := vidpfGenLevels prg convert nodeHash pref st₀ st₁ α β
        let cws := fun i => (levels i).dpfCW
        let lf₀ := dpfEvalPrefix prg.tree st₀ cws x (k.val + 1)
        let lf₁ := dpfEvalPrefix prg.tree st₁ cws x (k.val + 1)
        ((∀ i : Fin m, i.val ≤ k.val → x i = α i) →
          xor lf₀.ctrl lf₁.ctrl = true ∧
          (levels k).outCW = dpfCWOut convert ⟨prg.outPad lf₀.seed, lf₀.ctrl⟩
            ⟨prg.outPad lf₁.seed, lf₁.ctrl⟩ (β k) ∧
          (levels k).proofCW =
            nodeHash (pref ++ vidpfPrefixBits x k ++ [lf₀.ctrl])
              (prg.outPad lf₀.seed) (prg.proofPad lf₀.seed) +
            nodeHash (pref ++ vidpfPrefixBits x k ++ [lf₁.ctrl])
              (prg.outPad lf₁.seed) (prg.proofPad lf₁.seed)) ∧
        ((∃ i : Fin m, i.val ≤ k.val ∧ x i ≠ α i) → lf₀ = lf₁)
  | 0, _, _, _, _, _, _, _, k => Fin.elim0 k
  | m + 1, pref, st₀, st₁, hctrl, α, x, β, k => by
      dsimp only
      let cw := dpfGenCW prg.tree st₀.seed st₁.seed (α 0)
      let st₀' := dpfStep prg.tree st₀ cw (α 0)
      let st₁' := dpfStep prg.tree st₁ cw (α 0)
      have hcw0 : (vidpfGenLevels prg convert nodeHash pref st₀ st₁ α β 0).dpfCW = cw := rfl
      have htailCW : Fin.tail (fun i =>
          (vidpfGenLevels prg convert nodeHash pref st₀ st₁ α β i).dpfCW) =
          fun i => (vidpfGenLevels prg convert nodeHash (pref ++ [α 0]) st₀' st₁'
            (Fin.tail α) (Fin.tail β) i).dpfCW := rfl
      have hstep (st : DPFNode κ) (t : ℕ) (hx0 : x 0 = α 0) :
          dpfEvalPrefix prg.tree st
            (fun i => (vidpfGenLevels prg convert nodeHash pref st₀ st₁ α β i).dpfCW) x (t + 1) =
            dpfEvalPrefix prg.tree (dpfStep prg.tree st cw (α 0))
              (fun i => (vidpfGenLevels prg convert nodeHash (pref ++ [α 0]) st₀' st₁'
                (Fin.tail α) (Fin.tail β) i).dpfCW) (Fin.tail x) t := by
        rw [dpfEvalPrefix, hcw0, htailCW, hx0]
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · constructor
        · intro hagree
          have hx0 : x 0 = α 0 := hagree 0 (le_refl 0)
          rw [Fin.val_zero, Nat.zero_add, hstep st₀ 0 hx0, hstep st₁ 0 hx0,
            dpfEvalPrefix, dpfEvalPrefix, vidpfPrefixBits_zero, hx0]
          exact ⟨dpfStep_onPath prg.tree hctrl (α 0), rfl, rfl⟩
        · rintro ⟨i, hi, hne⟩
          have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
          subst hi0
          simpa only [Fin.val_zero, Nat.zero_add, dpfEvalPrefix, hcw0] using
            dpfStep_offPath prg.tree hctrl hne
      · constructor
        · intro hagree
          have hx0 : x 0 = α 0 := hagree 0 (Nat.zero_le _)
          have hih := (vidpfGenLevels_spec prg convert nodeHash (pref ++ [α 0]) st₀' st₁'
            (dpfStep_onPath prg.tree hctrl (α 0)) (Fin.tail α) (Fin.tail x) (Fin.tail β) j).1
            (fun i hi => hagree i.succ (Nat.succ_le_succ hi))
          have hpref : pref ++ vidpfPrefixBits x j.succ =
              (pref ++ [α 0]) ++ vidpfPrefixBits (Fin.tail x) j := by
            rw [vidpfPrefixBits_cons, hx0, List.append_assoc, List.singleton_append]
          rw [Fin.val_succ, hstep st₀ (j.val + 1) hx0, hstep st₁ (j.val + 1) hx0, hpref]
          exact hih
        · rintro ⟨i, hi, hne⟩
          rw [Fin.val_succ, dpfEvalPrefix, dpfEvalPrefix, hcw0, htailCW]
          by_cases hx0 : x 0 = α 0
          · rw [hx0]
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · exact absurd hx0 hne
            · exact (vidpfGenLevels_spec prg convert nodeHash (pref ++ [α 0]) st₀' st₁'
                (dpfStep_onPath prg.tree hctrl (α 0)) (Fin.tail α) (Fin.tail x)
                (Fin.tail β) j).2 ⟨i', Nat.le_of_succ_le_succ hi, hne⟩
          · rw [dpfStep_offPath prg.tree hctrl hx0]

/-- **Mastic VIDPF binary-tree prefix invariant:** for any initial root seeds `(s₀, s₁)` and any
level `k : Fin n`, on-path prefixes (`x[0..k] = α[0..k]`) maintain opposite control bits and
off-path prefixes yield identical node states `st₀ = st₁`. -/
theorem vidpf_evalNode_invariant {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν)
    (s₀ s₁ : BitString κ) (α x : Fin n → Bool) (β : Fin n → Out) (k : Fin n) :
    let (k₀, k₁) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β
    let lf₀ := vidpfEvalNode prg false k₀ x k
    let lf₁ := vidpfEvalNode prg true k₁ x k
    ((∀ i : Fin n, i.val ≤ k.val → x i = α i) → xor lf₀.ctrl lf₁.ctrl = true) ∧
      ((∃ i : Fin n, i.val ≤ k.val ∧ x i ≠ α i) → lf₀ = lf₁) := by
  have h := vidpfGenLevels_spec prg convert nodeHash [] ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α x β k
  exact ⟨fun ha => (h.1 ha).1, h.2⟩

/-- `vidpfEvalLevel` depends only on the `(k.val + 1)`-bit prefix `x 0, …, x k`. -/
theorem vidpfEvalLevel_congr {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (b : Bool)
    (key : VIDPFKey κ n Out ν) {x y : Fin n → Bool} {k : Fin n}
    (h : ∀ i : Fin n, i.val ≤ k.val → x i = y i) :
    vidpfEvalLevel prg convert b key x k = vidpfEvalLevel prg convert b key y k := by
  have hdpf : ∀ {m : ℕ} (st : DPFNode κ) (cws : Fin m → DPFCW κ)
      (u v : Fin m → Bool) (t : ℕ),
      (∀ i : Fin m, i.val < t → u i = v i) →
      dpfEvalPrefix prg.tree st cws u t = dpfEvalPrefix prg.tree st cws v t := by
    intro m
    induction m with
    | zero => intro _ _ _ _ t _; cases t <;> rfl
    | succ m ih =>
      intro st cws u v t hlt
      cases t with
      | zero => rfl
      | succ t =>
        have h0 : u 0 = v 0 := hlt 0 (Nat.zero_lt_succ t)
        simp only [dpfEvalPrefix, h0]
        exact ih _ _ _ _ t fun i hi => hlt i.succ (Nat.succ_lt_succ hi)
  have hnode : vidpfEvalNode prg b key x k = vidpfEvalNode prg b key y k :=
    hdpf ⟨key.initSeed, b⟩ key.pub.dpfCWs x y (k.val + 1)
      fun i hi => h i (Nat.lt_succ_iff.mp hi)
  simp only [vidpfEvalLevel, hnode]

/-- **Exact off-path cancellation under consistent pads:** whenever two parties' nodes at level `k`
have equal control bits and equal `outPad` values, their additive output shares sum to `0`. -/
theorem vidpf_offPath_zero_of_consistent {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out)
    (k₀ k₁ : VIDPFKey κ n Out ν) (hpub : k₀.pub = k₁.pub) (x : Fin n → Bool) (k : Fin n)
    (hctrl : (vidpfEvalNode prg false k₀ x k).ctrl = (vidpfEvalNode prg true k₁ x k).ctrl)
    (hpad : prg.outPad (vidpfEvalNode prg false k₀ x k).seed =
      prg.outPad (vidpfEvalNode prg true k₁ x k).seed) :
    vidpfEvalLevel prg convert false k₀ x k + vidpfEvalLevel prg convert true k₁ x k = 0 := by
  simp only [vidpfEvalLevel, dpfLeafShare, hpub, hctrl, hpad, Bool.false_eq_true, ↓reduceIte,
    add_neg_cancel]

/-- **Incremental Mastic VIDPF correctness from arbitrary seeds:** at every prefix depth
`k : Fin n`, the two servers' additive shares reconstruct `β k` if `x[0..k] = α[0..k]` and `0`
otherwise. -/
theorem vidpf_evalLevel_correct_of_seeds {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν)
    (s₀ s₁ : BitString κ) (α x : Fin n → Bool) (β : Fin n → Out) (k : Fin n) :
    let (k₀, k₁) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β
    vidpfEvalLevel prg convert false k₀ x k + vidpfEvalLevel prg convert true k₁ x k =
      pointFn (vidpfPrefixBits α k) (β k) (vidpfPrefixBits x k) := by
  have h := vidpfGenLevels_spec prg convert nodeHash [] ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α x β k
  simp only [vidpfGenOfSeeds, vidpfEvalLevel, vidpfEvalNode]
  set levels := vidpfGenLevels prg convert nodeHash [] ⟨s₀, false⟩ ⟨s₁, true⟩ α β
  set lf₀ := dpfEvalPrefix prg.tree ⟨s₀, false⟩ (fun i => (levels i).dpfCW) x (k.val + 1)
  set lf₁ := dpfEvalPrefix prg.tree ⟨s₁, true⟩ (fun i => (levels i).dpfCW) x (k.val + 1)
  by_cases hagree : ∀ i : Fin n, i.val ≤ k.val → x i = α i
  · obtain ⟨hctrl, houtCW, _⟩ := h.1 hagree
    have hpref : vidpfPrefixBits x k = vidpfPrefixBits α k := vidpfPrefixBits_eq_iff.mpr hagree
    rw [hpref, pointFn_self]
    change dpfLeafShare convert false ⟨prg.outPad lf₀.seed, lf₀.ctrl⟩ (levels k).outCW +
      dpfLeafShare convert true ⟨prg.outPad lf₁.seed, lf₁.ctrl⟩ (levels k).outCW = β k
    rw [houtCW]
    simp only [dpfLeafShare, dpfCWOut]
    have hctrl' : xor lf₀.ctrl lf₁.ctrl = true := hctrl
    cases h0 : lf₀.ctrl <;> cases h1 : lf₁.ctrl
    · rw [h0, h1] at hctrl'; exact absurd hctrl' (by decide)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      abel
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      abel
    · rw [h0, h1] at hctrl'; exact absurd hctrl' (by decide)
  · push Not at hagree
    have hne : vidpfPrefixBits x k ≠ vidpfPrefixBits α k := by
      intro heq
      obtain ⟨i, hi, hxi⟩ := hagree
      exact hxi (vidpfPrefixBits_eq_iff.mp heq i hi)
    have hlf : lf₀ = lf₁ := h.2 hagree
    rw [pointFn_of_ne _ hne]
    change dpfLeafShare convert false ⟨prg.outPad lf₀.seed, lf₀.ctrl⟩ (levels k).outCW +
      dpfLeafShare convert true ⟨prg.outPad lf₁.seed, lf₁.ctrl⟩ (levels k).outCW = 0
    rw [hlf]
    simp only [dpfLeafShare, Bool.false_eq_true, ↓reduceIte, add_neg_cancel]

/-- **Probabilistic incremental VIDPF correctness:** every key pair in the support of `vidpfGen`
reconstructs `pointFn` at every prefix depth `k : Fin n`. -/
theorem vidpf_evalLevel_correct {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν)
    (α x : Fin n → Bool) (β : Fin n → Out) (k : Fin n)
    {k₀ k₁ : VIDPFKey κ n Out ν}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (vidpfGen prg convert nodeHash α β)).support) :
    vidpfEvalLevel prg convert false k₀ x k + vidpfEvalLevel prg convert true k₁ x k =
      pointFn (vidpfPrefixBits α k) (β k) (vidpfPrefixBits x k) := by
  supp_cases hk [vidpfGen] with ⟨s₀, s₁, rfl, rfl⟩
  exact vidpf_evalLevel_correct_of_seeds prg convert nodeHash s₀ s₁ α x β k

/-- **Honest per-node `H_proof` completeness:** for any honest VIDPF key pair and any query `q`,
both servers compute identical per-node verification shares `π₀(q) = π₁(q)`. -/
theorem vidpf_nodeProof_eq_of_honest {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν)
    (s₀ s₁ : BitString κ) (α : Fin n → Bool) (β : Fin n → Out) (q : VIDPFQuery n) :
    let (k₀, k₁) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β
    vidpfNodeProof prg nodeHash false k₀ q = vidpfNodeProof prg nodeHash true k₁ q := by
  have h :=
    vidpfGenLevels_spec prg convert nodeHash [] ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α q.path β q.level
  simp only [vidpfGenOfSeeds, vidpfNodeProof, vidpfEvalNode]
  set levels := vidpfGenLevels prg convert nodeHash [] ⟨s₀, false⟩ ⟨s₁, true⟩ α β
  set lf₀ := dpfEvalPrefix prg.tree ⟨s₀, false⟩ (fun i => (levels i).dpfCW) q.path (q.level.val + 1)
  set lf₁ := dpfEvalPrefix prg.tree ⟨s₁, true⟩ (fun i => (levels i).dpfCW) q.path (q.level.val + 1)
  change (if lf₀.ctrl then
      nodeHash (vidpfPrefixBits q.path q.level ++ [lf₀.ctrl])
        (prg.outPad lf₀.seed) (prg.proofPad lf₀.seed) + (levels q.level).proofCW
    else nodeHash (vidpfPrefixBits q.path q.level ++ [lf₀.ctrl])
      (prg.outPad lf₀.seed) (prg.proofPad lf₀.seed)) =
    (if lf₁.ctrl then
      nodeHash (vidpfPrefixBits q.path q.level ++ [lf₁.ctrl])
        (prg.outPad lf₁.seed) (prg.proofPad lf₁.seed) + (levels q.level).proofCW
    else nodeHash (vidpfPrefixBits q.path q.level ++ [lf₁.ctrl])
      (prg.outPad lf₁.seed) (prg.proofPad lf₁.seed))
  by_cases hagree : ∀ i : Fin n, i.val ≤ q.level.val → q.path i = α i
  · obtain ⟨hctrl, _, hproofCW⟩ := h.1 hagree
    rw [List.nil_append] at hproofCW
    rw [hproofCW]
    set h₀ := nodeHash (vidpfPrefixBits q.path q.level ++ [lf₀.ctrl])
      (prg.outPad lf₀.seed) (prg.proofPad lf₀.seed)
    set h₁ := nodeHash (vidpfPrefixBits q.path q.level ++ [lf₁.ctrl])
      (prg.outPad lf₁.seed) (prg.proofPad lf₁.seed)
    have hctrl' : xor lf₀.ctrl lf₁.ctrl = true := hctrl
    cases hc0 : lf₀.ctrl <;> cases hc1 : lf₁.ctrl
    · rw [hc0, hc1] at hctrl'; exact absurd hctrl' (by decide)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [add_comm h₀ h₁, ← add_assoc, BitString.add_self, zero_add]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← add_assoc, BitString.add_self, zero_add]
    · rw [hc0, hc1] at hctrl'; exact absurd hctrl' (by decide)
  · push Not at hagree
    have hlf : lf₀ = lf₁ := h.2 hagree
    rw [hlf]

/-- **Honest VIDPF `H_proof` tree-verification completeness:** every honest key pair passes
`vidpfVerify` on every query list `queries`. -/
theorem vidpf_verify_honest {κ n ν : ℕ} {Out Tag : Type} [AddCommGroup Out] [DecidableEq Tag]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν)
    (proofHash : List (BitString ν) → Tag)
    (s₀ s₁ : BitString κ) (α : Fin n → Bool) (β : Fin n → Out) (queries : List (VIDPFQuery n)) :
    let (k₀, k₁) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β
    vidpfVerify prg nodeHash proofHash k₀ k₁ queries = true := by
  dsimp only [vidpfVerify]
  rw [decide_eq_true_eq]
  simp only [vidpfTreeTag]
  congr 1
  exact List.map_congr_left fun q _ =>
    vidpf_nodeProof_eq_of_honest prg convert nodeHash s₀ s₁ α β q

/-! ### 4. Mastic 2-Aggregator VDAF (`VIDPF + FLP`) -/

/-- A Mastic client measurement pairing an attribute bit-string `attr : Fin n → Bool` with a weight
vector `weight : Fin inputLen → F` validated by an `FLP` validity circuit. -/
@[ext]
structure MasticMeasurement (F : Type) (n inputLen : ℕ) where
  /-- Client attribute path in the VIDPF binary prefix tree. -/
  attr : Fin n → Bool
  /-- Client weight vector validated by the FLP circuit. -/
  weight : Fin inputLen → F
  deriving DecidableEq

/-- Mastic broadcast public share carrying the VIDPF correction-word hierarchy. -/
@[ext]
structure MasticPublicShare (F : Type) (κ n inputLen ν : ℕ) where
  /-- VIDPF level correction words over weight group `Fin inputLen → F`. -/
  vidpfPub : VIDPFPublicShare κ n (Fin inputLen → F) ν
  deriving DecidableEq

/-- Per-aggregator Mastic private input share pairing its VIDPF root seed with an additive share of
the FLP proof. The FLP input share is derived directly from the VIDPF key via
`vidpfRootWeightShare`, while `vidpfClosureQueries` and `vidpfConservationShare` bind level-`0`
siblings and higher-level `outCW` evaluations to that root weight during preparation. -/
@[ext]
structure MasticInputShare (F : Type) (κ numMul : ℕ) where
  /-- Private VIDPF root seed `s_b`. -/
  vidpfSeed : BitString κ
  /-- Additive share of the FLP proof. -/
  flpProofShare : FLPProof F numMul

/-- Party `b`'s level-`0` weight share derived directly from a depth-`(n + 1)` VIDPF key by summing
the two depth-`1` child evaluations (`false` and `true`). -/
@[expose] def vidpfRootWeightShare {κ n inputLen ν : ℕ} {F : Type} [AddCommGroup F]
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (b : Bool) (key : VIDPFKey κ (n + 1) (Fin inputLen → F) ν) : Fin inputLen → F :=
  vidpfEvalLevel prg convert b key (fun _ => false) 0 +
  vidpfEvalLevel prg convert b key (fun _ => true) 0

/-- Library-specific ancestor-and-sibling closure of `queries` for `masticVDAF` VIDPF tree
verification (not a verified `draft-mouris-cfrg-mastic` wire field): always includes both
level-`0` children `⟨0, fun _ => false⟩` and `⟨0, fun _ => true⟩` (covering both terms of
`vidpfRootWeightShare`), plus for every `q ∈ queries` and every ancestor depth `j < q.level` (with
child level `k' = j + 1`), both direct children `⟨k', Function.update q.path k' false⟩` and
`⟨k', Function.update q.path k' true⟩` (covering each depth-`≥ 1` ancestor and its sibling). -/
@[expose] def vidpfClosureQueries {n : ℕ} (queries : List (VIDPFQuery (n + 1))) :
    List (VIDPFQuery (n + 1)) :=
  [⟨0, fun _ => false⟩, ⟨0, fun _ => true⟩] ++
    queries.flatMap fun q =>
      (List.finRange q.level.val).flatMap fun j =>
        let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
        [⟨k', Function.update q.path k' false⟩, ⟨k', Function.update q.path k' true⟩]

/-- Both level-`0` child queries belong to `vidpfClosureQueries queries`. -/
@[simp] theorem mem_vidpfClosureQueries_zero {n : ℕ} (queries : List (VIDPFQuery (n + 1)))
    (b : Bool) :
    ⟨0, fun _ => b⟩ ∈ vidpfClosureQueries queries := by
  cases b <;> simp [vidpfClosureQueries]

/-- For every `q ∈ queries` and every ancestor depth `j < q.level` (`k' = j + 1`), both direct child
queries belong to `vidpfClosureQueries queries`. -/
theorem mem_vidpfClosureQueries_child {n : ℕ} {queries : List (VIDPFQuery (n + 1))}
    {q : VIDPFQuery (n + 1)} (hq : q ∈ queries) (j : Fin q.level.val) (b : Bool) :
    let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
    ⟨k', Function.update q.path k' b⟩ ∈ vidpfClosureQueries queries := by
  intro k'
  simp only [vidpfClosureQueries, List.mem_append, List.mem_flatMap, List.mem_finRange,
    List.mem_cons, List.not_mem_nil, or_false]
  right
  refine ⟨q, hq, j, trivial, ?_⟩
  cases b <;> simp [k']

/-- **Closure-query off-path cancellation:** whenever same-control-bit `outPad` consistency holds
across `vidpfClosureQueries queries` and at most one sibling is active (`ctrl₀ = ctrl₁` on at least
one child) at level `0` and at every checked ancestor step `j < q.level`,
`vidpf_offPath_zero_of_consistent` forces at least one child to evaluate to `0` at level `0` and at
every checked depth-`≥ 1` sibling pair. -/
theorem vidpf_closureQueries_offPath_zero {κ n ν : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out)
    (k₀ k₁ : VIDPFKey κ (n + 1) Out ν) (hpub : k₀.pub = k₁.pub)
    (queries : List (VIDPFQuery (n + 1)))
    (hconsistent : ∀ q ∈ vidpfClosureQueries queries,
      (vidpfEvalNode prg false k₀ q.path q.level).ctrl =
        (vidpfEvalNode prg true k₁ q.path q.level).ctrl →
      prg.outPad (vidpfEvalNode prg false k₀ q.path q.level).seed =
        prg.outPad (vidpfEvalNode prg true k₁ q.path q.level).seed)
    (hrootCtrl :
      (vidpfEvalNode prg false k₀ (fun _ => false) 0).ctrl =
        (vidpfEvalNode prg true k₁ (fun _ => false) 0).ctrl ∨
      (vidpfEvalNode prg false k₀ (fun _ => true) 0).ctrl =
        (vidpfEvalNode prg true k₁ (fun _ => true) 0).ctrl)
    (hsibCtrl : ∀ q ∈ queries, ∀ j : Fin q.level.val,
      let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
      (vidpfEvalNode prg false k₀ (Function.update q.path k' false) k').ctrl =
        (vidpfEvalNode prg true k₁ (Function.update q.path k' false) k').ctrl ∨
      (vidpfEvalNode prg false k₀ (Function.update q.path k' true) k').ctrl =
        (vidpfEvalNode prg true k₁ (Function.update q.path k' true) k').ctrl) :
    (vidpfEvalLevel prg convert false k₀ (fun _ => false) 0 +
        vidpfEvalLevel prg convert true k₁ (fun _ => false) 0 = 0 ∨
      vidpfEvalLevel prg convert false k₀ (fun _ => true) 0 +
        vidpfEvalLevel prg convert true k₁ (fun _ => true) 0 = 0) ∧
    (∀ q ∈ queries, ∀ j : Fin q.level.val,
      let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
      vidpfEvalLevel prg convert false k₀ (Function.update q.path k' false) k' +
        vidpfEvalLevel prg convert true k₁ (Function.update q.path k' false) k' = 0 ∨
      vidpfEvalLevel prg convert false k₀ (Function.update q.path k' true) k' +
        vidpfEvalLevel prg convert true k₁ (Function.update q.path k' true) k' = 0) := by
  refine ⟨hrootCtrl.imp
    (fun hc => vidpf_offPath_zero_of_consistent prg convert k₀ k₁ hpub _ 0 hc
      (hconsistent _ (mem_vidpfClosureQueries_zero queries false) hc))
    (fun hc => vidpf_offPath_zero_of_consistent prg convert k₀ k₁ hpub _ 0 hc
      (hconsistent _ (mem_vidpfClosureQueries_zero queries true) hc)),
    fun q hq j => (hsibCtrl q hq j).imp
      (fun hc => vidpf_offPath_zero_of_consistent prg convert k₀ k₁ hpub _ _ hc
        (hconsistent _ (mem_vidpfClosureQueries_child hq j false) hc))
      (fun hc => vidpf_offPath_zero_of_consistent prg convert k₀ k₁ hpub _ _ hc
        (hconsistent _ (mem_vidpfClosureQueries_child hq j true) hc))⟩

/-- Library-specific signed parent-child additive weight-conservation residuals over `queries` for
`masticVDAF` (not a verified `draft-mouris-cfrg-mastic` wire field): for each `q ∈ queries` and
each ancestor depth `j < q.level` (with `k = j`, `k' = j + 1`), emits `if b then -d else d` where
`d = eval(child_false, k') + eval(child_true, k') - eval(q.path, k)`.
Equal residual lists across the two servers hold iff
`E(child_false, k') + E(child_true, k') = E(q.path, k)` on every checked ancestor edge; on honest
constant-weight reports `d₀ = -d₁` so each server's received peer list equals its own locally
computed list (`vidpf_conservationShare_honest`; no `masticVDAF` privacy or zero-knowledge theorem
is proved here). -/
@[expose] def vidpfConservationShare {κ n inputLen ν : ℕ} {F : Type} [AddCommGroup F]
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (b : Bool) (key : VIDPFKey κ (n + 1) (Fin inputLen → F) ν)
    (queries : List (VIDPFQuery (n + 1))) : List (Fin inputLen → F) :=
  queries.flatMap fun q =>
    (List.finRange q.level.val).map fun j =>
      let k : Fin (n + 1) := ⟨j.val, Nat.lt_trans j.isLt q.level.isLt⟩
      let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
      let d :=
        vidpfEvalLevel prg convert b key (Function.update q.path k' false) k' +
        vidpfEvalLevel prg convert b key (Function.update q.path k' true) k' -
        vidpfEvalLevel prg convert b key q.path k
      if b then -d else d

/-- **Parent-child weight conservation equivalence:** the two servers' `vidpfConservationShare`
lists are equal if and only if every checked ancestor edge `(q, j)` along `queries` satisfies exact
additive weight conservation `E(child_false, k') + E(child_true, k') = E(q.path, k)`. -/
theorem vidpf_conservationShare_eq_iff {κ n inputLen ν : ℕ} {F : Type} [AddCommGroup F]
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (k₀ k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν)
    (queries : List (VIDPFQuery (n + 1))) :
    vidpfConservationShare prg convert false k₀ queries =
      vidpfConservationShare prg convert true k₁ queries ↔
      ∀ q ∈ queries, ∀ j : Fin q.level.val,
        let k : Fin (n + 1) := ⟨j.val, Nat.lt_trans j.isLt q.level.isLt⟩
        let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
        (vidpfEvalLevel prg convert false k₀ (Function.update q.path k' false) k' +
          vidpfEvalLevel prg convert true k₁ (Function.update q.path k' false) k') +
        (vidpfEvalLevel prg convert false k₀ (Function.update q.path k' true) k' +
          vidpfEvalLevel prg convert true k₁ (Function.update q.path k' true) k') =
        vidpfEvalLevel prg convert false k₀ q.path k +
          vidpfEvalLevel prg convert true k₁ q.path k := by
  have hedge : ∀ (a₀ b₀ c₀ a₁ b₁ c₁ : Fin inputLen → F),
      (a₀ + b₀ - c₀ = -(a₁ + b₁ - c₁)) ↔ (a₀ + a₁) + (b₀ + b₁) = c₀ + c₁ := by
    intro a₀ b₀ c₀ a₁ b₁ c₁
    have hrearr : (a₀ + b₀ - c₀) + (a₁ + b₁ - c₁) = ((a₀ + a₁) + (b₀ + b₁)) - (c₀ + c₁) := by
      abel
    rw [eq_neg_iff_add_eq_zero, hrearr, sub_eq_zero]
  simp only [vidpfConservationShare, Bool.false_eq_true, ↓reduceIte]
  rw [Cslib.ForMathlib.List.flatMap_eq_flatMap_iff_of_forall_length_eq
    (fun q _ => by simp only [List.length_map])]
  simp only [List.map_eq_map_iff, List.mem_finRange, true_implies, hedge]

/-- **Honest VIDPF parent-child weight conservation:** for any honest key pair encoding a constant
weight `w` across all levels (`β := fun _ => w`), both servers emit identical conservation residual
lists on every query list `queries`. -/
theorem vidpf_conservationShare_honest {κ n inputLen ν : ℕ} {F : Type} [AddCommGroup F]
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (s₀ s₁ : BitString κ)
    (α : Fin (n + 1) → Bool) (w : Fin inputLen → F)
    (queries : List (VIDPFQuery (n + 1))) :
    let (k₀, k₁) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α (fun _ => w)
    vidpfConservationShare prg convert false k₀ queries =
      vidpfConservationShare prg convert true k₁ queries := by
  dsimp only [vidpfGenOfSeeds]
  rw [vidpf_conservationShare_eq_iff]
  intro q _ j
  dsimp only
  let k : Fin (n + 1) := ⟨j.val, Nat.lt_trans j.isLt q.level.isLt⟩
  let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
  have hF := vidpf_evalLevel_correct_of_seeds prg convert nodeHash s₀ s₁ α
    (Function.update q.path k' false) (fun _ => w) k'
  have hT := vidpf_evalLevel_correct_of_seeds prg convert nodeHash s₀ s₁ α
    (Function.update q.path k' true) (fun _ => w) k'
  have hP := vidpf_evalLevel_correct_of_seeds prg convert nodeHash s₀ s₁ α q.path (fun _ => w) k
  dsimp only [vidpfGenOfSeeds] at hF hT hP
  rw [hF, hT, hP]
  have hchild (b : Bool) :
      vidpfPrefixBits (Function.update q.path k' b) k' = vidpfPrefixBits α k' ↔
      (vidpfPrefixBits q.path k = vidpfPrefixBits α k ∧ b = α k') := by
    have hk : k.val = j.val := rfl
    have hk' : k'.val = j.val + 1 := rfl
    rw [vidpfPrefixBits_eq_iff, vidpfPrefixBits_eq_iff]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have hne : i ≠ k' := fun heq => by have := congrArg Fin.val heq; omega
        simpa only [Function.update_of_ne hne] using h i (by omega)
      · simpa only [Function.update_self] using h k' (le_refl _)
    · rintro ⟨hp, hb⟩ i hi
      by_cases hik : i = k'
      · subst hik; simp only [Function.update_self, hb]
      · simp only [Function.update_of_ne hik]
        exact hp i (by have : i.val ≠ k'.val := fun hv => hik (Fin.ext hv); omega)
  by_cases hp : vidpfPrefixBits q.path k = vidpfPrefixBits α k
  · cases hα : α k' <;> simp only [pointFn, hchild, hp, hα, Bool.false_eq_true, Bool.true_eq_false,
      and_true, and_false, ↓reduceIte, add_zero, zero_add]
  · simp only [pointFn, hchild, hp, false_and, ↓reduceIte, add_zero]

/-- On honest depth-`(n + 1)` VIDPF keys encoding `β 0` at level `0`, the two servers'
VIDPF-derived root weight shares sum to `β 0`. -/
theorem vidpf_rootWeightShare_correct {κ n inputLen ν : ℕ} {F : Type} [AddCommGroup F]
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (s₀ s₁ : BitString κ)
    (α : Fin (n + 1) → Bool) (β : Fin (n + 1) → (Fin inputLen → F)) :
    let (k₀, k₁) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β
    vidpfRootWeightShare prg convert false k₀ + vidpfRootWeightShare prg convert true k₁ =
      β 0 := by
  dsimp only [vidpfRootWeightShare, vidpfGenOfSeeds]
  have hF := vidpf_evalLevel_correct_of_seeds prg convert nodeHash s₀ s₁ α (fun _ => false) β 0
  have hT := vidpf_evalLevel_correct_of_seeds prg convert nodeHash s₀ s₁ α (fun _ => true) β 0
  dsimp only [vidpfGenOfSeeds] at hF hT
  have hsum : ∀ a b c d : Fin inputLen → F, (a + b) + (c + d) = (a + c) + (b + d) :=
    fun a b c d => by abel
  rw [hsum, hF, hT]
  simp only [vidpfPrefixBits_zero, pointFn]
  cases α 0 <;> simp

/-- Local preparation state carried by a Mastic aggregator between `prepInit` and `prepNext`. -/
structure MasticPrepState (F Tag : Type) (inputLen : ℕ) where
  /-- Verifier challenge `r` for `FLP.decide`. -/
  verifyKey : F
  /-- Local VIDPF `H_proof` verification tag `tag_b`. -/
  localTag : Tag
  /-- Evaluated per-query VIDPF output shares released if all three checks (VIDPF closure tags,
  weight conservation, and FLP) pass. -/
  queryOutShares : List (Fin inputLen → F)

/-- Per-aggregator Mastic preparation share broadcast during the 1-round preparation phase. -/
structure MasticPrepShare (F Tag : Type) (inputLen : ℕ) where
  /-- Aggregated VIDPF `H_proof` tree verification tag over `vidpfClosureQueries`. -/
  treeTag : Tag
  /-- Library-specific signed parent-child additive weight-conservation residuals over queried
  ancestor edges (not a verified `draft-mouris-cfrg-mastic` wire field). -/
  conservationResiduals : List (Fin inputLen → F)
  /-- Linear FLP verifier query share. -/
  flpShare : FLPVerifierMsg F

/-- Combined Mastic preparation message checking VIDPF closure-tag agreement, parent-child weight
conservation, and FLP decision. -/
structure MasticPrepMessage (F : Type) where
  /-- `true` iff Leader and Helper produced identical VIDPF `H_proof` tags over
  `vidpfClosureQueries`. -/
  vidpfTagsMatch : Bool
  /-- Library-specific flag: `true` iff Leader and Helper produced identical parent-child
  weight-conservation residuals (not a verified `draft-mouris-cfrg-mastic` wire field). -/
  conservationOk : Bool
  /-- Summed linear FLP verifier message. -/
  flpMsg : FLPVerifierMsg F

section VecList

variable {F : Type} {inputLen : ℕ}

/-- Pointwise sum of two equal-length lists of field vectors (truncated to the shorter list). -/
@[expose] def addVecList [Add F] (xs ys : List (Fin inputLen → F)) : List (Fin inputLen → F) :=
  List.zipWith (· + ·) xs ys

/-- Pointwise sum of a list of vector lists of target length `m`. Because `addVecList` is
`List.zipWith (· + ·)`, any row shorter than `m` truncates the accumulated sum to
`min m (min row lengths)`. -/
@[expose] def sumVecLists [AddCommMonoid F] (m : ℕ) (rows : List (List (Fin inputLen → F))) :
    List (Fin inputLen → F) :=
  rows.foldr addVecList (List.replicate m (0 : Fin inputLen → F))

private theorem addVecList_comm [AddCommMonoid F] (xs ys : List (Fin inputLen → F)) :
    addVecList xs ys = addVecList ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [addVecList, List.zipWith_cons_cons, add_comm x y]
      exact congrArg _ (ih ys)

private theorem addVecList_assoc [AddCommMonoid F] (xs ys zs : List (Fin inputLen → F)) :
    addVecList (addVecList xs ys) zs = addVecList xs (addVecList ys zs) := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases zs <;> rfl
    | cons y ys =>
      cases zs with
      | nil => rfl
      | cons z zs =>
        simp only [addVecList, List.zipWith_cons_cons, add_assoc x y z]
        exact congrArg _ (ih ys zs)

private theorem addVecList_zero_right [AddCommMonoid F] (xs : List (Fin inputLen → F)) :
    addVecList xs (List.replicate xs.length (0 : Fin inputLen → F)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [addVecList, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      add_zero, List.cons.injEq, true_and]
    exact ih

end VecList

section MasticScheme

variable {F Tag : Type} [Field F] [Fintype F] [DecidableEq F] [DecidableEq Tag]
variable {κ n inputLen numMul ν : ℕ}

/-- Ideal Mastic histogram aggregate function over candidate queries `queries`: sums each client's
weight vector `m.weight` on every query matching its attribute prefix. -/
@[expose] def masticAggFn (queries : List (VIDPFQuery n))
    (ms : List (MasticMeasurement F n inputLen)) : List (Fin inputLen → F) :=
  sumVecLists queries.length (ms.map fun m =>
    queries.map fun q => pointFn (vidpfPrefixBits m.attr q.level) m.weight
      (vidpfPrefixBits q.path q.level))

/-- Composed 2-aggregator **Mastic VDAF** (`s = 2`, depth `n + 1 ≥ 1`, motivated by
`draft-mouris-cfrg-mastic`, locator not verified): combines incremental `VIDPF` tree evaluation,
`H_proof` tag verification over the library-specific ancestor-and-sibling closure
`vidpfClosureQueries queries`, library-specific parent-child additive weight-conservation checks
(`vidpfConservationShare`, `conservationResiduals`, `conservationOk` — not verified
`draft-mouris-cfrg-mastic` wire fields), and `VDAF.FLP` weight verification bound directly to the
VIDPF's level-`0` root weight share (`vidpfRootWeightShare`) in a single preparation round
(`prepRounds = 1`). -/
@[expose] noncomputable def masticVDAF
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul) :
    VDAF 2 (MasticMeasurement F (n + 1) inputLen) (List (VIDPFQuery (n + 1))) flp.Challenge Unit
      (MasticPublicShare F κ (n + 1) inputLen ν) (MasticInputShare F κ numMul)
      (MasticPrepState F Tag inputLen) (MasticPrepShare F Tag inputLen) (MasticPrepMessage F)
      (List (Fin inputLen → F)) (List (Fin inputLen → F)) (List (Fin inputLen → F)) where
  prepRounds := 1
  sampleVerifyKey := $ᵗ flp.Challenge
  shard := fun m _ => do
    let (k₀, k₁) ← vidpfGen prg convert nodeHash m.attr (fun _ => m.weight)
    let π ← flp.prove m.weight
    let π₀ ← $ᵗ (FLPProof F numMul)
    let π₁ := π - π₀
    let inShares : Fin 2 → MasticInputShare F κ numMul :=
      Fin.cases ⟨k₀.initSeed, π₀⟩ (fun _ => ⟨k₁.initSeed, π₁⟩)
    pure ⟨⟨k₀.pub⟩, inShares⟩
  prepInit := fun r j queries _ pub sh =>
    let b : Bool := decide (j = 1)
    let key : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨sh.vidpfSeed, pub.vidpfPub⟩
    let tag := vidpfTreeTag prg nodeHash proofHash b key (vidpfClosureQueries queries)
    let residuals := vidpfConservationShare prg convert b key queries
    let outs := queries.map fun q => vidpfEvalLevel prg convert b key q.path q.level
    let wShare := vidpfRootWeightShare prg convert b key
    let flpQ := flp.query r.val wShare sh.flpProofShare
    some ⟨⟨r.val, tag, outs⟩, ⟨tag, residuals, flpQ⟩⟩
  prepSharesToPrep := fun _ shares =>
    let tagsOk := decide ((shares 0).treeTag = (shares 1).treeTag)
    let consOk := decide ((shares 0).conservationResiduals = (shares 1).conservationResiduals)
    let msg := (shares 0).flpShare + (shares 1).flpShare
    some ⟨tagsOk, consOk, msg⟩
  prepNext := fun st msg =>
    if msg.vidpfTagsMatch && msg.conservationOk && flp.decide st.verifyKey msg.flpMsg then
      .finish st.queryOutShares
    else
      .reject
  aggregate := fun queries outs => sumVecLists queries.length outs
  unshard := fun queries aggShares _ =>
    if (aggShares 0).length == queries.length && (aggShares 1).length == queries.length then
      some (addVecList (aggShares 0) (aggShares 1))
    else
      none

/-- Exact characterization of `masticVDAF.runPrep`: both aggregators simultaneously accept iff the
VIDPF `H_proof` tags match on `vidpfClosureQueries queries`, the parent-child additive
weight-conservation residuals match on `queries`, and `flp.decide` accepts the VIDPF-derived
level-`0` total weight `vidpfRootWeightShare false k₀ + vidpfRootWeightShare true k₁` under the
combined FLP proof. -/
theorem mastic_runPrep_eq
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul)
    (r : flp.Challenge) (queries : List (VIDPFQuery (n + 1)))
    (pub : MasticPublicShare F κ (n + 1) inputLen ν)
    (inShares : Fin 2 → MasticInputShare F κ numMul) :
    let v := masticVDAF prg convert nodeHash proofHash flp
    let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩
    let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩
    let tagOk := vidpfVerify prg nodeHash proofHash k₀ k₁ (vidpfClosureQueries queries)
    let consOk := decide (vidpfConservationShare prg convert false k₀ queries =
      vidpfConservationShare prg convert true k₁ queries)
    let w := vidpfRootWeightShare prg convert false k₀ + vidpfRootWeightShare prg convert true k₁
    let msg := flp.query r.val w ((inShares 0).flpProofShare + (inShares 1).flpProofShare)
    (v.runPrep r queries () pub inShares).outShares = fun j =>
      if tagOk && consOk && flp.decide r.val msg then
        let b := decide (j = 1)
        let key : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares j).vidpfSeed, pub.vidpfPub⟩
        some (queries.map fun q => vidpfEvalLevel prg convert b key q.path q.level)
      else
        none := by
  simp only [VDAF.runPrep, VDAF.runPrepSteps, masticVDAF, VDAF.sequenceFin_some, decide_true]
  have h0b : (decide ((0 : Fin 2) = 1)) = false := by decide
  funext j
  rw [h0b, ← flp.query_add r.val]
  change (if (vidpfVerify prg nodeHash proofHash
        ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩ ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩
        (vidpfClosureQueries queries) &&
      decide (vidpfConservationShare prg convert false
          ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩ queries =
        vidpfConservationShare prg convert true
          ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩ queries) &&
      flp.decide r.val (flp.query r.val
        (vidpfRootWeightShare prg convert false ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩ +
         vidpfRootWeightShare prg convert true ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩)
        ((inShares 0).flpProofShare + (inShares 1).flpProofShare))) = true then
      VDAF.PrepStep.finish _ else VDAF.PrepStep.reject).toFinish? = _
  split_ifs <;> rfl

private theorem mastic_shard_support_valid
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul) (r : flp.Challenge) (queries : List (VIDPFQuery (n + 1)))
    {m : MasticMeasurement F (n + 1) inputLen} (hm : flp.circuit.Valid m.weight)
    {sh : VDAF.ShardOutput (MasticPublicShare F κ (n + 1) inputLen ν)
      (MasticInputShare F κ numMul) 2}
    (hsh : sh ∈ (ProbComp.eval
      ((masticVDAF prg convert nodeHash proofHash flp).shard m ())).support) :
    let tr := (masticVDAF prg convert nodeHash proofHash flp).runPrep r queries ()
      sh.publicShare sh.inputShares
    ∃ o₀ o₁ : List (Fin inputLen → F),
      tr.outShares 0 = some o₀ ∧ tr.outShares 1 = some o₁ ∧
      o₀.length = queries.length ∧ o₁.length = queries.length ∧
      addVecList o₀ o₁ = queries.map fun q =>
        pointFn (vidpfPrefixBits m.attr q.level) m.weight (vidpfPrefixBits q.path q.level) := by
  supp_cases hsh [masticVDAF, vidpfGen] with ⟨ks, ⟨s₀, s₁, rfl⟩, π, hπ, π₀, rfl⟩
  let gen := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ m.attr (fun _ => m.weight)
  have htag : vidpfVerify prg nodeHash proofHash gen.1 gen.2 (vidpfClosureQueries queries) = true :=
    vidpf_verify_honest prg convert nodeHash proofHash s₀ s₁ m.attr (fun _ => m.weight)
      (vidpfClosureQueries queries)
  have hcons : decide (vidpfConservationShare prg convert false gen.1 queries =
      vidpfConservationShare prg convert true gen.2 queries) = true :=
    decide_eq_true (vidpf_conservationShare_honest prg convert nodeHash s₀ s₁ m.attr m.weight
      queries)
  have hw : vidpfRootWeightShare prg convert false gen.1 +
      vidpfRootWeightShare prg convert true gen.2 = m.weight :=
    vidpf_rootWeightShare_correct prg convert nodeHash s₀ s₁ m.attr (fun _ => m.weight)
  have hdec : flp.decide r.val (flp.query r.val
      (vidpfRootWeightShare prg convert false gen.1 + vidpfRootWeightShare prg convert true gen.2)
      (π₀ + (π - π₀))) = true := by
    rw [hw, add_sub_cancel]
    exact flp.decide_query_of_mem_support_prove hm hπ r.val
  have hrun := mastic_runPrep_eq prg convert nodeHash proofHash flp r queries ⟨gen.1.pub⟩
    (Fin.cases ⟨s₀, π₀⟩ (fun _ => ⟨s₁, π - π₀⟩))
  have hout (j : Fin 2) :
      ((masticVDAF prg convert nodeHash proofHash flp).runPrep r queries () ⟨gen.1.pub⟩
        (Fin.cases ⟨s₀, π₀⟩ (fun _ => ⟨s₁, π - π₀⟩))).outShares j =
        some (queries.map fun q => vidpfEvalLevel prg convert (decide (j = 1))
          ⟨(Fin.cases ⟨s₀, π₀⟩ (fun _ => ⟨s₁, π - π₀⟩) j : MasticInputShare F κ numMul).vidpfSeed,
            gen.1.pub⟩ q.path q.level) := by
    rw [hrun]; dsimp only
    simp only [Fin.cases_zero]
    change (if (vidpfVerify prg nodeHash proofHash gen.1 gen.2 (vidpfClosureQueries queries) &&
      decide (vidpfConservationShare prg convert false gen.1 queries =
        vidpfConservationShare prg convert true gen.2 queries) &&
      flp.decide r.val (flp.query r.val
        (vidpfRootWeightShare prg convert false gen.1 + vidpfRootWeightShare prg convert true gen.2)
        (π₀ + (π - π₀)))) = true then _ else _) = _
    rw [htag, hcons, hdec]; rfl
  refine ⟨_, _, hout 0, hout 1, List.length_map _, List.length_map _, ?_⟩
  clear htag hcons hdec hrun hout
  simp only [addVecList]
  induction queries with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨vidpf_evalLevel_correct_of_seeds prg convert nodeHash s₀ s₁ m.attr q.path
      (fun _ => m.weight) q.level, ih⟩

private theorem mastic_runBatchPrep_support
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul) (r : flp.Challenge) (queries : List (VIDPFQuery (n + 1))) :
    ∀ (reports : List (VDAF.Report (MasticMeasurement F (n + 1) inputLen) Unit)),
      (∀ rep ∈ reports, flp.circuit.Valid rep.measurement.weight) →
      ∀ trace ∈ (ProbComp.eval
        ((masticVDAF prg convert nodeHash proofHash flp).runBatchPrep ∅ r queries reports)).support,
        trace.allReportsAccepted = true ∧
        (∀ j : Fin 2, (sumVecLists queries.length (trace.outShares j)).length = queries.length) ∧
        addVecList (sumVecLists queries.length (trace.outShares 0))
          (sumVecLists queries.length (trace.outShares 1)) =
          masticAggFn queries (reports.map VDAF.Report.measurement)
  | [], _, trace, hsupp => by
      supp_cases hsupp [VDAF.runBatchPrep]
      refine ⟨rfl, fun _ => by simp only [sumVecLists, List.foldr_nil, List.length_replicate], ?_⟩
      simp only [masticAggFn, sumVecLists, List.map_nil, List.foldr_nil]
      simpa only [List.length_replicate] using
        addVecList_zero_right (List.replicate queries.length (0 : Fin inputLen → F))
  | rep :: rest, hvalid, trace, hsupp => by
      have hrep := hvalid rep List.mem_cons_self
      have hrest := fun r' hr' => hvalid r' (List.mem_cons_of_mem rep hr')
      supp_cases hsupp [VDAF.runBatchPrep] with ⟨sh, hsh, tail, htail, rfl⟩
      have ⟨o₀, o₁, ho₀, ho₁, hlen₀, hlen₁, hadd⟩ :=
        mastic_shard_support_valid prg convert nodeHash proofHash flp r queries hrep hsh
      have ⟨haccT, hlenT, hsumT⟩ :=
        mastic_runBatchPrep_support prg convert nodeHash proofHash flp r queries rest hrest tail
          htail
      have hall : ((masticVDAF prg convert nodeHash proofHash flp).runPrep r queries ()
          sh.publicShare sh.inputShares).allAccepted = true := by
        simp only [VDAF.PrepTranscript.allAccepted, decide_eq_true_eq]
        intro j; fin_cases j <;> simp [ho₀, ho₁]
      have hnonce : rep.nonce = () := rfl
      have hfold : ∀ a b c d : List (Fin inputLen → F),
          addVecList (addVecList a b) (addVecList c d) =
            addVecList (addVecList a c) (addVecList b d) := fun a b c d => by
        rw [addVecList_assoc, ← addVecList_assoc b c, addVecList_comm b c, addVecList_assoc c,
          ← addVecList_assoc]
      refine ⟨by simp only [hnonce, hall, haccT, Bool.and_self], fun j => ?_, ?_⟩
      · fin_cases j
        · have h0 := hlenT 0
          simp only [Fin.zero_eta, hnonce, ho₀, sumVecLists, List.foldr_cons, addVecList,
            List.length_zipWith, hlen₀] at h0 ⊢
          rw [h0, min_self]
        · have h1 := hlenT 1
          simp only [Fin.mk_one, hnonce, ho₁, sumVecLists, List.foldr_cons, addVecList,
            List.length_zipWith, hlen₁] at h1 ⊢
          rw [h1, min_self]
      · simp only [hnonce, ho₀, ho₁, List.map_cons, masticAggFn, sumVecLists, List.foldr_cons]
        rw [hfold, hadd]
        simpa only [masticAggFn, sumVecLists] using congrArg (addVecList _) hsumT

/-- **Exact honest-run correctness for Mastic VDAF (`masticVDAF`):** for every query list
`queries` and every batch of valid Mastic measurements (`flp.circuit.Valid m.weight`), honest
VIDPF+FLP sharding, 1-round preparation, aggregation, and unsharding recover `masticAggFn` with
exact probability `1`. -/
theorem mastic_correct
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul) :
    (masticVDAF (n := n) prg convert nodeHash proofHash flp).IsCorrect
      (fun _ m => flp.circuit.Valid m.weight) masticAggFn := by
  intro queries reports hvalid
  simp only [VDAF.runHonestBatch, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun trace hsupp => ?_
  have ⟨hacc, hlen, hsum⟩ :=
    mastic_runBatchPrep_support prg convert nodeHash proofHash flp r queries reports hvalid trace
      hsupp
  simp only [hacc, ↓reduceIte, masticVDAF, hlen 0, hlen 1, beq_self_eq_true, Bool.and_self, hsum,
    ProbComp.eval_pure]

end MasticScheme

-- Positive and negative/boundary witnesses for `masticVDAF.unshard` length validation:
-- matching-length `aggShares` sum pointwise, while empty, short/mismatched, and overlong
-- `aggShares` are rejected with `none` rather than silently truncated.
private example [Fact (Nat.Prime 7)] :
    let flp : FLP (ZMod 7) 1 1 :=
      { circuit := prio3CountCircuit (ZMod 7)
        pts := ![0, 1]
        pts_injective := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all }
    let prg : VIDPFPRG 1 :=
      { tree := ⟨fun s => ((s, false), (s, false))⟩, outPad := id, proofPad := id }
    let conv : BitString 1 → (Fin 1 → ZMod 7) := fun s _ => if s 0 then 1 else 0
    let v := masticVDAF (n := 0) prg conv (fun _ o _ => o) id flp
    let qs : List (VIDPFQuery 1) := [⟨0, fun _ => false⟩, ⟨0, fun _ => true⟩]
    let u0 : Fin 1 → ZMod 7 := fun _ => 2
    let u1 : Fin 1 → ZMod 7 := fun _ => 3
    let v0 : Fin 1 → ZMod 7 := fun _ => 4
    let v1 : Fin 1 → ZMod 7 := fun _ => 1
    v.unshard qs ![[u0, u1], [v0, v1]] 1 = some [u0 + v0, u1 + v1] ∧
    v.unshard qs ![[], [v0, v1]] 1 = none ∧
    v.unshard qs ![[u0], [v0, v1]] 1 = none ∧
    v.unshard qs ![[u0, u1, u0], [v0, v1, v0]] 1 = none := by
  intro flp prg conv v qs u0 u1 v0 v1
  refine ⟨by simp [v, masticVDAF, qs, addVecList], by simp [v, masticVDAF, qs],
    by simp [v, masticVDAF, qs], by simp [v, masticVDAF, qs]⟩

end Cslib.Crypto.Protocols.DAP
