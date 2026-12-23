/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.SLHDSA.XMSS.PublicKeyFromSignature

/-!
# FIPS 205 hypertree signature verification

This module implements FIPS 205, Section 7.2, Algorithm 13 (`ht_verify`) over `d` layers of
`XMSS.Signature`, together with the Section 7.1 Figure 13 byte equivalence of exact length
`(h + d * len) * n` (`signatureBytesEquiv`).

Algorithm 13 initializes `ADRS` to 32 zero bytes with tree address `idx_tree` (lines 1--2),
reconstructs the bottom-layer XMSS root from message `M` using `XMSS.xmssPkFromSig` (lines 3--4),
and for each higher layer `j = 1, ..., d - 1` slices the low `h'` bits of `idx_tree` as the new
`idx_leaf`, shifts `idx_tree` right by `h'` bits, updates `layerAddress` and `treeAddress`, and
calls `XMSS.xmssPkFromSig` on the previous layer's root (lines 5--12). Verification returns `true`
iff the top-layer root equals `PK.root` (lines 13--17).

`layerTreeIndex_eq` and `layerAddress_eq` prove the closed-form quotient and address invariants,
`layerTreeIndex_top` proves that the top layer `d - 1` always addresses tree `0`, and
`layerAddress_fitsCompressed` proves that every hypertree address fits in the compressed SHA2
address format without truncation. `layerRoot_eq_treeRoot` and `htVerify_eq_true_of_validPath`
establish exact hypertree root-recovery correctness over an abstract hypertree of Algorithm 9
XMSS trees.

This module does not implement hypertree signing (Algorithm 12), XMSS or WOTS+ key generation or
signing (Algorithms 6, 7, 9, 10), FORS, top-level SLH-DSA digest slicing or signing/verification,
security reductions, or machine/circuit costs (#4987). Hand-written call ledgers are excluded per
the scope decision on #5623.

## Main definitions

* `Cslib.Crypto.SLHDSA.Hypertree.Signature`: a `d`-layer sequence of XMSS signatures.
* `Cslib.Crypto.SLHDSA.Hypertree.signatureBytesEquiv`: the Section 7.1 Figure 13 byte layout of
  exact length `(h + d * len) * n`.
* `Cslib.Crypto.SLHDSA.Hypertree.TreeIndex`: the `(h - h')`-bit bottom-layer tree index.
* `Cslib.Crypto.SLHDSA.Hypertree.layerTreeIndex`, `Cslib.Crypto.SLHDSA.Hypertree.layerLeafIndex`,
  `Cslib.Crypto.SLHDSA.Hypertree.layerAddress`: Algorithm 13's per-layer state evolution.
* `Cslib.Crypto.SLHDSA.Hypertree.layerRoot`, `Cslib.Crypto.SLHDSA.Hypertree.htRoot`,
  `Cslib.Crypto.SLHDSA.Hypertree.htVerify`: FIPS 205 Algorithm 13.
* `Cslib.Crypto.SLHDSA.Hypertree.htTreeRoot`: the top-layer root of an abstract hypertree of
  Algorithm 9 XMSS trees.

## Main results

* `Cslib.Crypto.SLHDSA.Hypertree.signatureBytesEquiv_apply_wots`,
  `Cslib.Crypto.SLHDSA.Hypertree.signatureBytesEquiv_apply_authentication`,
  `Cslib.Crypto.SLHDSA.Hypertree.signatureBytesEquiv_symm_wots`,
  `Cslib.Crypto.SLHDSA.Hypertree.signatureBytesEquiv_symm_authentication`: exact FIPS 205
  Section 7.1 Figure 13 byte offsets for every layer's WOTS+ blocks and authentication nodes.
* `Cslib.Crypto.SLHDSA.Hypertree.layerTreeIndex_eq`,
  `Cslib.Crypto.SLHDSA.Hypertree.layerTreeIndex_top`: exact quotient evolution and top-layer tree
  index zero.
* `Cslib.Crypto.SLHDSA.Hypertree.layerAddress_eq`,
  `Cslib.Crypto.SLHDSA.Hypertree.layerAddress_fitsCompressed`: closed-form layer/tree address and
  SHA2 compressed-address injectivity bound.
* `Cslib.Crypto.SLHDSA.Hypertree.layerRoot_eq_treeRoot`,
  `Cslib.Crypto.SLHDSA.Hypertree.htVerify_eq_true_of_validPath`: exact hypertree root-recovery
  correctness over an abstract hypertree of Algorithm 9 trees.

## References

* [NIST, *Stateless Hash-Based Digital Signature Standard*, Table 2, Section 7, Sections 7.1--7.2,
  Figure 13 and Algorithm 13][NISTFIPS205]
-/

public section

namespace Cslib.Crypto.SLHDSA.Hypertree

open Cslib.BitString Cslib.Crypto Cslib.Crypto.SLHDSA

/-- A FIPS 205 hypertree signature (Section 7.1, Figure 13): `d` XMSS signatures ordered from
layer `0` (bottom) to layer `d - 1` (top). -/
abbrev Signature (p : SecurityBytes) (shape : ParameterShape) :=
  Fin (ParameterShape.layers p shape) → XMSS.Signature p shape

/-- One XMSS signature is equivalent to `len + h'` consecutive `n`-byte blocks: the WOTS+
signature followed by the `h'` authentication-path nodes (FIPS 205, Figure 11). -/
@[expose] def xmssSignatureBlocksEquiv (p : SecurityBytes) (shape : ParameterShape) :
    XMSS.Signature p shape ≃
      (Fin (WOTS.len p + ParameterShape.xmssHeight p shape) → NBytes p) where
  toFun sig k := (finSumFinEquiv.symm k).elim sig.wots sig.authentication
  invFun f :=
    { wots := fun i => f (finSumFinEquiv (Sum.inl i))
      authentication := fun j => f (finSumFinEquiv (Sum.inr j)) }
  left_inv sig := by
    cases sig
    simp only [XMSS.Signature.mk.injEq]
    constructor <;> funext i <;> simp
  right_inv f := by
    funext k
    rcases hk : finSumFinEquiv.symm k with i | j
    · have hk' : k = finSumFinEquiv (Sum.inl i) := (finSumFinEquiv.symm_apply_eq).mp hk
      simp [hk']
    · have hk' : k = finSumFinEquiv (Sum.inr j) := (finSumFinEquiv.symm_apply_eq).mp hk
      simp [hk']

/-- Total number of `n`-byte blocks across all `d` XMSS layers of a hypertree signature. -/
theorem htSignature_blocks_eq (p : SecurityBytes) (shape : ParameterShape) :
    ParameterShape.layers p shape * (WOTS.len p + ParameterShape.xmssHeight p shape) =
      ParameterShape.totalHeight p shape + ParameterShape.layers p shape * WOTS.len p := by
  rw [Nat.mul_add, Nat.add_comm, ParameterShape.totalHeight_eq_layers_mul_xmssHeight]

/-- Canonical Section 7.1 Figure 13 byte representation of a hypertree signature: exactly
`(h + d * len) * n` bytes, concatenating layers `0, ..., d - 1` in order, with each layer storing
its `len` WOTS+ blocks followed by its `h'` authentication nodes. -/
@[expose] def signatureBytesEquiv (p : SecurityBytes) (shape : ParameterShape) :
    Signature p shape ≃
      FixedBytes ((ParameterShape.totalHeight p shape +
        ParameterShape.layers p shape * WOTS.len p) * p.count) :=
  (Equiv.piCongrRight fun _ => xmssSignatureBlocksEquiv p shape).trans
    (Equiv.curry _ _ _).symm
    |>.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))
    |>.trans (Equiv.arrowCongr (finCongr (htSignature_blocks_eq p shape)) (Equiv.refl _))
    |>.trans blocksEquiv.symm

private theorem signatureBytesEquiv_apply_block {p : SecurityBytes} {shape : ParameterShape}
    (sig : Signature p shape)
    (j : Fin (ParameterShape.layers p shape))
    (u : Fin (WOTS.len p + ParameterShape.xmssHeight p shape)) (b : Fin p.count)
    (idx : Fin ((ParameterShape.totalHeight p shape +
      ParameterShape.layers p shape * WOTS.len p) * p.count))
    (hidx : idx.val =
      (j.val * (WOTS.len p + ParameterShape.xmssHeight p shape) + u.val) * p.count + b.val) :
    signatureBytesEquiv p shape sig idx = xmssSignatureBlocksEquiv p shape (sig j) u b := by
  let blk : Fin (ParameterShape.totalHeight p shape + ParameterShape.layers p shape * WOTS.len p) :=
    finCongr (htSignature_blocks_eq p shape) (finProdFinEquiv (j, u))
  have hpos : idx = finProdFinEquiv (blk, b) := by
    apply Fin.ext
    rw [hidx]
    simp only [blk, finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast]
    ring
  rw [hpos]
  simp only [signatureBytesEquiv, Equiv.trans_apply, blocksEquiv_symm_apply,
    Equiv.symm_apply_apply, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, blk,
    Equiv.curry_symm_apply, Function.uncurry_apply_pair, Equiv.piCongrRight_apply, Pi.map_apply]

/-- **FIPS 205 Section 7.1 Figure 13 WOTS+ byte offset**: byte `b` of layer `j`'s WOTS+ block `i`
appears at exact byte offset `(j * (len + h') + i) * n + b` in `signatureBytesEquiv p shape sig`. -/
theorem signatureBytesEquiv_apply_wots {p : SecurityBytes} {shape : ParameterShape}
    (sig : Signature p shape)
    (j : Fin (ParameterShape.layers p shape))
    (i : Fin (WOTS.len p)) (b : Fin p.count)
    (idx : Fin ((ParameterShape.totalHeight p shape +
      ParameterShape.layers p shape * WOTS.len p) * p.count))
    (hidx : idx.val =
      (j.val * (WOTS.len p + ParameterShape.xmssHeight p shape) + i.val) * p.count + b.val) :
    signatureBytesEquiv p shape sig idx = (sig j).wots i b := by
  have hblk := signatureBytesEquiv_apply_block sig j (finSumFinEquiv (Sum.inl i)) b idx (by
    simpa only [finSumFinEquiv_apply_left, Fin.val_castAdd] using hidx)
  simpa only [xmssSignatureBlocksEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
    Sum.elim_inl] using hblk

/-- **FIPS 205 Section 7.1 Figure 13 authentication-path byte offset**: byte `b` of layer `j`'s
authentication node `k` appears at exact byte offset `(j * (len + h') + len + k) * n + b` in
`signatureBytesEquiv p shape sig`. -/
theorem signatureBytesEquiv_apply_authentication {p : SecurityBytes} {shape : ParameterShape}
    (sig : Signature p shape)
    (j : Fin (ParameterShape.layers p shape))
    (k : Fin (ParameterShape.xmssHeight p shape)) (b : Fin p.count)
    (idx : Fin ((ParameterShape.totalHeight p shape +
      ParameterShape.layers p shape * WOTS.len p) * p.count))
    (hidx : idx.val =
      (j.val * (WOTS.len p + ParameterShape.xmssHeight p shape) + WOTS.len p + k.val) * p.count +
        b.val) :
    signatureBytesEquiv p shape sig idx = (sig j).authentication k b := by
  have hblk := signatureBytesEquiv_apply_block sig j (finSumFinEquiv (Sum.inr k)) b idx (by
    simpa only [finSumFinEquiv_apply_right, Fin.val_natAdd, Nat.add_assoc] using hidx)
  simpa only [xmssSignatureBlocksEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
    Sum.elim_inr] using hblk

/-- Inverse FIPS 205 Figure 13 WOTS+ decoding: decoding `bytes` recovers byte `b` of layer `j`'s
WOTS+ block `i` from exact byte offset `(j * (len + h') + i) * n + b`. -/
theorem signatureBytesEquiv_symm_wots {p : SecurityBytes} {shape : ParameterShape}
    (bytes : FixedBytes ((ParameterShape.totalHeight p shape +
      ParameterShape.layers p shape * WOTS.len p) * p.count))
    (j : Fin (ParameterShape.layers p shape))
    (i : Fin (WOTS.len p)) (b : Fin p.count)
    (idx : Fin ((ParameterShape.totalHeight p shape +
      ParameterShape.layers p shape * WOTS.len p) * p.count))
    (hidx : idx.val =
      (j.val * (WOTS.len p + ParameterShape.xmssHeight p shape) + i.val) * p.count + b.val) :
    ((signatureBytesEquiv p shape).symm bytes j).wots i b = bytes idx := by
  have h := signatureBytesEquiv_apply_wots ((signatureBytesEquiv p shape).symm bytes) j i b idx hidx
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- Inverse FIPS 205 Figure 13 authentication-path decoding: decoding `bytes` recovers byte `b` of
layer `j`'s authentication node `k` from exact byte offset `(j * (len + h') + len + k) * n + b`. -/
theorem signatureBytesEquiv_symm_authentication {p : SecurityBytes} {shape : ParameterShape}
    (bytes : FixedBytes ((ParameterShape.totalHeight p shape +
      ParameterShape.layers p shape * WOTS.len p) * p.count))
    (j : Fin (ParameterShape.layers p shape))
    (k : Fin (ParameterShape.xmssHeight p shape)) (b : Fin p.count)
    (idx : Fin ((ParameterShape.totalHeight p shape +
      ParameterShape.layers p shape * WOTS.len p) * p.count))
    (hidx : idx.val =
      (j.val * (WOTS.len p + ParameterShape.xmssHeight p shape) + WOTS.len p + k.val) * p.count +
        b.val) :
    ((signatureBytesEquiv p shape).symm bytes j).authentication k b = bytes idx := by
  have h := signatureBytesEquiv_apply_authentication
    ((signatureBytesEquiv p shape).symm bytes) j k b idx hidx
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- The `(h - h')`-bit index of the bottom-layer XMSS tree (`idx_tree` in FIPS 205 Section 7.2).
The lowest layer contains `2^(h - h')` XMSS trees. -/
abbrev TreeIndex (p : SecurityBytes) (shape : ParameterShape) :=
  Fin (2 ^ (ParameterShape.totalHeight p shape - ParameterShape.xmssHeight p shape))

/-- The tree index at `layer` in FIPS 205 Algorithm 13, obtained by shifting `idxTree` right by
`h'` bits once per layer step (line 7). -/
@[expose] def layerTreeIndex {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) : ℕ → ℕ
  | 0 => idxTree.val
  | layer + 1 => layerTreeIndex idxTree layer / 2 ^ ParameterShape.xmssHeight p shape

/-- After `layer` steps, the Algorithm 13 tree index is `⌊idxTree / 2^(layer * h')⌋`. -/
theorem layerTreeIndex_eq {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) (layer : ℕ) :
    layerTreeIndex idxTree layer =
      idxTree.val / 2 ^ (layer * ParameterShape.xmssHeight p shape) := by
  induction layer with
  | zero => simp [layerTreeIndex]
  | succ layer ih =>
      simp only [layerTreeIndex, ih, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_mul,
        Nat.one_mul]

/-- Every Algorithm 13 tree index fits in the 64-bit compressed SHA2 tree field. -/
theorem layerTreeIndex_lt_two_pow_64 {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) (layer : ℕ) :
    layerTreeIndex idxTree layer < 2 ^ 64 := by
  rw [layerTreeIndex_eq]
  exact (Nat.div_le_self _ _).trans_lt (idxTree.isLt.trans_le
    (Nat.pow_le_pow_right (by decide) (ParameterShape.totalHeight_sub_xmssHeight_le_64 p shape)))

/-- At the top layer `d - 1`, the Algorithm 13 tree index is always `0` (the unique root tree). -/
theorem layerTreeIndex_top {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) :
    layerTreeIndex idxTree (ParameterShape.layers p shape - 1) = 0 := by
  rw [layerTreeIndex_eq]
  apply Nat.div_eq_of_lt
  have hmul : (ParameterShape.layers p shape - 1) * ParameterShape.xmssHeight p shape =
      ParameterShape.totalHeight p shape - ParameterShape.xmssHeight p shape := by
    rw [Nat.sub_mul, Nat.one_mul, ← ParameterShape.totalHeight_eq_layers_mul_xmssHeight]
  rw [hmul]
  exact idxTree.isLt

/-- The 12-byte `TreeAddress` used by Algorithm 13 at `layer`. -/
@[expose] def layerTreeAddress {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) (layer : ℕ) : TreeAddress :=
  ⟨layerTreeIndex idxTree layer,
    (layerTreeIndex_lt_two_pow_64 idxTree layer).trans (by decide)⟩

/-- At the top layer `d - 1`, the Algorithm 13 tree address is `0`. -/
@[simp] theorem layerTreeAddress_top {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) :
    layerTreeAddress idxTree (ParameterShape.layers p shape - 1) = 0 :=
  Fin.ext (layerTreeIndex_top idxTree)

/-- The XMSS leaf index used by Algorithm 13 at `layer`: `idxLeaf` at layer `0` (line 4), and
`idx_tree mod 2^{h'}` before shifting at each layer `j + 1` (line 6). -/
@[expose] def layerLeafIndex {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape) :
    ℕ → XMSS.LeafIndex p shape
  | 0 => idxLeaf
  | layer + 1 =>
      ⟨layerTreeIndex idxTree layer % 2 ^ ParameterShape.xmssHeight p shape,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The Algorithm 13 address passed to `XMSS.xmssPkFromSig` at `layer`.

Lines 1--2 initialize `ADRS` to 32 zero bytes (`Address.wotsHash 0 0 0 0 0`) and set the tree
address to `idxTree`. Lines 8--9 update the layer address to `j` and the tree address to the
shifted `idx_tree` in that order. -/
def layerAddress {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) :
    (layer : ℕ) → layer < ParameterShape.layers p shape → Address
  | 0, _ => (Address.wotsHash 0 0 0 0 0).setTreeAddress (layerTreeAddress idxTree 0)
  | layer + 1, hlayer =>
      ((layerAddress idxTree layer (Nat.lt_of_succ_lt hlayer)).setLayerAddress
        ⟨layer + 1,
          (hlayer.trans (ParameterShape.layers_lt_256 p shape)).trans (by decide)⟩).setTreeAddress
        (layerTreeAddress idxTree (layer + 1))

/-- At `layer`, the Algorithm 13 address has layer `layer`, tree `layerTreeAddress idxTree layer`,
and zero type/payload words. -/
theorem layerAddress_eq {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) (layer : ℕ)
    (hlayer : layer < ParameterShape.layers p shape) :
    layerAddress idxTree layer hlayer =
      Address.wotsHash
        ⟨layer, (hlayer.trans (ParameterShape.layers_lt_256 p shape)).trans (by decide)⟩
        (layerTreeAddress idxTree layer) 0 0 0 := by
  induction layer with
  | zero => rfl
  | succ layer ih =>
      change ((layerAddress idxTree layer _).setLayerAddress _).setTreeAddress _ = _
      rw [ih (Nat.lt_of_succ_lt hlayer)]
      rfl

/-- Every address constructed by FIPS 205 Algorithm 13 fits in the 22-byte compressed SHA2 address
format without overflow. -/
theorem layerAddress_fitsCompressed {p : SecurityBytes} {shape : ParameterShape}
    (idxTree : TreeIndex p shape) (layer : ℕ)
    (hlayer : layer < ParameterShape.layers p shape) :
    (layerAddress idxTree layer hlayer).FitsCompressed := by
  rw [layerAddress_eq]
  exact ⟨hlayer.trans (ParameterShape.layers_lt_256 p shape),
    layerTreeIndex_lt_two_pow_64 idxTree layer⟩

/-- The candidate XMSS root `node` computed by FIPS 205 Algorithm 13 after processing `layer`
(lines 3--4 for layer `0`, lines 10--11 for layers `1, ..., d - 1`). -/
def layerRoot (family : HashFamily) {p : SecurityBytes} {shape : ParameterShape}
    (M : WOTS.Message p) (sig : Signature p shape) (publicSeed : NBytes p)
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape) :
    (layer : ℕ) → layer < ParameterShape.layers p shape → NBytes p
  | 0, h0 =>
      XMSS.xmssPkFromSig family idxLeaf (sig ⟨0, h0⟩) M publicSeed
        (layerAddress idxTree 0 h0)
  | layer + 1, hlayer =>
      XMSS.xmssPkFromSig family
        (layerLeafIndex idxTree idxLeaf (layer + 1))
        (sig ⟨layer + 1, hlayer⟩)
        (layerRoot family M sig publicSeed idxTree idxLeaf layer (Nat.lt_of_succ_lt hlayer))
        publicSeed
        (layerAddress idxTree (layer + 1) hlayer)

/-- Layer `0` of Algorithm 13 reconstructs the bottom XMSS root from message `M` (lines 1--4). -/
theorem layerRoot_zero (family : HashFamily) {p : SecurityBytes} {shape : ParameterShape}
    (M : WOTS.Message p) (sig : Signature p shape) (publicSeed : NBytes p)
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape)
    (h0 : 0 < ParameterShape.layers p shape) :
    layerRoot family M sig publicSeed idxTree idxLeaf 0 h0 =
      XMSS.xmssPkFromSig family idxLeaf (sig ⟨0, h0⟩) M publicSeed
        (layerAddress idxTree 0 h0) :=
  (rfl)

/-- Layer `layer + 1` of Algorithm 13 calls `XMSS.xmssPkFromSig` on the previous layer's root
(lines 6--11). -/
theorem layerRoot_succ (family : HashFamily) {p : SecurityBytes} {shape : ParameterShape}
    (M : WOTS.Message p) (sig : Signature p shape) (publicSeed : NBytes p)
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape)
    (layer : ℕ) (hlayer : layer + 1 < ParameterShape.layers p shape) :
    layerRoot family M sig publicSeed idxTree idxLeaf (layer + 1) hlayer =
      XMSS.xmssPkFromSig family
        (layerLeafIndex idxTree idxLeaf (layer + 1))
        (sig ⟨layer + 1, hlayer⟩)
        (layerRoot family M sig publicSeed idxTree idxLeaf layer (Nat.lt_of_succ_lt hlayer))
        publicSeed
        (layerAddress idxTree (layer + 1) hlayer) :=
  (rfl)

/-- The top-layer candidate root produced by FIPS 205 Algorithm 13 after all `d` layers. -/
def htRoot (family : HashFamily) {p : SecurityBytes} {shape : ParameterShape}
    (M : WOTS.Message p) (sig : Signature p shape) (publicSeed : NBytes p)
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape) : NBytes p :=
  layerRoot family M sig publicSeed idxTree idxLeaf
    (ParameterShape.layers p shape - 1)
    (Nat.sub_lt (ParameterShape.layers_pos p shape) (by decide))

/-- FIPS 205 Section 7.2, Algorithm 13 (`ht_verify`): reconstruct the top-layer XMSS root across
all `d` layers and compare it with `pkRoot` (lines 13--17). -/
def htVerify (family : HashFamily) {p : SecurityBytes} {shape : ParameterShape}
    (M : WOTS.Message p) (sig : Signature p shape) (publicSeed : NBytes p)
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape)
    (pkRoot : NBytes p) : Bool :=
  decide (htRoot family M sig publicSeed idxTree idxLeaf = pkRoot)

/-- Algorithm 13 accepts iff its reconstructed top-layer root equals `pkRoot`. -/
theorem htVerify_eq_true_iff (family : HashFamily) {p : SecurityBytes} {shape : ParameterShape}
    (M : WOTS.Message p) (sig : Signature p shape) (publicSeed : NBytes p)
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape)
    (pkRoot : NBytes p) :
    htVerify family M sig publicSeed idxTree idxLeaf pkRoot = true ↔
      htRoot family M sig publicSeed idxTree idxLeaf = pkRoot := by
  simp only [htVerify, decide_eq_true_eq]

/-- The public root of an abstract hypertree of Algorithm 9 XMSS trees: the root of the unique
top-layer tree `(d - 1, 0)`. -/
def htTreeRoot (family : HashFamily) {p : SecurityBytes} {shape : ParameterShape}
    (leaves : Fin (ParameterShape.layers p shape) → TreeAddress →
      XMSS.LeafIndex p shape → NBytes p)
    (publicSeed : NBytes p) : NBytes p :=
  XMSS.treeRoot family
    (leaves ⟨ParameterShape.layers p shape - 1,
      Nat.sub_lt (ParameterShape.layers_pos p shape) (by decide)⟩ 0)
    publicSeed
    (Address.wotsHash
      ⟨ParameterShape.layers p shape - 1,
        ((Nat.sub_lt (ParameterShape.layers_pos p shape) (by decide)).trans
          (ParameterShape.layers_lt_256 p shape)).trans (by decide)⟩
      0 0 0 0)

/-- Exact layer-by-layer root recovery of Algorithm 13 over an abstract hypertree of Algorithm 9
XMSS trees.

If at layer `0` the bottom XMSS signature reconstructs leaf `idxLeaf` on message `M` with its
sibling path, and at every higher layer `j + 1` the XMSS signature reconstructs leaf
`layerLeafIndex idxTree idxLeaf (j + 1)` on the layer-`j` tree root with its sibling path, then
`layerRoot` at every layer `j < d` equals the Algorithm 9 root of tree `(j, layerTreeAddress j)`. -/
theorem layerRoot_eq_treeRoot (family : HashFamily) {p : SecurityBytes} {shape : ParameterShape}
    (leaves : Fin (ParameterShape.layers p shape) → TreeAddress →
      XMSS.LeafIndex p shape → NBytes p)
    (M : WOTS.Message p) (sig : Signature p shape) (publicSeed : NBytes p)
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape)
    (h0leaf : WOTS.wotsPkFromSig family (sig ⟨0, ParameterShape.layers_pos p shape⟩).wots M
      publicSeed
      (((layerAddress idxTree 0 (ParameterShape.layers_pos p shape)).setTypeAndClear
          .wotsHash).setKeyPairAddress
        (idxLeaf.castLE (ParameterShape.two_pow_xmssHeight_le p shape))) =
      leaves ⟨0, ParameterShape.layers_pos p shape⟩ (layerTreeAddress idxTree 0) idxLeaf)
    (h0auth : (sig ⟨0, ParameterShape.layers_pos p shape⟩).authentication =
      XMSS.siblingPath family
        (leaves ⟨0, ParameterShape.layers_pos p shape⟩ (layerTreeAddress idxTree 0))
        publicSeed (layerAddress idxTree 0 (ParameterShape.layers_pos p shape)) idxLeaf)
    (hstepLeaf : ∀ (j : ℕ) (hj : j + 1 < ParameterShape.layers p shape),
      WOTS.wotsPkFromSig family (sig ⟨j + 1, hj⟩).wots
        (XMSS.treeRoot family
          (leaves ⟨j, Nat.lt_of_succ_lt hj⟩ (layerTreeAddress idxTree j))
          publicSeed (layerAddress idxTree j (Nat.lt_of_succ_lt hj)))
        publicSeed
        (((layerAddress idxTree (j + 1) hj).setTypeAndClear .wotsHash).setKeyPairAddress
          ((layerLeafIndex idxTree idxLeaf (j + 1)).castLE
            (ParameterShape.two_pow_xmssHeight_le p shape))) =
        leaves ⟨j + 1, hj⟩ (layerTreeAddress idxTree (j + 1))
          (layerLeafIndex idxTree idxLeaf (j + 1)))
    (hstepAuth : ∀ (j : ℕ) (hj : j + 1 < ParameterShape.layers p shape),
      (sig ⟨j + 1, hj⟩).authentication =
        XMSS.siblingPath family
          (leaves ⟨j + 1, hj⟩ (layerTreeAddress idxTree (j + 1)))
          publicSeed (layerAddress idxTree (j + 1) hj)
          (layerLeafIndex idxTree idxLeaf (j + 1)))
    (layer : ℕ) (hlayer : layer < ParameterShape.layers p shape) :
    layerRoot family M sig publicSeed idxTree idxLeaf layer hlayer =
      XMSS.treeRoot family
        (leaves ⟨layer, hlayer⟩ (layerTreeAddress idxTree layer))
        publicSeed (layerAddress idxTree layer hlayer) := by
  induction layer with
  | zero =>
      rw [layerRoot_zero]
      exact XMSS.xmssPkFromSig_eq_treeRoot family _ idxLeaf _ M publicSeed _ h0leaf h0auth
  | succ layer ih =>
      rw [layerRoot_succ, ih (Nat.lt_of_succ_lt hlayer)]
      exact XMSS.xmssPkFromSig_eq_treeRoot family _ _ _ _ publicSeed _
        (hstepLeaf layer hlayer) (hstepAuth layer hlayer)

/-- **FIPS 205 Algorithm 13 hypertree verification correctness.** Any signature whose `d` XMSS
layers reconstruct the leaf and sibling authentication path along the active path `(idxTree,
idxLeaf)` of an abstract hypertree of Algorithm 9 trees is accepted against the hypertree's
top-layer root `htTreeRoot`. -/
theorem htVerify_eq_true_of_validPath (family : HashFamily) {p : SecurityBytes}
    {shape : ParameterShape}
    (leaves : Fin (ParameterShape.layers p shape) → TreeAddress →
      XMSS.LeafIndex p shape → NBytes p)
    (M : WOTS.Message p) (sig : Signature p shape) (publicSeed : NBytes p)
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape)
    (h0leaf : WOTS.wotsPkFromSig family (sig ⟨0, ParameterShape.layers_pos p shape⟩).wots M
      publicSeed
      (((layerAddress idxTree 0 (ParameterShape.layers_pos p shape)).setTypeAndClear
          .wotsHash).setKeyPairAddress
        (idxLeaf.castLE (ParameterShape.two_pow_xmssHeight_le p shape))) =
      leaves ⟨0, ParameterShape.layers_pos p shape⟩ (layerTreeAddress idxTree 0) idxLeaf)
    (h0auth : (sig ⟨0, ParameterShape.layers_pos p shape⟩).authentication =
      XMSS.siblingPath family
        (leaves ⟨0, ParameterShape.layers_pos p shape⟩ (layerTreeAddress idxTree 0))
        publicSeed (layerAddress idxTree 0 (ParameterShape.layers_pos p shape)) idxLeaf)
    (hstepLeaf : ∀ (j : ℕ) (hj : j + 1 < ParameterShape.layers p shape),
      WOTS.wotsPkFromSig family (sig ⟨j + 1, hj⟩).wots
        (XMSS.treeRoot family
          (leaves ⟨j, Nat.lt_of_succ_lt hj⟩ (layerTreeAddress idxTree j))
          publicSeed (layerAddress idxTree j (Nat.lt_of_succ_lt hj)))
        publicSeed
        (((layerAddress idxTree (j + 1) hj).setTypeAndClear .wotsHash).setKeyPairAddress
          ((layerLeafIndex idxTree idxLeaf (j + 1)).castLE
            (ParameterShape.two_pow_xmssHeight_le p shape))) =
        leaves ⟨j + 1, hj⟩ (layerTreeAddress idxTree (j + 1))
          (layerLeafIndex idxTree idxLeaf (j + 1)))
    (hstepAuth : ∀ (j : ℕ) (hj : j + 1 < ParameterShape.layers p shape),
      (sig ⟨j + 1, hj⟩).authentication =
        XMSS.siblingPath family
          (leaves ⟨j + 1, hj⟩ (layerTreeAddress idxTree (j + 1)))
          publicSeed (layerAddress idxTree (j + 1) hj)
          (layerLeafIndex idxTree idxLeaf (j + 1))) :
    htVerify family M sig publicSeed idxTree idxLeaf
      (htTreeRoot family leaves publicSeed) = true := by
  rw [htVerify_eq_true_iff, htRoot,
    layerRoot_eq_treeRoot family leaves M sig publicSeed idxTree idxLeaf
      h0leaf h0auth hstepLeaf hstepAuth,
    htTreeRoot]
  have htop := layerTreeAddress_top idxTree
  have hadrs := layerAddress_eq idxTree (ParameterShape.layers p shape - 1)
    (Nat.sub_lt (ParameterShape.layers_pos p shape) (by decide))
  rw [htop] at hadrs ⊢
  rw [hadrs]

end Cslib.Crypto.SLHDSA.Hypertree
