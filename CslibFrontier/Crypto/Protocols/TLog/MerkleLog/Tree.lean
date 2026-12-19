/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.MerkleSplit
public import CslibFrontier.Init

/-!
# Unpadded RFC 6962 Merkle Tree Hashing and Tiled Subtrees

This module formalizes unpadded RFC 6962 Merkle Tree Hashing (`MTH`) with domain separation,
deterministic tree-root collision extraction ([RFC6962], Section 2.1), and exact equivalence with
height-`tileHeight` tiled subtree hashing including partial rightmost tiles ([C2SPTLogTiles]).
Inclusion proofs, append-only consistency proofs, and their soundness reductions live in
`CslibFrontier.Crypto.Protocols.TLog.MerkleLog`, which re-exports this module.

**Contrast with `CslibFrontier.Crypto.Computational.MerkleTree`.** That module formalizes the
fixed-depth, empty-word-padded binary Merkle tree of [BonehShoup2023], Section 8.9 (padded to
`2 ^ Nat.clog 2 leaves.length` leaves, without leaf/interior domain separation, without
append-only consistency proofs, and without subtree tiling). Transparency logs in [RFC6962] and
[C2SPTLogTiles] instead split unpadded trees of arbitrary size `n ≥ 2` at the largest power of two
strictly smaller than `n`, separate empty (`[]`), leaf (`0x00 || x`), and interior
(`0x01 || l || r`) hash domains, and support static subtree tiling.

## Main definitions

* `Cslib.Crypto.Protocols.TLog.isPowerOfTwo`: decidable power-of-two test.
* `Cslib.Crypto.Protocols.TLog.leafHashInput`, `Cslib.Crypto.Protocols.TLog.nodeHashInput`,
  `Cslib.Crypto.Protocols.TLog.leafHash`, `Cslib.Crypto.Protocols.TLog.nodeHash`: RFC 6962
  Section 2.1 domain-separated leaf (`0x00`) and interior node (`0x01`) hashing.
* `Cslib.Crypto.Protocols.TLog.DigestPairInjective`: pair-concatenation injectivity on digests
  whose left or right operands match the serialized byte length of an `H`-output (subsuming both
  globally injective serializers and per-parameter fixed-length RFC 6962 `0x01 || l || r` hashes).
* `Cslib.Crypto.Protocols.TLog.mthFromHashes`, `Cslib.Crypto.Protocols.TLog.mth`: unpadded
  RFC 6962 Section 2.1 Merkle Tree Hash over pre-hashed subtree digests and over raw byte leaves.
* `Cslib.Crypto.Protocols.TLog.extractMthCollision`: explicit deterministic hash-collision
  extractor for distinct leaf lists sharing the same `mth`.
* `Cslib.Crypto.Protocols.TLog.tileEntry`, `Cslib.Crypto.Protocols.TLog.tileHashes`,
  `Cslib.Crypto.Protocols.TLog.tiledMth`: height-`tileHeight` subtree tile entries, spec-compliant
  per-tile hash slices (full and partial rightmost tiles, never hashing partial tiles into the next
  level), and multi-level tiled root reconstruction ([C2SPTLogTiles]).

## Main results

* `Cslib.Crypto.Protocols.TLog.leafHashInput_ne_nodeHashInput`,
  `Cslib.Crypto.Protocols.TLog.nodeHashInput_injective`,
  `Cslib.Crypto.Protocols.TLog.DigestPairInjective.of_injective_append`,
  `Cslib.Crypto.Protocols.TLog.DigestPairInjective.of_fixed_length`: domain separation
  between empty, leaf, and interior hash inputs and injectivity under fixed-length digests.
* `Cslib.Crypto.Protocols.TLog.extractMthCollision_spec`: any two distinct leaf lists (of equal or
  different lengths) with equal `mth` explicitly yield an `H`-collision.
* `Cslib.Crypto.Protocols.TLog.length_tileHashes_of_full`,
  `Cslib.Crypto.Protocols.TLog.length_tileHashes_rightmost`,
  `Cslib.Crypto.Protocols.TLog.tileHashes_prefix_append`: exact full and partial tile widths
  (`⌊s / B ^ l⌋ mod B`) and prefix-immutability under log append ([C2SPTLogTiles]).
* `Cslib.Crypto.Protocols.TLog.mthFromHashes_tileHashes_full`,
  `Cslib.Crypto.Protocols.TLog.tiledMth_eq_mth`: full-tile hierarchy equivalence and exact
  multi-level root reconstruction from spec-compliant partial tiles.

## References

* [B. Laurie, A. Langley, E. Kasper, *Certificate Transparency*, RFC 6962][RFC6962],
  Section 2.1.
* [Community Cryptography Specification Project, *Tiled Transparency Logs*][C2SPTLogTiles],
  "Merkle Tree" and "Partial Tiles".
-/

public section

namespace Cslib.Crypto.Protocols.TLog

/-! ### Power-of-two test -/

/-- Test whether `n` is a power of two (`∃ j, n = 2 ^ j`). -/
@[expose] def isPowerOfTwo (n : ℕ) : Bool :=
  n != 0 && (n == 2 ^ n.log2)

/-- `isPowerOfTwo n = true` holds iff `n = 2 ^ j` for some `j`. -/
theorem isPowerOfTwo_eq_true_iff {n : ℕ} : isPowerOfTwo n = true ↔ ∃ j, n = 2 ^ j := by
  simp only [isPowerOfTwo, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨n.log2, h⟩
  · rintro ⟨j, rfl⟩
    refine ⟨(Nat.two_pow_pos j).ne', ?_⟩
    rw [Nat.log2_eq_log_two, Nat.log_pow Nat.one_lt_two]

/-! ### Split-size list bounds and fueled recursion -/

/-- Taking the `largestPowerOfTwoLt l.length` prefix of `l` has exact length
`largestPowerOfTwoLt l.length`. -/
@[scoped grind =]
theorem length_take_largestPowerOfTwoLt {α : Type*} (l : List α) :
    (l.take (largestPowerOfTwoLt l.length)).length = largestPowerOfTwoLt l.length := by
  rw [List.length_take]
  cases hn : l.length with
  | zero => simp
  | succ _ => exact Nat.min_eq_left (largestPowerOfTwoLt_lt (by omega)).le

/-- For any non-empty list `l`, taking its `largestPowerOfTwoLt l.length` prefix strictly decreases
length. -/
theorem length_take_largestPowerOfTwoLt_lt {α : Type*} {l : List α} (h : 1 ≤ l.length) :
    (l.take (largestPowerOfTwoLt l.length)).length < l.length := by
  rw [length_take_largestPowerOfTwoLt]
  exact largestPowerOfTwoLt_lt h

/-- For any list `l` of length at least `2`, dropping its `largestPowerOfTwoLt l.length` prefix
strictly decreases length. -/
theorem length_drop_largestPowerOfTwoLt_lt {α : Type*} {l : List α} (h : 2 ≤ l.length) :
    (l.drop (largestPowerOfTwoLt l.length)).length < l.length := by
  rw [List.length_drop]
  have := largestPowerOfTwoLt_pos h
  omega

/-- Fuel-indexed recursion combinator applying `step` `fuel` times starting from `base`. -/
@[expose] def fuelRec {α β : Type*} (base : α → β) (step : (α → β) → α → β) : ℕ → α → β
  | 0, x => base x
  | fuel + 1, x => step (fuelRec base step fuel) x

private theorem fuelRec_eq_of_le {α β : Type*} {m : α → ℕ} {base : α → β}
    {step : (α → β) → α → β}
    (h0 : ∀ f x, m x = 0 → step f x = base x)
    (hcongr : ∀ f g x, (∀ y, m y < m x → f y = g y) → step f x = step g x) :
    ∀ (f₁ f₂ : ℕ) (x : α), m x ≤ f₁ → m x ≤ f₂ →
      fuelRec base step f₁ x = fuelRec base step f₂ x
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, x, h₁, _ => (h0 _ x (by omega)).symm
  | _ + 1, 0, x, _, h₂ => h0 _ x (by omega)
  | f₁ + 1, f₂ + 1, x, h₁, h₂ =>
    hcongr _ _ x fun y hy => fuelRec_eq_of_le h0 hcongr f₁ f₂ y (by omega) (by omega)

/-- Unfolding equation for `fuelRec` indexed by a measure `m`: if `step` agrees with `base` at
measure `0` and depends on its recursive argument only at strictly smaller measures, then
`fuelRec base step (m x) x` unfolds one step into `step`. -/
theorem fuelRec_unfold {α β : Type*} {m : α → ℕ} {base : α → β}
    {step : (α → β) → α → β}
    (h0 : ∀ f x, m x = 0 → step f x = base x)
    (hcongr : ∀ f g x, (∀ y, m y < m x → f y = g y) → step f x = step g x) (x : α) :
    fuelRec base step (m x) x = step (fun y => fuelRec base step (m y) y) x := by
  cases hm : m x with
  | zero => exact (h0 _ x hm).symm
  | succ f =>
    exact hcongr _ _ x fun y hy => fuelRec_eq_of_le h0 hcongr f (m y) y (by omega) le_rfl

/-- Unfolding equation for a measure-fueled `Nat.rec` function viewed through an evaluation map
`eval : γ → α → β`, bridging exposed `Nat.rec` definitions to `fuelRec_unfold`. -/
theorem natRec_eval_unfold {γ α β : Type*} (eval : γ → α → β) {m : α → ℕ}
    {z : γ} {s : γ → γ} {base : α → β} {step : (α → β) → α → β} (x : α)
    (hz : ∀ y, eval z y = base y) (hs : ∀ f y, eval (s f) y = step (eval f) y)
    (h0 : ∀ f y, m y = 0 → step f y = base y)
    (hcongr : ∀ f g y, (∀ w, m w < m y → f w = g w) → step f y = step g y) :
    eval (Nat.rec (motive := fun _ => γ) z (fun _ ih => s ih) (m x)) x =
      step (fun y => eval (Nat.rec (motive := fun _ => γ) z (fun _ ih => s ih) (m y)) y) x := by
  have h : ∀ n y, eval (Nat.rec (motive := fun _ => γ) z (fun _ ih => s ih) n) y =
      fuelRec base step n y := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih =>
      intro y
      change eval (s _) y = _
      rw [hs, fuelRec]
      congr 1
      funext w
      exact ih w
  rw [h, fuelRec_unfold h0 hcongr]
  simp only [h]


/-! ### Domain-separated hashing and unpadded RFC 6962 `MTH` -/

/-- RFC 6962 Section 2.1 leaf hash preimage: `0x00 || x`. -/
@[expose] def leafHashInput (x : List UInt8) : List UInt8 :=
  0x00 :: x

/-- RFC 6962 Section 2.1 interior node hash preimage: `0x01 || toBytes l || toBytes r`. -/
@[expose] def nodeHashInput {D : Type*} (toBytes : D → List UInt8) (l r : D) : List UInt8 :=
  0x01 :: (toBytes l ++ toBytes r)

/-- RFC 6962 Section 2.1 leaf hash: `H(0x00 || x)`. -/
@[expose] def leafHash {D : Type*} (H : List UInt8 → D) (x : List UInt8) : D :=
  H (leafHashInput x)

/-- RFC 6962 Section 2.1 interior node hash: `H(0x01 || toBytes l || toBytes r)`. -/
@[expose] def nodeHash {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (l r : D) : D :=
  H (nodeHashInput toBytes l r)

/-- Leaf hash preimages are non-empty, separating them from the empty-tree preimage `[]`. -/
theorem leafHashInput_ne_nil (x : List UInt8) : leafHashInput x ≠ [] :=
  List.cons_ne_nil 0x00 x

/-- Interior node hash preimages are non-empty, separating them from `[]`. -/
theorem nodeHashInput_ne_nil {D : Type*} (toBytes : D → List UInt8) (l r : D) :
    nodeHashInput toBytes l r ≠ [] :=
  List.cons_ne_nil 0x01 _

/-- Leaf hash preimages (`0x00 :: _`) are disjoint from interior node preimages (`0x01 :: _`). -/
theorem leafHashInput_ne_nodeHashInput {D : Type*} (toBytes : D → List UInt8)
    (x : List UInt8) (l r : D) : leafHashInput x ≠ nodeHashInput toBytes l r := by
  intro h
  have hbyte : (0x00 : UInt8) = 0x01 := List.head_eq_of_cons_eq h
  exact absurd hbyte (by decide)

/-- Leaf preimage framing `x ↦ 0x00 :: x` is injective. -/
theorem leafHashInput_injective : Function.Injective leafHashInput :=
  fun _ _ h => List.tail_eq_of_cons_eq h

/-- Interior node preimage framing `(l, r) ↦ 0x01 || toBytes l || toBytes r` is injective
whenever digest concatenation `(l, r) ↦ toBytes l ++ toBytes r` is injective. -/
theorem nodeHashInput_injective {D : Type*} {toBytes : D → List UInt8}
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2)) :
    Function.Injective (fun p : D × D => nodeHashInput toBytes p.1 p.2) :=
  fun _ _ h => hpair (List.tail_eq_of_cons_eq h)

/-- Pair-concatenation injectivity on pairs where either both left digests or both right digests
match the serialized byte length of an `H`-output. Holds both when `toBytes l ++ toBytes r` is
globally injective (`DigestPairInjective.of_injective_append`) and when `toBytes` is injective and
every `H`-output has the same byte length (`DigestPairInjective.of_fixed_length`), directly
covering exact RFC 6962 `0x01 || l || r` node hashing for per-parameter fixed-length hashes. -/
@[expose] def DigestPairInjective {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) : Prop :=
  ∀ ⦃l₁ r₁ l₂ r₂ : D⦄,
    ((∃ x, (toBytes l₁).length = (toBytes (H x)).length) ∧
     (∃ y, (toBytes l₂).length = (toBytes (H y)).length) ∨
     (∃ x, (toBytes r₁).length = (toBytes (H x)).length) ∧
     (∃ y, (toBytes r₂).length = (toBytes (H y)).length)) →
    toBytes l₁ ++ toBytes r₁ = toBytes l₂ ++ toBytes r₂ → l₁ = l₂ ∧ r₁ = r₂

/-- Global pair-concatenation injectivity implies `DigestPairInjective` for every hash `H`. -/
theorem DigestPairInjective.of_injective_append {D : Type*} {H : List UInt8 → D}
    {toBytes : D → List UInt8}
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2)) :
    DigestPairInjective H toBytes :=
  fun _ _ _ _ _ h => Prod.mk.inj (hpair h)

/-- An injective serializer `toBytes` together with fixed serialized byte length on `H`-outputs
implies `DigestPairInjective H toBytes` (covering exact RFC 6962 `0x01 || l || r` over any
fixed-length-per-parameter hash `H`). -/
theorem DigestPairInjective.of_fixed_length {D : Type*} {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (hlen : ∃ ℓ, ∀ x, (toBytes (H x)).length = ℓ) :
    DigestPairInjective H toBytes := by
  obtain ⟨ℓ, hℓ⟩ := hlen
  intro l₁ r₁ l₂ r₂ hmatch happ
  rcases hmatch with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ | ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · have hlen_eq : (toBytes l₁).length = (toBytes l₂).length := by rw [hx, hy, hℓ, hℓ]
    have ⟨hl, hr⟩ := List.append_inj happ hlen_eq
    exact ⟨hinj hl, hinj hr⟩
  · have hlen_eq : (toBytes r₁).length = (toBytes r₂).length := by rw [hx, hy, hℓ, hℓ]
    have htotal := congrArg List.length happ
    simp only [List.length_append] at htotal
    have ⟨hl, hr⟩ := List.append_inj happ (by omega)
    exact ⟨hinj hl, hinj hr⟩

/-- Unbundled `nodeHashInput` injectivity under `DigestPairInjective`. -/
theorem DigestPairInjective.nodeHashInput_inj {D : Type*} {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes) {l₁ r₁ l₂ r₂ : D}
    (hmatch :
      (∃ x, (toBytes l₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes l₂).length = (toBytes (H y)).length) ∨
      (∃ x, (toBytes r₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes r₂).length = (toBytes (H y)).length))
    (h : nodeHashInput toBytes l₁ r₁ = nodeHashInput toBytes l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  hpair hmatch (List.cons.inj h).2

/-- Unpadded RFC 6962 Section 2.1 Merkle tree hash over pre-hashed subtree digests: `[] ↦ H []`,
`[d] ↦ d`, and lists of length `n ≥ 2` split at `largestPowerOfTwoLt n` and combine via `nodeHash`.
-/
@[expose] def mthFromHashes {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) : D :=
  Nat.rec (motive := fun _ => List D → D)
    (fun
      | [] => H []
      | d :: _ => d)
    (fun _ ih => fun
      | [] => H []
      | [d] => d
      | d₁ :: d₂ :: rest =>
        let l := d₁ :: d₂ :: rest
        let k := largestPowerOfTwoLt l.length
        nodeHash H toBytes (ih (l.take k)) (ih (l.drop k)))
    hs.length hs

/-- The Merkle tree hash of an empty digest list is `H []`. -/
@[simp, scoped grind =]
theorem mthFromHashes_nil {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    mthFromHashes H toBytes [] = H [] := rfl

/-- The Merkle tree hash of a singleton digest list `[d]` is `d`. -/
@[simp, scoped grind =]
theorem mthFromHashes_singleton {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (d : D) : mthFromHashes H toBytes [d] = d := rfl

/-- Unfolding equation for `mthFromHashes` on any digest list of length at least `2`. -/
theorem mthFromHashes_of_two_le {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {hs : List D} (h : 2 ≤ hs.length) :
    mthFromHashes H toBytes hs =
      nodeHash H toBytes
        (mthFromHashes H toBytes (hs.take (largestPowerOfTwoLt hs.length)))
        (mthFromHashes H toBytes (hs.drop (largestPowerOfTwoLt hs.length))) := by
  match hs with
  | [] | [_] => simp at h
  | d₁ :: d₂ :: rest =>
    let base : List D → D := fun | [] => H [] | d :: _ => d
    let step : (List D → D) → List D → D := fun ih => fun
      | [] => H []
      | [d] => d
      | x₁ :: x₂ :: xs =>
        let l := x₁ :: x₂ :: xs
        nodeHash H toBytes (ih (l.take (largestPowerOfTwoLt l.length)))
          (ih (l.drop (largestPowerOfTwoLt l.length)))
    unfold mthFromHashes
    refine natRec_eval_unfold (fun (f : List D → D) l => f l) (m := List.length)
      (z := base) (s := step) (base := base) (step := step) (d₁ :: d₂ :: rest)
      (fun _ => rfl) (fun _ _ => rfl)
      (fun _ l h0 => by rw [List.eq_nil_of_length_eq_zero h0]) ?_
    rintro _ _ l hfg
    match l with
    | [] | [_] => rfl
    | _ :: _ :: _ =>
      dsimp only [step]
      rw [hfg _ (length_take_largestPowerOfTwoLt_lt (by simp)),
        hfg _ (length_drop_largestPowerOfTwoLt_lt (by simp))]

/-- Unpadded RFC 6962 Section 2.1 Merkle Tree Hash `MTH(leaves)` over raw byte-string leaves. -/
@[expose] def mth {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) : D :=
  mthFromHashes H toBytes (leaves.map (leafHash H))

/-- `MTH([]) = H([])` ([RFC6962], Section 2.1). -/
@[simp, scoped grind =]
theorem mth_nil {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    mth H toBytes [] = H [] := rfl

/-- `MTH([x]) = H(0x00 || x)` ([RFC6962], Section 2.1). -/
@[simp, scoped grind =]
theorem mth_singleton {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (x : List UInt8) : mth H toBytes [x] = leafHash H x := rfl

/-- `MTH(D[n]) = H(0x01 || MTH(D[0:k]) || MTH(D[k:n]))` for `n ≥ 2` and `k = largestPowerOfTwoLt n`
([RFC6962], Section 2.1). -/
theorem mth_of_two_le {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {leaves : List (List UInt8)} (h : 2 ≤ leaves.length) :
    mth H toBytes leaves =
      nodeHash H toBytes
        (mth H toBytes (leaves.take (largestPowerOfTwoLt leaves.length)))
        (mth H toBytes (leaves.drop (largestPowerOfTwoLt leaves.length))) := by
  simp only [mth]
  rw [mthFromHashes_of_two_le H toBytes (by simpa using h)]
  simp only [List.length_map, ← List.map_take, ← List.map_drop]


/-! ### Tree-root collision extraction -/

/-- Top-level RFC 6962 Section 2.1 hash preimage for `leaves`: `[]` for empty, `0x00 || x` for
singleton `[x]`, and `0x01 || toBytes (mth (take k)) || toBytes (mth (drop k))` for length `≥ 2`. -/
@[expose] def mthInput {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    List (List UInt8) → List UInt8
  | [] => []
  | [x] => leafHashInput x
  | x :: y :: rest =>
    let l := x :: y :: rest
    let k := largestPowerOfTwoLt l.length
    nodeHashInput toBytes (mth H toBytes (l.take k)) (mth H toBytes (l.drop k))

/-- Hashing `mthInput H toBytes leaves` recovers `mth H toBytes leaves`. -/
theorem hash_mthInput {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) : H (mthInput H toBytes leaves) = mth H toBytes leaves := by
  match leaves with
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest =>
    rw [mthInput, mth_of_two_le H toBytes (by simp)]
    rfl

private def extractMthCollisionStep {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8)
    (ih : List (List UInt8) × List (List UInt8) → Option (List UInt8 × List UInt8)) :
    List (List UInt8) × List (List UInt8) → Option (List UInt8 × List UInt8)
  | (L₁, L₂) =>
    if mth H toBytes L₁ ≠ mth H toBytes L₂ then none
    else
      let u := mthInput H toBytes L₁
      let v := mthInput H toBytes L₂
      if u ≠ v then some (u, v)
      else
        match L₁, L₂ with
        | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
          let l₁ := x₁ :: y₁ :: rest₁
          let l₂ := x₂ :: y₂ :: rest₂
          let k₁ := largestPowerOfTwoLt l₁.length
          let k₂ := largestPowerOfTwoLt l₂.length
          if l₁.take k₁ ≠ l₂.take k₂ then ih (l₁.take k₁, l₂.take k₂)
          else ih (l₁.drop k₁, l₂.drop k₂)
        | _, _ => none

/-- Deterministically extract a hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from two distinct
leaf lists `L₁ ≠ L₂` that have the same RFC 6962 Merkle tree hash. -/
def extractMthCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ : List (List UInt8)) : Option (List UInt8 × List UInt8) :=
  fuelRec (extractMthCollisionStep H toBytes (fun _ => none))
    (extractMthCollisionStep H toBytes) L₁.length (L₁, L₂)

/-- One-step recursive unfolding equation for `extractMthCollision`. -/
theorem extractMthCollision_eq {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ : List (List UInt8)) :
    extractMthCollision H toBytes L₁ L₂ =
      if mth H toBytes L₁ ≠ mth H toBytes L₂ then none
      else
        let u := mthInput H toBytes L₁
        let v := mthInput H toBytes L₂
        if u ≠ v then some (u, v)
        else
          match L₁, L₂ with
          | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
            let l₁ := x₁ :: y₁ :: rest₁
            let l₂ := x₂ :: y₂ :: rest₂
            let k₁ := largestPowerOfTwoLt l₁.length
            let k₂ := largestPowerOfTwoLt l₂.length
            if l₁.take k₁ ≠ l₂.take k₂ then
              extractMthCollision H toBytes (l₁.take k₁) (l₂.take k₂)
            else
              extractMthCollision H toBytes (l₁.drop k₁) (l₂.drop k₂)
          | _, _ => none :=
  fuelRec_unfold (m := fun p => p.1.length)
    (base := extractMthCollisionStep H toBytes (fun _ => none))
    (step := extractMthCollisionStep H toBytes)
    (fun _ ⟨l₁, _⟩ h0 => by
      obtain rfl : l₁ = [] := List.eq_nil_of_length_eq_zero h0
      rfl)
    (fun _ _ ⟨l₁, l₂⟩ hfg => by
      dsimp only [extractMthCollisionStep]
      split_ifs
      · rfl
      · rfl
      · match l₁, l₂ with
        | _ :: _ :: _, _ :: _ :: _ =>
          dsimp only
          split_ifs
          · exact hfg _ (length_take_largestPowerOfTwoLt_lt (by simp))
          · exact hfg _ (length_drop_largestPowerOfTwoLt_lt (by simp))
        | [], _ | [_], _ | _ :: _ :: _, [] | _ :: _ :: _, [_] => rfl)
    (L₁, L₂)

/-- **Tree-root collision extraction**: any two distinct leaf lists `L₁ ≠ L₂` (of equal or
different lengths) with `mth L₁ = mth L₂` yield an explicit `H`-collision via `extractMthCollision`.
-/
theorem extractMthCollision_spec {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {L₁ L₂ : List (List UInt8)} (hne : L₁ ≠ L₂)
    (heq : mth H toBytes L₁ = mth H toBytes L₂) :
    ∃ u v, extractMthCollision H toBytes L₁ L₂ = some (u, v) ∧ u ≠ v ∧ H u = H v := by
  induction hn : L₁.length using Nat.strong_induction_on generalizing L₁ L₂ with
  | ind n ih =>
    rw [extractMthCollision_eq, ite_eq_right (not_not.mpr heq)]
    by_cases huv : mthInput H toBytes L₁ ≠ mthInput H toBytes L₂
    · exact ⟨mthInput H toBytes L₁, mthInput H toBytes L₂, ite_eq_left huv, huv,
        by simp only [hash_mthInput, heq]⟩
    · rw [ite_eq_right huv]
      have huv_eq : mthInput H toBytes L₁ = mthInput H toBytes L₂ := not_not.mp huv
      match L₁, L₂ with
      | [], [] => exact absurd rfl hne
      | [], [x] => exact absurd huv_eq.symm (leafHashInput_ne_nil x)
      | [], _ :: _ :: _ => exact absurd huv_eq.symm (nodeHashInput_ne_nil _ _ _)
      | [x], [] => exact absurd huv_eq (leafHashInput_ne_nil x)
      | [x], [y] => exact absurd (congrArg (· :: []) (leafHashInput_injective huv_eq)) hne
      | [x], _ :: _ :: _ => exact absurd huv_eq (leafHashInput_ne_nodeHashInput _ _ _ _)
      | _ :: _ :: _, [] => exact absurd huv_eq (nodeHashInput_ne_nil _ _ _)
      | _ :: _ :: _, [y] => exact absurd huv_eq.symm (leafHashInput_ne_nodeHashInput _ _ _ _)
      | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
        have hlt₁ :
            ((x₁ :: y₁ :: rest₁).take
              (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length)).length < n :=
          hn ▸ length_take_largestPowerOfTwoLt_lt (by simp)
        have hlt₂ :
            ((x₁ :: y₁ :: rest₁).drop
              (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length)).length < n :=
          hn ▸ length_drop_largestPowerOfTwoLt_lt (by simp)
        simp only [mthInput] at huv_eq
        obtain ⟨hl_eq, hr_eq⟩ := hpair.nodeHashInput_inj
          (Or.inl ⟨⟨_, congrArg (List.length ∘ toBytes) (hash_mthInput H toBytes _).symm⟩,
            ⟨_, congrArg (List.length ∘ toBytes) (hash_mthInput H toBytes _).symm⟩⟩)
          huv_eq
        dsimp only
        by_cases htake :
            (x₁ :: y₁ :: rest₁).take (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length) ≠
              (x₂ :: y₂ :: rest₂).take (largestPowerOfTwoLt (x₂ :: y₂ :: rest₂).length)
        · rw [ite_eq_left htake]
          exact ih _ hlt₁ htake hl_eq rfl
        · rw [ite_eq_right htake]
          have hdrop :
              (x₁ :: y₁ :: rest₁).drop (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length) ≠
                (x₂ :: y₂ :: rest₂).drop (largestPowerOfTwoLt (x₂ :: y₂ :: rest₂).length) :=
            fun hd => hne (by
              rw [← List.take_append_drop (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length)
                  (x₁ :: y₁ :: rest₁),
                ← List.take_append_drop (largestPowerOfTwoLt (x₂ :: y₂ :: rest₂).length)
                  (x₂ :: y₂ :: rest₂),
                not_not.mp htake, hd])
          exact ih _ hlt₂ hdrop hr_eq rfl

/-! ### Tiled subtree hashing equivalence (`c2sp.org/tlog-tiles`) -/

/-- The `index`-th subtree hash at tile level `level` for tile height `tileHeight`: `mth` of the
contiguous slice of `2 ^ (level * tileHeight)` leaves starting at
`index * 2 ^ (level * tileHeight)` ([C2SPTLogTiles], "Merkle Tree"). In `tileHashes`, this is
evaluated exclusively on complete `2 ^ (level * tileHeight)`-leaf subtrees. -/
@[expose] def tileEntry {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level index : ℕ) : D :=
  let span := 2 ^ (level * tileHeight)
  mth H toBytes ((leaves.drop (index * span)).take span)

/-- The level-`level` subtree hashes belonging to tile `(level, tileIndex)` of height `tileHeight`:
`2 ^ tileHeight` hashes for a full tile, `⌊s / (2 ^ tileHeight) ^ level⌋ mod 2 ^ tileHeight` hashes
for the rightmost partial tile, and `[]` past the end of `leaves` ([C2SPTLogTiles], "Merkle Tree"
and "Partial Tiles"). Uses floor division so every entry hashes a complete lower-level subtree and
partial tiles are never hashed into the level above. -/
@[expose] def tileHashes {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level tileIndex : ℕ) : List D :=
  let span := 2 ^ (level * tileHeight)
  let tileSpan := 2 ^ ((level + 1) * tileHeight)
  let sliceLen := min tileSpan (leaves.length - tileIndex * tileSpan)
  let count := sliceLen / span
  (List.range count).map fun i =>
    tileEntry H toBytes tileHeight leaves level (tileIndex * 2 ^ tileHeight + i)

private theorem two_pow_succ_mul (l H : ℕ) :
    2 ^ ((l + 1) * H) = 2 ^ H * 2 ^ (l * H) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]

/-- A full tile at `(level, tileIndex)` contains exactly `2 ^ tileHeight` hashes (`256` for
`tileHeight = 8` in [C2SPTLogTiles]). -/
@[simp, scoped grind =]
theorem length_tileHashes_of_full {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level tileIndex : ℕ)
    (hfull : (tileIndex + 1) * 2 ^ ((level + 1) * tileHeight) ≤ leaves.length) :
    (tileHashes H toBytes tileHeight leaves level tileIndex).length = 2 ^ tileHeight := by
  simp only [tileHashes, List.length_map, List.length_range]
  have hle : 2 ^ ((level + 1) * tileHeight) ≤
      leaves.length - tileIndex * 2 ^ ((level + 1) * tileHeight) := by
    rw [Nat.add_mul, Nat.one_mul] at hfull
    omega
  rw [Nat.min_eq_left hle, two_pow_succ_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- Exact width of the rightmost tile at `level` for a log of size `leaves.length`:
`⌊leaves.length / (2 ^ tileHeight) ^ level⌋ mod 2 ^ tileHeight`
([C2SPTLogTiles], "Partial Tiles"). -/
@[simp, scoped grind =]
theorem length_tileHashes_rightmost {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level : ℕ) :
    (tileHashes H toBytes tileHeight leaves level
      (leaves.length / 2 ^ ((level + 1) * tileHeight))).length =
      (leaves.length / 2 ^ (level * tileHeight)) % 2 ^ tileHeight := by
  simp only [tileHashes, List.length_map, List.length_range, ← Nat.mod_eq_sub_div_mul]
  rw [Nat.min_eq_right (Nat.mod_lt _ (Nat.two_pow_pos _)).le, two_pow_succ_mul,
    Nat.mul_comm (2 ^ tileHeight), Nat.mod_mul_right_div_self]

/-- **Prefix-immutability under log append** ([C2SPTLogTiles], "Merkle Tree" and "Partial Tiles"):
appending entries to a log only extends tiles with new rightmost entries and never alters
already-published tile hashes. -/
theorem tileHashes_prefix_append {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (L₁ L₂ : List (List UInt8)) (level tileIndex : ℕ) :
    tileHashes H toBytes tileHeight L₁ level tileIndex <+:
      tileHashes H toBytes tileHeight (L₁ ++ L₂) level tileIndex := by
  simp only [tileHashes, tileEntry]
  set span := 2 ^ (level * tileHeight)
  set tileSpan := 2 ^ ((level + 1) * tileHeight)
  set c₁ := min tileSpan (L₁.length - tileIndex * tileSpan) / span
  set c₂ := min tileSpan ((L₁ ++ L₂).length - tileIndex * tileSpan) / span
  have hc : c₁ ≤ c₂ := Nat.div_le_div_right (by simp only [List.length_append]; omega)
  have hmul : tileSpan = 2 ^ tileHeight * span := two_pow_succ_mul level tileHeight
  refine ⟨(List.range (c₂ - c₁)).map fun i =>
    mth H toBytes
      ((List.drop ((tileIndex * 2 ^ tileHeight + (c₁ + i)) * span) (L₁ ++ L₂)).take span), ?_⟩
  rw [show List.range c₂ = List.range c₁ ++ (List.range (c₂ - c₁)).map (c₁ + ·) by
      conv_lhs => rw [show c₂ = c₁ + (c₂ - c₁) by omega, List.range_add],
    List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi_lt : i < c₁ := List.mem_range.mp hi
  have hbound : (i + 1) * span ≤ L₁.length - tileIndex * tileSpan :=
    (Nat.mul_le_mul_right span hi_lt).trans
      ((Nat.div_mul_le_self _ _).trans (Nat.min_le_right _ _))
  have hle_len : tileIndex * tileSpan ≤ L₁.length := by
    by_contra hgt
    have : c₁ = 0 := by simp [c₁, show L₁.length - tileIndex * tileSpan = 0 by omega]
    omega
  have hstart : (tileIndex * 2 ^ tileHeight + i) * span + span ≤ L₁.length := by
    rw [Nat.add_mul, Nat.mul_assoc, ← hmul]
    rw [Nat.add_mul, Nat.one_mul] at hbound
    omega
  rw [List.drop_append_of_le_length (Nat.le_of_add_right_le hstart),
    List.take_append_of_le_length (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hstart)]

/-- Reconstruct the top-level Merkle root solely from spec-compliant [C2SPTLogTiles] rightmost
partial tiles across levels `0, 1, ..., leaves.length.log2 / tileHeight`, never hashing a partial
tile into a higher-level tile. Returns `H []` when `leaves = []`. -/
@[expose] def tiledMth {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) : D :=
  let levels := leaves.length.log2 / tileHeight + 1
  let acc := Nat.rec (motive := fun _ => Option D) none
    (fun l acc =>
      let t := tileHashes H toBytes tileHeight leaves l
        (leaves.length / 2 ^ ((l + 1) * tileHeight))
      let xs := match acc with | none => t | some r => t ++ [r]
      if xs.isEmpty then none else some (mthFromHashes H toBytes xs))
    levels
  acc.getD (H [])

private theorem ceil_div_mul_add {d r s : ℕ} (hs : 0 < s) (hr : r < s) :
    (d * s + r + s - 1) / s = if r = 0 then d else d + 1 := by
  split_ifs with hr0
  · subst hr0
    cases d with
    | zero => exact Nat.div_eq_of_lt (by omega)
    | succ d' =>
      rw [show (d' + 1) * s + 0 + s - 1 = (s - 1) + (d' + 1) * s by omega,
        Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [show d * s + r + s - 1 = (r - 1) + (d + 1) * s by rw [Nat.add_mul, Nat.one_mul]; omega,
      Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem largestPowerOfTwoLt_of_ceil_div_two_pow {n b : ℕ} (hgt : 2 ^ b < n) :
    largestPowerOfTwoLt n = largestPowerOfTwoLt ((n + 2 ^ b - 1) / 2 ^ b) * 2 ^ b := by
  have hB : 0 < 2 ^ b := Nat.two_pow_pos b
  let m := (n + 2 ^ b - 1) / 2 ^ b
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  let j := Nat.log 2 (m - 1)
  have hkm : largestPowerOfTwoLt m = 2 ^ j := largestPowerOfTwoLt_eq_two_pow_log hm2
  have hlt_m : 2 ^ j < m := by
    rw [← hkm]
    exact largestPowerOfTwoLt_lt (by omega)
  have hle_m : m ≤ 2 * 2 ^ j := by
    rw [← hkm]
    exact le_two_mul_largestPowerOfTwoLt hm2
  have hlt_n : 2 ^ (j + b) < n := by
    rw [Nat.pow_add]
    have h2 : (2 ^ j + 1) * 2 ^ b ≤ n + 2 ^ b - 1 := (Nat.le_div_iff_mul_le hB).mp hlt_m
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  have hle_n : n ≤ 2 * 2 ^ (j + b) := by
    rw [Nat.pow_add]
    by_contra hbad
    have h1 : (2 * 2 ^ j + 1) * 2 ^ b ≤ n + 2 ^ b - 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    have h2 : 2 * 2 ^ j + 1 ≤ m := (Nat.le_div_iff_mul_le hB).mpr h1
    omega
  rw [hkm, ← Nat.pow_add]
  exact largestPowerOfTwoLt_eq_of_pow hlt_n hle_n

private theorem map_drop_range {α : Type*} (f : ℕ → α) (m K : ℕ) :
    ((List.range m).map f).drop K = (List.range (m - K)).map (fun i => f (K + i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_drop]

private theorem mthFromHashes_blocks_eq_mth {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) (b : ℕ) :
    mthFromHashes H toBytes
      ((List.range ((leaves.length + 2 ^ b - 1) / 2 ^ b)).map fun i =>
        mth H toBytes ((leaves.drop (i * 2 ^ b)).take (2 ^ b))) =
      mth H toBytes leaves := by
  have hB : 0 < 2 ^ b := Nat.two_pow_pos b
  induction hm : (leaves.length + 2 ^ b - 1) / 2 ^ b using Nat.strong_induction_on
      generalizing leaves with
  | ind m ih =>
    match m with
    | 0 =>
      have hlen0 : leaves.length = 0 := by
        have := (Nat.div_eq_zero_iff.mp hm).resolve_left hB.ne'
        omega
      simp [List.eq_nil_of_length_eq_zero hlen0]
    | 1 =>
      have hle : leaves.length ≤ 2 ^ b := by
        have := (Nat.div_le_iff_le_mul_add_pred hB).mp hm.le
        omega
      simp [List.take_of_length_le hle]
    | m' + 2 =>
      let m := m' + 2
      have hgt : 2 ^ b < leaves.length := by
        have := (Nat.le_div_iff_mul_le hB).mp
          (show 2 ≤ (leaves.length + 2 ^ b - 1) / 2 ^ b by omega)
        omega
      let K := largestPowerOfTwoLt m
      have hK_pos : 0 < K := largestPowerOfTwoLt_pos (by omega)
      have hK_lt : K < m := largestPowerOfTwoLt_lt (by omega)
      have hK_mul : largestPowerOfTwoLt leaves.length = K * 2 ^ b := by
        simpa only [hm] using largestPowerOfTwoLt_of_ceil_div_two_pow hgt
      have hKB_lt : K * 2 ^ b < leaves.length := hK_mul ▸ largestPowerOfTwoLt_lt (by omega)
      rw [mthFromHashes_of_two_le H toBytes (by simp), List.length_map, List.length_range,
        mth_of_two_le H toBytes (by omega), hK_mul]
      congr 1
      · refine (congrArg (mthFromHashes H toBytes) ?_).trans
          (ih K hK_lt (leaves.take (K * 2 ^ b)) ?_)
        · rw [← List.map_take, List.take_range, Nat.min_eq_left hK_lt.le]
          refine List.map_congr_left fun i hi => ?_
          have hbound : (i + 1) * 2 ^ b ≤ K * 2 ^ b :=
            Nat.mul_le_mul_right (2 ^ b) (List.mem_range.mp hi)
          rw [Nat.add_mul, Nat.one_mul] at hbound
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
        · rw [List.length_take, Nat.min_eq_left hKB_lt.le]
          simpa using ceil_div_mul_add (d := K) (r := 0) hB hB
      · refine (congrArg (mthFromHashes H toBytes) ?_).trans
          (ih (m - K) (by omega) (leaves.drop (K * 2 ^ b)) ?_)
        · rw [map_drop_range]
          refine List.map_congr_left fun i _ => ?_
          simp only [List.drop_drop, Nat.add_mul]
          rfl
        · rw [List.length_drop,
            show leaves.length - K * 2 ^ b + 2 ^ b - 1 =
              leaves.length + 2 ^ b - 1 - K * 2 ^ b by omega]
          have hdiv := Nat.add_mul_div_right (leaves.length + 2 ^ b - 1 - K * 2 ^ b) K hB
          rw [Nat.sub_add_cancel (by omega)] at hdiv
          omega

/-- **Full-tile hierarchy equivalence** ([C2SPTLogTiles], "Merkle Tree"): hashing the
`2 ^ tileHeight` entries of a full tile `(level, tileIndex)` via `mthFromHashes` yields
`tileEntry` at `(level + 1, tileIndex)`. -/
theorem mthFromHashes_tileHashes_full {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level tileIndex : ℕ)
    (hfull : (tileIndex + 1) * 2 ^ ((level + 1) * tileHeight) ≤ leaves.length) :
    mthFromHashes H toBytes (tileHashes H toBytes tileHeight leaves level tileIndex) =
      tileEntry H toBytes tileHeight leaves (level + 1) tileIndex := by
  simp only [tileHashes, tileEntry]
  set span := 2 ^ (level * tileHeight)
  set tileSpan := 2 ^ ((level + 1) * tileHeight)
  set slice := (leaves.drop (tileIndex * tileSpan)).take tileSpan
  have hmul : tileSpan = 2 ^ tileHeight * span := two_pow_succ_mul level tileHeight
  have hle : tileSpan ≤ leaves.length - tileIndex * tileSpan := by
    rw [Nat.add_mul, Nat.one_mul] at hfull
    omega
  have hslice_len : slice.length = tileSpan := by simp [slice, Nat.min_eq_left hle]
  have hspan_pos : 0 < span := Nat.two_pow_pos _
  have hceil : (tileSpan + span - 1) / span = 2 ^ tileHeight := by
    rw [hmul]
    simpa using ceil_div_mul_add (d := 2 ^ tileHeight) (r := 0) hspan_pos hspan_pos
  have hblocks := mthFromHashes_blocks_eq_mth H toBytes slice (level * tileHeight)
  rw [hslice_len, hceil] at hblocks
  rw [← hblocks]
  congr 1
  rw [Nat.min_eq_left hle, hmul, Nat.mul_div_cancel _ hspan_pos]
  refine List.map_congr_left fun i hi => ?_
  have hi_bound : (i + 1) * span ≤ tileSpan := by
    rw [hmul]
    exact Nat.mul_le_mul_right span (List.mem_range.mp hi)
  rw [Nat.add_mul, Nat.one_mul] at hi_bound
  simp only [slice, List.drop_take, List.drop_drop, List.take_take]
  have hi_bound' : i * 2 ^ (level * tileHeight) + 2 ^ (level * tileHeight) ≤ tileSpan := hi_bound
  rw [Nat.min_eq_left (by omega), Nat.add_mul, Nat.mul_assoc, ← hmul]

private theorem tiledMthAcc_eq {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (levels : ℕ) :
    Nat.rec (motive := fun _ => Option D) none
      (fun l acc =>
        let t := tileHashes H toBytes tileHeight leaves l
          (leaves.length / 2 ^ ((l + 1) * tileHeight))
        let xs := match acc with | none => t | some r => t ++ [r]
        if xs.isEmpty then none else some (mthFromHashes H toBytes xs))
      levels =
      let rem := leaves.drop ((leaves.length / 2 ^ (levels * tileHeight)) *
        2 ^ (levels * tileHeight))
      if rem.isEmpty then none else some (mth H toBytes rem) := by
  induction levels with
  | zero => simp
  | succ l ih =>
    dsimp only
    rw [ih]
    set span := 2 ^ (l * tileHeight)
    set tileSpan := 2 ^ ((l + 1) * tileHeight)
    set q := leaves.length / tileSpan
    set rem_l := leaves.drop ((leaves.length / span) * span)
    set rem := leaves.drop (q * tileSpan)
    set d := (leaves.length / span) % 2 ^ tileHeight
    have hspan_pos : 0 < span := Nat.two_pow_pos _
    have hmul : tileSpan = 2 ^ tileHeight * span := two_pow_succ_mul l tileHeight
    have hsplit : q * tileSpan + d * span = leaves.length / span * span := by
      have hq : q = leaves.length / span / 2 ^ tileHeight := by
        simp only [q, hmul, Nat.mul_comm (2 ^ tileHeight) span, Nat.div_div_eq_div_mul]
      rw [hmul, ← Nat.mul_assoc, ← Nat.add_mul, hq, Nat.mul_comm _ (2 ^ tileHeight),
        Nat.div_add_mod]
    have hrem_l_lt : rem_l.length < span :=
      (List.length_drop ..).trans_lt
        ((Nat.mod_eq_sub_div_mul ..).symm.trans_lt (Nat.mod_lt _ hspan_pos))
    have hrem_len : rem.length = d * span + rem_l.length := by
      have := Nat.div_mul_le_self leaves.length span
      simp only [rem, rem_l, List.length_drop]
      omega
    have ht_eq : tileHashes H toBytes tileHeight leaves l q =
        (List.range d).map fun i => mth H toBytes ((rem.drop (i * span)).take span) := by
      have hlen_t := length_tileHashes_rightmost H toBytes tileHeight leaves l
      simp only [tileHashes, List.length_map, List.length_range] at hlen_t ⊢
      rw [hlen_t]
      refine List.map_congr_left fun i _ => ?_
      simp only [tileEntry, rem, List.drop_drop, Nat.add_mul, Nat.mul_assoc, hmul, span]
    have hceil := hrem_len ▸ ceil_div_mul_add (d := d) hspan_pos hrem_l_lt
    have hxs : (match if rem_l.isEmpty = true then none else some (mth H toBytes rem_l) with
          | none => tileHashes H toBytes tileHeight leaves l q
          | some r => tileHashes H toBytes tileHeight leaves l q ++ [r]) =
        (List.range ((rem.length + span - 1) / span)).map fun i =>
          mth H toBytes ((rem.drop (i * span)).take span) := by
      by_cases hrl : rem_l.isEmpty = true
      · rw [ite_eq_left hrl, ht_eq, hceil, ite_eq_left (List.isEmpty_iff_length_eq_zero.mp hrl)]
      · have hlast : (rem.drop (d * span)).take span = rem_l := by
          rw [show rem.drop (d * span) = rem_l by simp only [rem, rem_l, List.drop_drop, hsplit],
            List.take_of_length_le hrem_l_lt.le]
        rw [ite_eq_right hrl, ht_eq, hceil,
          ite_eq_right (mt List.isEmpty_iff_length_eq_zero.mpr hrl), List.range_succ,
          List.map_append, List.map_singleton, hlast]
    have hempty : ((List.range ((rem.length + span - 1) / span)).map fun i =>
          mth H toBytes ((rem.drop (i * span)).take span)).isEmpty = rem.isEmpty := by
      rw [Bool.eq_iff_iff]
      simp only [List.isEmpty_iff_length_eq_zero, List.length_map, List.length_range,
        Nat.div_eq_zero_iff, hspan_pos.ne', false_or]
      omega
    rw [hxs, hempty, mthFromHashes_blocks_eq_mth]

/-- **Exact multi-level tiling equivalence** ([C2SPTLogTiles], "Merkle Tree" and "Partial Tiles"):
for every tile height `1 ≤ tileHeight` and every log `leaves`, folding the rightmost partial tiles
across levels `0, 1, ..., leaves.length.log2 / tileHeight` via `tiledMth` produces the exact
RFC 6962 root `mth leaves`. -/
theorem tiledMth_eq_mth {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {tileHeight : ℕ} (hH : 1 ≤ tileHeight) (leaves : List (List UInt8)) :
    tiledMth H toBytes tileHeight leaves = mth H toBytes leaves := by
  have hlt : leaves.length < 2 ^ ((leaves.length.log2 / tileHeight + 1) * tileHeight) := by
    cases hn : leaves.length with
    | zero => exact Nat.two_pow_pos _
    | succ k =>
      have hdm := Nat.div_add_mod (k + 1).log2 tileHeight
      have hmod := Nat.mod_lt (k + 1).log2 hH
      have hexp : (k + 1).log2 + 1 ≤ ((k + 1).log2 / tileHeight + 1) * tileHeight := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have h1 : k + 1 < 2 ^ ((k + 1).log2 + 1) := by
        rw [Nat.log2_eq_log_two]
        exact Nat.lt_pow_succ_log_self Nat.one_lt_two (k + 1)
      exact h1.trans_le (Nat.pow_le_pow_right Nat.two_pos hexp)
  refine (congrArg (Option.getD · (H []))
    (tiledMthAcc_eq H toBytes tileHeight leaves (leaves.length.log2 / tileHeight + 1))).trans ?_
  simp only [Nat.div_eq_of_lt hlt, Nat.zero_mul, List.drop_zero]
  cases leaves <;> rfl

/-! ### Checked concrete witnesses -/

section TreeWitnesses

-- Executable `extractMthCollision` witness under a constant hash (`H _ = 0`) on two distinct logs
-- of equal and unequal lengths.
private example :
    let H : List UInt8 → UInt8 := fun _ => 0
    let L₁ : List (List UInt8) := [[0x10], [0x20], [0x99]]
    let L₂ : List (List UInt8) := [[0x10], [0x20], [0x30]]
    (match extractMthCollision H (fun b => [b]) L₁ L₂ with
      | some (u, v) => u != v && H u == H v
      | none => false) = true ∧
    (match extractMthCollision H (fun b => [b]) L₁ [[0x10]] with
      | some (u, v) => u != v && H u == H v
      | none => false) = true := by
  decide

end TreeWitnesses

end Cslib.Crypto.Protocols.TLog
