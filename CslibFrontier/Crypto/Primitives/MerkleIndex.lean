/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.PairSwap
public import CslibFrontier.Init

/-!
# Binary Merkle tree indexing, climbing, and collision extraction

Low-fan-out binary Merkle tree primitives shared by `MerkleTree`, `LMS`, and `XMSS`:
index arithmetic (`merkleSibling`, `merkleSibling_lt`, `div_two_pow_lt`, `two_mul_lt_pow_sub`,
`merkle_parity_step`), fixed-height trees and path climbing (`merkleNode`, `merkleTreeRoot`,
`merkleAuthPath`, `merkleClimb`, `merkleNode_congr_pos`, `merkleNode_inv`, `merkleClimb_inv`,
`merkleClimb_authPath`, `merkleClimb_authPath_root`), and deterministic climb collision extraction
(`MerkleClimbCollision`, `findMerkleClimbCollision`, `findMerkleClimbCollision_spec`).
-/

public section

namespace Cslib.Crypto

/-- The position of the sibling of node `p` within its level. -/
@[expose] def merkleSibling (p : ℕ) : ℕ :=
  ForMathlib.Nat.pairSwap p

/-- Sibling horizontal index remains strictly below `2 ^ (h - l)` whenever `l < h`. -/
theorem merkleSibling_lt {h l pos : ℕ} (hl : l < h) (hpos : pos < 2 ^ (h - l)) :
    merkleSibling pos < 2 ^ (h - l) := by
  have heven : 2 ^ (h - l) = 2 * 2 ^ (h - l - 1) := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.sub_pos_of_lt hl)]
  rw [heven] at hpos ⊢
  exact ForMathlib.Nat.pairSwap_lt_two_mul hpos

/-- Dividing a leaf index `q < 2 ^ h` by `2 ^ l` yields an index `< 2 ^ (h - l)`. -/
theorem div_two_pow_lt {h l q : ℕ} (hq : q < 2 ^ h) : q / 2 ^ l < 2 ^ (h - l) := by
  by_cases hl : l ≤ h
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)]
    rw [← Nat.pow_add, Nat.sub_add_cancel hl]
    exact hq
  · have h0 : h - l = 0 := by omega
    rw [h0, Nat.pow_zero, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l), Nat.one_mul]
    exact Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega))

/-- Right child index `2 * pos + 1` at level `l` stays below `2 ^ (h - l)`. -/
theorem two_mul_lt_pow_sub {h l pos : ℕ} (hl : l + 1 ≤ h)
    (hpos : pos < 2 ^ (h - (l + 1))) : 2 * pos + 1 < 2 ^ (h - l) := by
  have hsub : h - l = (h - (l + 1)) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  omega

/-- Binary-Merkle parity/sibling step: combining the node at `idx / 2 ^ l` and its sibling
`merkleSibling (idx / 2 ^ l)` in parity order passes `(2 * (idx / 2 ^ (l + 1)),
2 * (idx / 2 ^ (l + 1)) + 1)` to `combine`. -/
theorem merkle_parity_step {α : Type*} {h l : ℕ} (hl : l < h) {idx : ℕ} (hidx : idx < 2 ^ h)
    (node : (pos : ℕ) → pos < 2 ^ (h - l) → α) (combine : α → α → α) :
    (if (idx / 2 ^ l) % 2 = 0 then
      combine (node (idx / 2 ^ l) (div_two_pow_lt hidx))
        (node (merkleSibling (idx / 2 ^ l)) (merkleSibling_lt hl (div_two_pow_lt hidx)))
    else
      combine (node (merkleSibling (idx / 2 ^ l)) (merkleSibling_lt hl (div_two_pow_lt hidx)))
        (node (idx / 2 ^ l) (div_two_pow_lt hidx))) =
    combine (node (2 * (idx / 2 ^ (l + 1))) (by
        have := two_mul_lt_pow_sub (h := h) (l := l) (by omega) (div_two_pow_lt hidx); omega))
      (node (2 * (idx / 2 ^ (l + 1)) + 1)
        (two_mul_lt_pow_sub (h := h) (l := l) (by omega) (div_two_pow_lt hidx))) := by
  have hdiv : idx / 2 ^ l / 2 = idx / 2 ^ (l + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have hcongr : ∀ {p₁ p₂ : ℕ} (hp : p₁ = p₂) (h₁ : p₁ < 2 ^ (h - l)) (h₂ : p₂ < 2 ^ (h - l)),
      node p₁ h₁ = node p₂ h₂ := fun hp _ _ => by subst hp; rfl
  by_cases heven : (idx / 2 ^ l) % 2 = 0
  · have hlEq : idx / 2 ^ l = 2 * (idx / 2 ^ (l + 1)) := by omega
    have hrEq : merkleSibling (idx / 2 ^ l) = 2 * (idx / 2 ^ (l + 1)) + 1 := by
      simp only [merkleSibling, ForMathlib.Nat.pairSwap, heven, ↓reduceIte]; omega
    simp only [heven, ↓reduceIte]
    rw [hcongr hlEq, hcongr hrEq]
  · have hlEq : merkleSibling (idx / 2 ^ l) = 2 * (idx / 2 ^ (l + 1)) := by
      simp only [merkleSibling, ForMathlib.Nat.pairSwap, heven, ↓reduceIte]; omega
    have hrEq : idx / 2 ^ l = 2 * (idx / 2 ^ (l + 1)) + 1 := by omega
    simp only [heven, ↓reduceIte]
    rw [hcongr hlEq, hcongr hrEq]

/-! ### Fixed-height binary Merkle trees, path climbing, and collision extraction -/

/-- Collision witness extracted while climbing a height-`h` binary Merkle authentication path: at
height `level < h`, distinct child pairs `(candLeft, candRight) ≠ (honLeft, honRight)` combine to
the same parent node. -/
structure MerkleClimbCollision (α : Type*) (h : ℕ) where
  /-- Height `l < h` of the colliding children (parent sits at height `l + 1`). -/
  level : Fin h
  /-- Candidate left child at height `level`. -/
  candLeft : α
  /-- Candidate right child at height `level`. -/
  candRight : α
  /-- Honest left child at height `level`. -/
  honLeft : α
  /-- Honest right child at height `level`. -/
  honRight : α
  deriving DecidableEq

section MerkleTree

variable {α : Type*} (h : ℕ)
  (combine : (l pos : ℕ) → l + 1 ≤ h → pos < 2 ^ (h - (l + 1)) → α → α → α)

/-- Bottom-up fixed-height binary Merkle node at height `level` (`0` = leaves, `h` = root) and
horizontal index `pos < 2 ^ (h - level)`, combining children via `combine`. -/
@[expose] def merkleNode (leaves : Fin (2 ^ h) → α) :
    (level pos : ℕ) → level ≤ h → pos < 2 ^ (h - level) → α
  | 0, pos, _, hpos => leaves ⟨pos, by simpa using hpos⟩
  | l + 1, pos, hle, hpos =>
      combine l pos hle hpos
        (merkleNode leaves l (2 * pos) (by omega)
          (by have := two_mul_lt_pow_sub hle hpos; omega))
        (merkleNode leaves l (2 * pos + 1) (by omega) (two_mul_lt_pow_sub hle hpos))

/-- Root of a height-`h` binary Merkle tree (node at height `h`, position `0`). -/
@[expose] def merkleTreeRoot (leaves : Fin (2 ^ h) → α) : α :=
  merkleNode h combine leaves h 0 (Nat.le_refl _) (by simp)

/-- Authentication path for leaf `idx`: sibling nodes at heights `0, …, h - 1`. -/
@[expose] def merkleAuthPath (leaves : Fin (2 ^ h) → α) (idx : Fin (2 ^ h)) : Fin h → α := fun l =>
  merkleNode h combine leaves l.val (merkleSibling (idx.val / 2 ^ l.val))
    (Nat.le_of_lt l.isLt) (merkleSibling_lt l.isLt (div_two_pow_lt idx.isLt))

/-- Climb `k` levels up a binary Merkle authentication path starting from leaf value `leaf`. -/
@[expose] def merkleClimb (idx : Fin (2 ^ h)) (leaf : α) (path : Fin h → α) :
    (k : ℕ) → k ≤ h → α
  | 0, _ => leaf
  | l + 1, hle =>
      let cur := merkleClimb idx leaf path l (by omega)
      let sib := path ⟨l, by omega⟩
      let comb := combine l (idx.val / 2 ^ (l + 1)) hle (div_two_pow_lt idx.isLt)
      if (idx.val / 2 ^ l) % 2 = 0 then comb cur sib else comb sib cur

/-- Climbing zero levels returns the starting leaf value unchanged. -/
@[simp, scoped grind =] theorem merkleClimb_zero (idx : Fin (2 ^ h)) (leaf : α)
    (path : Fin h → α) (hk : 0 ≤ h) :
    merkleClimb h combine idx leaf path 0 hk = leaf := rfl

/-- Position congruence for `merkleNode`. -/
theorem merkleNode_congr_pos (leaves : Fin (2 ^ h) → α) (level : ℕ) {p₁ p₂ : ℕ} (hp : p₁ = p₂)
    (hle : level ≤ h) (h₁ : p₁ < 2 ^ (h - level)) (h₂ : p₂ < 2 ^ (h - level)) :
    merkleNode h combine leaves level p₁ hle h₁ = merkleNode h combine leaves level p₂ hle h₂ := by
  subst hp; rfl

/-- Invariant preservation for `merkleNode` assuming `P` on leaves and `combine` below `level`. -/
theorem merkleNode_inv (leaves : Fin (2 ^ h) → α) {P : α → Prop}
    (level pos : ℕ) (hle : level ≤ h) (hpos : pos < 2 ^ (h - level))
    (hleaves : ∀ u, P (leaves u))
    (hcomb : ∀ l p (hl : l < level) (hp : p < 2 ^ (h - (l + 1))) a b,
      P a → P b → P (combine l p (by omega) hp a b)) :
    P (merkleNode h combine leaves level pos hle hpos) := by
  induction level generalizing pos with
  | zero => exact hleaves _
  | succ l ih =>
    have hsub := fun l' p hl' => hcomb l' p (Nat.lt_trans hl' (Nat.lt_succ_self l))
    exact hcomb l pos (Nat.lt_succ_self l) hpos _ _
      (ih _ (by omega) (by have := two_mul_lt_pow_sub hle hpos; omega) hsub)
      (ih _ (by omega) (two_mul_lt_pow_sub hle hpos) hsub)

/-- Invariant preservation for `merkleClimb` assuming `P` on `leaf`, path siblings `< k`, and
`combine` along the climbed path at levels `< k`. -/
theorem merkleClimb_inv (idx : Fin (2 ^ h)) {leaf : α} {path : Fin h → α} {P : α → Prop}
    (k : ℕ) (hk : k ≤ h) (hleaf : P leaf) (hpath : ∀ l : Fin h, l.val < k → P (path l))
    (hcomb : ∀ l (hl : l < k) a b,
      P a → P b → P (combine l (idx.val / 2 ^ (l + 1)) (by omega) (div_two_pow_lt idx.isLt) a b)) :
    P (merkleClimb h combine idx leaf path k hk) := by
  induction k with
  | zero => exact hleaf
  | succ l ih =>
    have hcur := ih (by omega) (fun j hj => hpath j (by omega)) (fun j hj => hcomb j (by omega))
    have hsib := hpath ⟨l, by omega⟩ (Nat.lt_succ_self l)
    simp only [merkleClimb]
    split_ifs
    · exact hcomb l (Nat.lt_succ_self l) _ _ hcur hsib
    · exact hcomb l (Nat.lt_succ_self l) _ _ hsib hcur

/-- Climbing `k` levels from `leaves idx` along `merkleAuthPath` recovers the ancestor at
`(k, idx / 2 ^ k)`. -/
theorem merkleClimb_authPath (leaves : Fin (2 ^ h) → α) (idx : Fin (2 ^ h))
    (k : ℕ) (hk : k ≤ h) :
    merkleClimb h combine idx (leaves idx) (merkleAuthPath h combine leaves idx) k hk =
      merkleNode h combine leaves k (idx.val / 2 ^ k) hk (div_two_pow_lt idx.isLt) := by
  induction k with
  | zero => simp only [merkleClimb_zero, merkleNode, Nat.pow_zero, Nat.div_one]
  | succ l ih =>
    simp only [merkleClimb, merkleNode, merkleAuthPath]
    rw [ih (by omega)]
    exact merkle_parity_step (h := h) (l := l) (by omega) idx.isLt
      (fun pos hp => merkleNode h combine leaves l pos (by omega) hp)
      (combine l (idx.val / 2 ^ (l + 1)) hk (div_two_pow_lt idx.isLt))

/-- **Merkle authentication path completeness**: climbing all `h` levels from any honest leaf
`leaves idx` along `merkleAuthPath` recovers `merkleTreeRoot`. -/
theorem merkleClimb_authPath_root (leaves : Fin (2 ^ h) → α) (idx : Fin (2 ^ h)) :
    merkleClimb h combine idx (leaves idx) (merkleAuthPath h combine leaves idx) h (Nat.le_refl _) =
      merkleTreeRoot h combine leaves :=
  (merkleClimb_authPath h combine leaves idx h (Nat.le_refl _)).trans
    (merkleNode_congr_pos h combine leaves h (Nat.div_eq_of_lt idx.isLt) _ _ _)

/-- Locate the highest level `l < k` where climbing from `leaf` diverges from the honest node at
`(l, idx / 2 ^ l)`, returning the ordered candidate and honest child pairs (or `none`). -/
@[expose] def findMerkleClimbCollision [DecidableEq α] (leaves : Fin (2 ^ h) → α)
    (idx : Fin (2 ^ h)) (leaf : α) (path : Fin h → α) :
    (k : ℕ) → k ≤ h → Option (MerkleClimbCollision α h)
  | 0, _ => none
  | l + 1, hle =>
      let curL := merkleClimb h combine idx leaf path l (by omega)
      let honL := merkleNode h combine leaves l (idx.val / 2 ^ l) (by omega)
        (div_two_pow_lt idx.isLt)
      if curL = honL then findMerkleClimbCollision leaves idx leaf path l (by omega)
      else
        let sib := path ⟨l, by omega⟩
        let honSib := merkleAuthPath h combine leaves idx ⟨l, by omega⟩
        if (idx.val / 2 ^ l) % 2 = 0 then some ⟨⟨l, by omega⟩, curL, sib, honL, honSib⟩
        else some ⟨⟨l, by omega⟩, sib, curL, honSib, honL⟩

/-- Specification and invariant preservation for `findMerkleClimbCollision`: if `leaf ≠ leaves idx`
yet climbing `k` levels matches the honest node at `(k, idx / 2 ^ k)`, returns `some w` with
`w.level < k`, distinct child pairs with equal `combine` image, and any invariant `P` preserved on
leaves, `leaf`, path siblings `≤ w.level`, and `combine` below `w.level`. -/
theorem findMerkleClimbCollision_spec [DecidableEq α] (leaves : Fin (2 ^ h) → α)
    (idx : Fin (2 ^ h)) (leaf : α) (path : Fin h → α) (k : ℕ) (hk : k ≤ h)
    (hdiff0 : leaf ≠ leaves idx)
    (hsame : merkleClimb h combine idx leaf path k hk =
      merkleNode h combine leaves k (idx.val / 2 ^ k) hk (div_two_pow_lt idx.isLt)) :
    ∃ w : MerkleClimbCollision α h,
      findMerkleClimbCollision h combine leaves idx leaf path k hk = some w ∧
      w.level.val < k ∧
      (w.candLeft, w.candRight) ≠ (w.honLeft, w.honRight) ∧
      (let comb := combine w.level.val (idx.val / 2 ^ (w.level.val + 1)) w.level.isLt
        (div_two_pow_lt idx.isLt)
       comb w.candLeft w.candRight = comb w.honLeft w.honRight) ∧
      (∀ {P : α → Prop}, (∀ u, P (leaves u)) → P leaf →
        (∀ l : Fin h, l.val ≤ w.level.val → P (path l)) →
        (∀ l p (hl : l < w.level.val) (hp : p < 2 ^ (h - (l + 1))) a b,
          P a → P b → P (combine l p (Nat.lt_trans hl w.level.isLt) hp a b)) →
        P w.candLeft ∧ P w.candRight ∧ P w.honLeft ∧ P w.honRight) := by
  induction k with
  | zero =>
    exact absurd
      (by simpa only [merkleClimb_zero, merkleNode, Nat.pow_zero, Nat.div_one] using hsame) hdiff0
  | succ l ih =>
    simp only [findMerkleClimbCollision]
    set curL := merkleClimb h combine idx leaf path l (by omega)
    set honL := merkleNode h combine leaves l (idx.val / 2 ^ l) (by omega) (div_two_pow_lt idx.isLt)
    by_cases hcur : curL = honL
    · simp only [hcur, ↓reduceIte]
      obtain ⟨w, hw, hlt, hne, hcol, hinv⟩ := ih (by omega) hcur
      exact ⟨w, hw, Nat.lt_trans hlt (Nat.lt_succ_self l), hne, hcol, hinv⟩
    · simp only [hcur, ↓reduceIte]
      have hhonStep := merkleClimb_authPath h combine leaves idx (l + 1) hk
      simp only [merkleClimb] at hhonStep hsame
      rw [merkleClimb_authPath h combine leaves idx l (by omega)] at hhonStep
      by_cases heven : (idx.val / 2 ^ l) % 2 = 0 <;>
        simp only [heven, ↓reduceIte] at hsame hhonStep ⊢
      · refine ⟨_, rfl, Nat.lt_succ_self l, fun h => hcur (Prod.mk.inj h).1,
          hsame.trans hhonStep.symm, fun hlv hlf hp hc =>
            ⟨merkleClimb_inv h combine idx l (by omega) hlf (fun j hj => hp j (Nat.le_of_lt hj))
                (fun j hj => hc j _ hj _), hp ⟨l, by omega⟩ (Nat.le_refl l),
              merkleNode_inv h combine leaves l _ (by omega) _ hlv hc,
              merkleNode_inv h combine leaves l _ (by omega) _ hlv hc⟩⟩
      · refine ⟨_, rfl, Nat.lt_succ_self l, fun h => hcur (Prod.mk.inj h).2,
          hsame.trans hhonStep.symm, fun hlv hlf hp hc =>
            ⟨hp ⟨l, by omega⟩ (Nat.le_refl l),
              merkleClimb_inv h combine idx l (by omega) hlf (fun j hj => hp j (Nat.le_of_lt hj))
                (fun j hj => hc j _ hj _),
              merkleNode_inv h combine leaves l _ (by omega) _ hlv hc,
              merkleNode_inv h combine leaves l _ (by omega) _ hlv hc⟩⟩

end MerkleTree

end Cslib.Crypto
