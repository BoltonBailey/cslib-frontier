/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Asymmetric.CellProbe
import CslibFrontier.Computability.Communication.Asymmetric.RoundElim
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Positivity

/-!
# Unconditional asymmetric communication and static cell-probe Predecessor lower bounds

This module defines the Boolean colored predecessor problem (`colorPred`) on `Fin (2 ^ m)` with `n`
elements and proves the unconditional asymmetric communication and static cell-probe lower bounds
of [Sen and Venkatesh, Section 5, Theorem 1][SenVenkatesh2008] and
[Miltersen, Nisan, Safra and Wigderson, Section 4.2, Theorem 13][MiltersenNisanSafraWigderson1998],
by alternating Alice-prefix and Bob-bucket self-reductions via Round Elimination
(`Asymmetric.RoundElim`).

## Main definitions

* `Cslib.Communication.colorPred`: Boolean colored predecessor problem on `Fin (2 ^ m)` with `n`
  table entries.

## Main results

* `Cslib.Communication.colorPred_publicCoin_lower_bound`: unconditional public-coin `[a, b]`-bit
  asymmetric communication lower bound for `colorPred m n`.
* `Cslib.Communication.colorPred_staticCellProbe_lower_bound`: unconditional static cell-probe
  lower bound for `colorPred m n`.
* `Cslib.Communication.colorPred_det_lower_bound`: exact zero-error deterministic round-elimination
  lower bound for `colorPred m n`.

## References

* [P. B. Miltersen, N. Nisan, S. Safra, A. Wigderson, *On Data Structures and Asymmetric
  Communication Complexity*][MiltersenNisanSafraWigderson1998]
* [P. Sen, S. Venkatesh, *Lower Bounds for Predecessor Searching in the Cell Probe
  Model*][SenVenkatesh2008]
-/

public section

namespace Cslib.Communication

open Finset Cslib.Probability
open scoped BigOperators

-- Keep the finite supremum in colorPred executable.
attribute [-instance] Fin.completeLinearOrder in
/-- **Colored Predecessor** on `m`-bit integers (`Fin (2 ^ m)`) with a table `S` of `n` colored
elements `(key, color)`: returns `true` iff among all entries of `S` with `key ≤ x`, the maximum
key occurs with color `true`. (Returns `false` when no key is `≤ x`.) -/
@[expose]
def colorPred (m n : ℕ) (x : Fin (2 ^ m)) (S : Fin n → Fin (2 ^ m) × Bool) : Bool :=
  let cands := univ.filter fun idx : Fin n => (S idx).1 ≤ x
  let kmax := cands.sup fun idx => (S idx).1
  decide (∃ idx ∈ cands, (S idx).1 = kmax ∧ (S idx).2 = true)

/-- A table `S : Fin n → Fin (2 ^ m) × Bool` has a **`0`-sentinel** when some entry has key `0`. -/
private def HasZeroSentinel {m n : ℕ} (S : Fin n → Fin (2 ^ m) × Bool) : Prop :=
  ∃ idx : Fin n, (S idx).1.val = 0

/-- Embed `bobElim kB (colorPred m' n')` into `colorPred (m' + rB) (kB * n')` (`kB ≤ 2 ^ rB`)
on tables with a `0`-sentinel, by placing bucket `j` at `j * 2 ^ m' + key`. -/
private def predBobEmbedX {m' rB kB : ℕ} (hkB : kB ≤ 2 ^ rB)
    (ax : Fin kB × Fin (2 ^ m')) : Fin (2 ^ (m' + rB)) :=
  ⟨ax.1.val * 2 ^ m' + ax.2.val, by
    rw [pow_add, mul_comm (2 ^ m') (2 ^ rB)]
    have h1 : (ax.1.val + 1) * 2 ^ m' ≤ kB * 2 ^ m' := Nat.mul_le_mul_right _ ax.1.isLt
    have h2 : kB * 2 ^ m' ≤ 2 ^ rB * 2 ^ m' := Nat.mul_le_mul_right _ hkB
    have h3 := ax.2.isLt
    rw [Nat.add_mul, one_mul] at h1
    omega⟩

private def predBobEmbedY {m' rB kB n' : ℕ} (hkB : kB ≤ 2 ^ rB) (hn' : 0 < n')
    (S : Fin kB → (Fin n' → Fin (2 ^ m') × Bool)) : Fin (kB * n') → Fin (2 ^ (m' + rB)) × Bool :=
  fun idx =>
    let j : Fin kB := ⟨idx.val / n', Nat.div_lt_of_lt_mul (mul_comm kB n' ▸ idx.isLt)⟩
    let r : Fin n' := ⟨idx.val % n', Nat.mod_lt idx.val hn'⟩
    (predBobEmbedX hkB (j, (S j r).1), (S j r).2)

private theorem predBobEmbed_hasZero {m' rB kB n' : ℕ} (hkB : kB ≤ 2 ^ rB) (hkB_pos : 0 < kB)
    (hn' : 0 < n') {S : Fin kB → (Fin n' → Fin (2 ^ m') × Bool)}
    (hsent : ∀ j, HasZeroSentinel (S j)) :
    HasZeroSentinel (predBobEmbedY hkB hn' S) := by
  obtain ⟨r0, hr0⟩ := hsent ⟨0, hkB_pos⟩
  exact ⟨⟨r0.val, lt_of_lt_of_le r0.isLt (Nat.le_mul_of_pos_left n' hkB_pos)⟩, by
    simp [predBobEmbedY, predBobEmbedX, Nat.div_eq_of_lt r0.isLt, Nat.mod_eq_of_lt r0.isLt, hr0]⟩

/-- Generic order-embedding transfer for `colorPred`: if `lift` is an order embedding on keys and
`emb` embeds every entry of `SSmall` into `SBig` preserving `≤ x` and colors, while every
remaining `≤ xBig` entry of `SBig` either matches an `≤ xSmall` entry of `SSmall` or lies below
all lifted keys (strictly when its color is `true`), then `colorPred` agrees. -/
private theorem colorPred_eq_of_orderEmbed {mBig nBig mSmall nSmall : ℕ}
    {xBig : Fin (2 ^ mBig)} {SBig : Fin nBig → Fin (2 ^ mBig) × Bool}
    {xSmall : Fin (2 ^ mSmall)} {SSmall : Fin nSmall → Fin (2 ^ mSmall) × Bool}
    (lift : Fin (2 ^ mSmall) → Fin (2 ^ mBig))
    (hlift : ∀ {u v}, lift u ≤ lift v ↔ u ≤ v)
    (emb : Fin nSmall → Fin nBig)
    (hemb_val : ∀ r, SBig (emb r) = (lift (SSmall r).1, (SSmall r).2))
    (hemb_le : ∀ r, lift (SSmall r).1 ≤ xBig ↔ (SSmall r).1 ≤ xSmall)
    (hdom : ∀ idx, (SBig idx).1 ≤ xBig →
      (∃ r, (SSmall r).1 ≤ xSmall ∧ (SBig idx).1 = lift (SSmall r).1 ∧
        (SBig idx).2 = (SSmall r).2) ∨
      (∀ v, (SBig idx).1 ≤ lift v ∧ ((SBig idx).2 = true → (SBig idx).1 < lift v)))
    (hne : (∃ idx, (SBig idx).1 ≤ xBig) → ∃ r, (SSmall r).1 ≤ xSmall) :
    colorPred mBig nBig xBig SBig = colorPred mSmall nSmall xSmall SSmall := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [colorPred, decide_eq_true_eq]
  set candsBig := univ.filter fun idx : Fin nBig => (SBig idx).1 ≤ xBig
  set candsSmall := univ.filter fun r : Fin nSmall => (SSmall r).1 ≤ xSmall
  by_cases hsmall : candsSmall.Nonempty
  · have hmem_emb {r} (hr : r ∈ candsSmall) : emb r ∈ candsBig := by
      simpa only [candsBig, mem_filter, mem_univ, true_and, hemb_val, hemb_le] using
        (mem_filter.mp hr).2
    have hkmax : (candsBig.sup fun idx => (SBig idx).1) =
        lift (candsSmall.sup fun r => (SSmall r).1) := by
      refine le_antisymm (Finset.sup_le fun idx hidx => ?_) ?_
      · rcases hdom idx (mem_filter.mp hidx).2 with ⟨r, hr, hkey, _⟩ | h
        · exact hkey ▸ hlift.mpr (Finset.le_sup (f := fun r => (SSmall r).1)
            (mem_filter.mpr ⟨mem_univ r, hr⟩))
        · exact (h _).1
      · obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image candsSmall (fun r => (SSmall r).1) hsmall
        simpa only [le_antisymm (Finset.le_sup (f := fun r => (SSmall r).1) hr)
          (Finset.sup_le hrmax), hemb_val] using
          Finset.le_sup (f := fun idx => (SBig idx).1) (hmem_emb hr)
    refine ⟨fun ⟨idx, hidx, hkey, hcol⟩ => ?_, fun ⟨r, hr, hkey, hcol⟩ =>
      ⟨emb r, hmem_emb hr, by rw [hemb_val, hkmax, hkey],
        (congrArg Prod.snd (hemb_val r)).trans hcol⟩⟩
    rcases hdom idx (mem_filter.mp hidx).2 with ⟨r, hr, hkeq, hceq⟩ | h
    · have heq := hkeq.symm.trans (hkmax ▸ hkey)
      exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩,
        le_antisymm (hlift.mp heq.le) (hlift.mp heq.ge), hceq ▸ hcol⟩
    · exact absurd (hkmax ▸ hkey) (ne_of_lt ((h _).2 hcol))
  · exact ⟨fun ⟨idx, hidx, _, _⟩ => let ⟨r, hr⟩ := hne ⟨idx, (mem_filter.mp hidx).2⟩
      absurd ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩ hsmall,
      fun ⟨r, hr, _, _⟩ => absurd ⟨r, hr⟩ hsmall⟩

private theorem colorPred_bobEmbed {m' rB kB n' : ℕ} (hkB : kB ≤ 2 ^ rB) (hn' : 0 < n')
    (j : Fin kB) (x' : Fin (2 ^ m')) {S : Fin kB → (Fin n' → Fin (2 ^ m') × Bool)}
    (hsent : HasZeroSentinel (S j)) :
    colorPred (m' + rB) (kB * n') (predBobEmbedX hkB (j, x')) (predBobEmbedY hkB hn' S) =
      colorPred m' n' x' (S j) := by
  let lift (v : Fin (2 ^ m')) := predBobEmbedX hkB (j, v)
  have hlift : ∀ {u v : Fin (2 ^ m')}, lift u ≤ lift v ↔ u ≤ v := fun {_ _} =>
    add_le_add_iff_left (j.val * 2 ^ m')
  let mkIdx (r : Fin n') : Fin (kB * n') :=
    ⟨j.val * n' + r.val, by nlinarith [j.isLt, r.isLt]⟩
  refine colorPred_eq_of_orderEmbed lift hlift mkIdx (fun r => by
      simp [predBobEmbedY, lift, mkIdx, Nat.add_comm (j.val * n'),
        Nat.add_mul_div_right _ _ hn', Nat.add_mul_mod_self_right,
        Nat.div_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt])
    (fun _ => hlift) ?_ (fun _ =>
      let ⟨r0, hr0⟩ := hsent; ⟨r0, Fin.le_def.mpr (hr0.symm ▸ Nat.zero_le _)⟩)
  intro idx hle
  set j' : Fin kB := ⟨idx.val / n', Nat.div_lt_of_lt_mul (mul_comm kB n' ▸ idx.isLt)⟩
  set r' : Fin n' := ⟨idx.val % n', Nat.mod_lt idx.val hn'⟩
  change j'.val * 2 ^ m' + (S j' r').1.val ≤ j.val * 2 ^ m' + x'.val at hle
  rcases lt_or_eq_of_le (show j'.val ≤ j.val by nlinarith [(S j' r').1.isLt, x'.isLt]) with
    hlt | heq
  · have hlt' : j'.val * 2 ^ m' + (S j' r').1.val < j.val * 2 ^ m' := by
      nlinarith [(S j' r').1.isLt]
    exact Or.inr fun v => ⟨Nat.le_trans hlt'.le (Nat.le_add_right _ _),
      fun _ => Nat.lt_of_lt_of_le hlt' (Nat.le_add_right _ _)⟩
  · obtain rfl : j' = j := Fin.ext heq
    exact Or.inl ⟨r', Nat.le_of_add_le_add_left hle, rfl, rfl⟩

/-- Base-`2 ^ m'` big-endian block encoding of `x : Fin kA → Fin (2 ^ m')`
into `Fin (2 ^ (kA * m'))`. -/
private def encodeBlocks {m' : ℕ} : {kA : ℕ} → (Fin kA → Fin (2 ^ m')) → Fin (2 ^ (kA * m'))
  | 0, _ => ⟨0, by simp⟩
  | kA + 1, x =>
      ⟨(x 0).val * 2 ^ (kA * m') + (encodeBlocks (Fin.tail x)).val, by
        rw [Nat.add_mul, one_mul, pow_add]
        nlinarith [(x 0).isLt, (encodeBlocks (Fin.tail x)).isLt]⟩

/-- Place `x` in blocks `< i`, `v` in block `i`, and `0` in blocks `> i`. -/
private def embedBlock {kA m' : ℕ} (x : Fin kA → Fin (2 ^ m')) (i : Fin kA) (v : Fin (2 ^ m')) :
    Fin (2 ^ (kA * m')) :=
  encodeBlocks fun j : Fin kA =>
    if _ : j < i then x j else if j = i then v else ⟨0, Nat.two_pow_pos m'⟩

/-- Lexicographic comparison of big-endian block encodings agreeing on all blocks `< i` and with
zeros after `i` on the left-hand side. -/
private theorem encodeBlocks_le_of_prefix {m' : ℕ} :
    ∀ {kA : ℕ} {x y : Fin kA → Fin (2 ^ m')} (i : Fin kA),
      (∀ j < i, x j = y j) → (∀ j, i < j → (x j).val = 0) →
      (encodeBlocks x ≤ encodeBlocks y ↔ x i ≤ y i)
  | 0, _, _, i, _, _ => i.elim0
  | kA + 1, x, y, i, hpre, hsuf => by
      cases i using Fin.cases with
      | zero =>
          let rec h0 : ∀ {r} (z : Fin r → Fin (2 ^ m')),
              (∀ j, (z j).val = 0) → (encodeBlocks z).val = 0
            | 0, _, _ => rfl
            | _ + 1, z, hz => by simp [encodeBlocks, hz 0, h0 (Fin.tail z) fun j => hz j.succ]
          have h0x := h0 (Fin.tail x) fun j => hsuf j.succ (Fin.succ_pos j)
          change (x 0).val * 2 ^ (kA * m') + (encodeBlocks (Fin.tail x)).val ≤
              (y 0).val * 2 ^ (kA * m') + (encodeBlocks (Fin.tail y)).val ↔ (x 0).val ≤ (y 0).val
          exact ⟨fun h => by nlinarith [(encodeBlocks (Fin.tail y)).isLt], fun h =>
            (h0x ▸ (add_zero _).le).trans ((Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _))⟩
      | succ i' =>
          simpa only [encodeBlocks, Fin.le_def, Fin.tail, hpre 0 (Fin.succ_pos i'),
            add_le_add_iff_left] using encodeBlocks_le_of_prefix (x := Fin.tail x) (y := Fin.tail y)
              i' (fun j hj => hpre j.succ (Fin.succ_lt_succ_iff.mpr hj))
              (fun j hj => hsuf j.succ (Fin.succ_lt_succ_iff.mpr hj))

/-- Embed Bob's input `⟨i, prev, S'⟩` of `aliceElimPrefix kA (colorPred m' n')` into
`Fin (n' + 1) → Fin (2 ^ (kA * m')) × Bool`, placing `prev` in blocks `< i`, `S'` in block `i`,
`0` in blocks `> i`, plus a `(0, false)` sentinel at the extra slot `Fin.last n'`. -/
private def predAliceEmbedY {kA m' n' : ℕ} :
    PrefixBobInput kA (Fin (2 ^ m')) (Fin n' → Fin (2 ^ m') × Bool) →
      Fin (n' + 1) → Fin (2 ^ (kA * m')) × Bool
  | ⟨i, prev, S'⟩ =>
      Fin.lastCases (⟨0, Nat.two_pow_pos _⟩, false) fun r =>
        (encodeBlocks fun j : Fin kA =>
          if hlt : j < i then prev j hlt
          else if j = i then (S' r).1
          else ⟨0, Nat.two_pow_pos m'⟩,
          (S' r).2)

private theorem predAliceEmbedY_hasZero {kA m' n' : ℕ}
    (byIn : PrefixBobInput kA (Fin (2 ^ m')) (Fin n' → Fin (2 ^ m') × Bool)) :
    HasZeroSentinel (predAliceEmbedY byIn) := by
  rcases byIn with ⟨i, prev, S'⟩
  exact ⟨Fin.last n', by simp [predAliceEmbedY]⟩

private theorem colorPred_aliceEmbed {kA m' n' : ℕ} (x : Fin kA → Fin (2 ^ m')) (i : Fin kA)
    {S' : Fin n' → Fin (2 ^ m') × Bool} (hsent : HasZeroSentinel S') :
    colorPred (kA * m') (n' + 1) (encodeBlocks x) (predAliceEmbedY ⟨i, fun j _ => x j, S'⟩) =
      colorPred m' n' (x i) S' := by
  have hcast (r : Fin n') :
      predAliceEmbedY ⟨i, fun j _ => x j, S'⟩ r.castSucc = (embedBlock x i (S' r).1, (S' r).2) := by
    simp [predAliceEmbedY, embedBlock]
  have hle {y : Fin kA → Fin (2 ^ m')} (hy : ∀ j < i, x j = y j) (v : Fin (2 ^ m')) :
      embedBlock x i v ≤ encodeBlocks y ↔ v ≤ y i := by
    rw [embedBlock, encodeBlocks_le_of_prefix i
      (fun j hj => by simp [hj, hy j hj]) (fun j hj => by simp [not_lt.mpr hj.le, hj.ne'])]
    simp
  refine colorPred_eq_of_orderEmbed (embedBlock x i) (fun {u v} => by
      change embedBlock x i u ≤ encodeBlocks _ ↔ u ≤ v
      rw [hle (fun j hj => by simp [hj]) u]
      simp)
    Fin.castSucc hcast (fun r => hle (fun _ _ => rfl) (S' r).1) ?_
    (fun _ =>
      let ⟨r0, hr0⟩ := hsent
      ⟨r0, Fin.le_def.mpr (hr0.symm ▸ Nat.zero_le _)⟩)
  intro idx hle_idx
  induction idx using Fin.lastCases with
  | last => exact Or.inr fun _ => by simp [predAliceEmbedY]
  | cast r =>
      rw [hcast] at hle_idx ⊢
      exact Or.inl ⟨r, (hle (fun _ _ => rfl) (S' r).1).mp hle_idx, rfl, rfl⟩

/-- Inductive hard-instance dimensions `(m_r, n_r)` for `r` probe pairs with fanouts `(kA, kB)`
(`rB = Nat.clog 2 kB`):
* Base `r = 0`: `(1, 1)`
* Step `r + 1`: `m_{r+1} = kA * (m_r + rB)`, `n_{r+1} = kB * n_r + 1`. -/
private def predHardM (kA rB : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => kA * (predHardM kA rB r + rB)

private def predHardN (kB : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => kB * predHardN kB r + 1

private theorem predHardN_pos {kB : ℕ} : ∀ r, 1 ≤ predHardN kB r
  | 0 => le_rfl
  | r + 1 => by simp [predHardN]

private theorem predHardM_le {kA rB : ℕ} (hkA : 2 ≤ kA) :
    ∀ r, predHardM kA rB r + 2 * rB ≤ (2 * rB + 1) * kA ^ r
  | 0 => by rw [predHardM, pow_zero, mul_one, add_comm]
  | r + 1 => by
      simp only [predHardM, pow_succ]
      nlinarith [predHardM_le (rB := rB) hkA r]

private theorem predHardN_add_one_le {kB : ℕ} (hkB : 2 ≤ kB) :
    ∀ r, predHardN kB r + 1 ≤ 2 * kB ^ r
  | 0 => by simp [predHardN]
  | r + 1 => by
      simp only [predHardN, pow_succ]
      nlinarith [predHardN_add_one_le hkB r]

/-- Inductive hard distribution on `Fin (2 ^ predHardM kA rB r) × (Fin (predHardN kB r) → ...)`
matching the exact Alice-prefix and Bob-bucket self-reductions of `colorPred`, supported strictly
on tables with a `0`-sentinel. -/
private noncomputable def predHardDist (kA kB : ℕ) (hkA : 0 < kA) (hkB : 0 < kB) :
    (r : ℕ) → PMF (Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) ×
      (Fin (predHardN kB r) → Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) × Bool))
  | 0 =>
      (PMF.uniformOfFintype Bool).map fun b =>
        (⟨0, Nat.two_pow_pos 1⟩, fun _ => (⟨0, Nat.two_pow_pos 1⟩, b))
  | r + 1 =>
      let νr := predHardDist kA kB hkA hkB r
      let hkBle : kB ≤ 2 ^ Nat.clog 2 kB := Nat.le_pow_clog (by omega : 1 < 2) kB
      let νBob := (bobElimDist kB hkB νr).map fun q =>
        (predBobEmbedX hkBle q.1, predBobEmbedY hkBle (predHardN_pos r) q.2)
      (aliceElimDist kA hkA νBob).map fun q =>
        (encodeBlocks q.1, predAliceEmbedY q.2)

private theorem predHardDist_hasZero (kA kB : ℕ) (hkA : 0 < kA) (hkB : 0 < kB) :
    ∀ (r : ℕ) (xy : Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) ×
      (Fin (predHardN kB r) → Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) × Bool)),
      xy ∈ (predHardDist kA kB hkA hkB r).support → HasZeroSentinel xy.2
  | 0, xy, hxy => by
      supp_cases hxy [predHardDist]
      exact ⟨⟨0, by simp [predHardN]⟩, rfl⟩
  | r + 1, xy, hxy => by
      supp_cases hxy [predHardDist] with ⟨q, _, rfl⟩
      exact predAliceEmbedY_hasZero q.2

/-- Core inductive distributional lower bound for `colorPred` via alternating Alice-first and
Bob-first MNSW98 Round Elimination. -/
private theorem colorPred_hardDist_error_ge {a b kA kB : ℕ} (hkA : 0 < kA) (hkB : 0 < kB) :
    ∀ (r : ℕ) (P : AsymProto (Fin (2 ^ predHardM kA (Nat.clog 2 kB) r))
        (Fin (predHardN kB r) → Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) × Bool)
        Bool a b (2 * r) true),
      (1 / 2 : ℝ) ≤
        P.distError (predHardDist kA kB hkA hkB r)
          (colorPred (predHardM kA (Nat.clog 2 kB) r) (predHardN kB r)) +
        (r : ℝ) * (Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
          Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (kB : ℝ))))
  | 0, .output z => by
      have hval : ∀ c : Bool,
          colorPred 1 1 ⟨0, Nat.two_pow_pos 1⟩ (fun _ => (⟨0, Nat.two_pow_pos 1⟩, c)) = c := by
        decide
      simp only [Nat.cast_zero, zero_mul, add_zero, AsymProto.distError, AsymProto.run_output,
        predHardDist]
      rw [PMF.sum_map_mul]
      simp only [predHardM, predHardN, hval, PMF.uniformOfFintype_bool_apply_toReal,
        Fintype.sum_bool]
      cases z <;> norm_num
  | r + 1, P => by
      dsimp only [predHardM, predHardN] at P ⊢
      let rB := Nat.clog 2 kB
      have hkBle : kB ≤ 2 ^ rB := Nat.le_pow_clog (by omega : 1 < 2) kB
      let νr := predHardDist kA kB hkA hkB r
      let νBob := (bobElimDist kB hkB νr).map fun q =>
        (predBobEmbedX hkBle q.1, predBobEmbedY hkBle (predHardN_pos r) q.2)
      have hsent_bob {j x' Svec} (hqb : ((j, x'), Svec) ∈ (bobElimDist kB hkB νr).support)
          (j' : Fin kB) : HasZeroSentinel (Svec j') :=
        let ⟨xyr, hxyr, hxyr_eq⟩ :=
          (PMF.mem_support_map_iff _ _ _).mp (mem_support_bobElimDist hkB νr hqb j')
        hxyr_eq ▸ predHardDist_hasZero kA kB hkA hkB r xyr hxyr
      obtain ⟨P_bob, hP_bob⟩ := dist_round_elim_alice_prefix hkA νBob (colorPred _ _)
        (P.comap encodeBlocks predAliceEmbedY)
        (AsymProto.distError_comap_of_support _ _ P (aliceElimDist kA hkA νBob) (colorPred _ _) _
          fun ⟨x, ⟨i, prev, S⟩⟩ hq => by
            obtain ⟨rfl, hS_bob⟩ := mem_support_aliceElimDist hkA νBob hq
            supp_cases hS_bob [νBob] with ⟨_, ⟨⟨⟨j, x'⟩, Svec⟩, hqb, rfl⟩, rfl⟩
            exact colorPred_aliceEmbed x i
              (predBobEmbed_hasZero hkBle hkB (predHardN_pos r) (hsent_bob hqb))).le
      obtain ⟨P_next, hP_next⟩ := dist_round_elim_bob hkB νr (colorPred _ _)
        (P_bob.comap (predBobEmbedX hkBle) (predBobEmbedY hkBle (predHardN_pos r)))
        ((AsymProto.distError_comap_of_support _ _ P_bob (bobElimDist kB hkB νr) _ _
          fun ⟨⟨j, x'⟩, Svec⟩ hqb =>
            colorPred_bobEmbed hkBle (predHardN_pos r) j x' (hsent_bob hqb j)).le.trans hP_bob)
      refine (colorPred_hardDist_error_ge hkA hkB r P_next).trans
        ((add_le_add hP_next le_rfl).trans_eq ?_)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      ac_rfl

/-- Zero-extending keys from `Fin (2 ^ m₀)` to `Fin (2 ^ m)` (`m₀ ≤ m`). -/
private def predMonoEmbedX {m₀ m : ℕ} (hm : m₀ ≤ m) (x : Fin (2 ^ m₀)) : Fin (2 ^ m) :=
  ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hm)⟩

/-- Embedding a `Fin n₀`-table into `Fin n` (`0 < n₀`) by repeating slot `0` in extra slots. -/
private def predMonoEmbedY {m₀ n₀ m n : ℕ} (hm : m₀ ≤ m) (hn₀ : 0 < n₀)
    (S : Fin n₀ → Fin (2 ^ m₀) × Bool) : Fin n → Fin (2 ^ m) × Bool :=
  fun idx =>
    let r : Fin n₀ := if h : idx.val < n₀ then ⟨idx.val, h⟩ else ⟨0, hn₀⟩
    (predMonoEmbedX hm (S r).1, (S r).2)

/-- Embedding `colorPred m₀ n₀` into `colorPred m n` whenever `m₀ ≤ m` and `n₀ ≤ n` (`1 ≤ n₀`)
by zero-extending keys and repeating slot `0` in extra slots. -/
private theorem colorPred_mono_embed {m₀ n₀ m n : ℕ} (hm : m₀ ≤ m) (hn₀ : 0 < n₀) (hn : n₀ ≤ n)
    (x : Fin (2 ^ m₀)) (S : Fin n₀ → Fin (2 ^ m₀) × Bool) :
    colorPred m n (predMonoEmbedX hm x) (predMonoEmbedY hm hn₀ S) = colorPred m₀ n₀ x S :=
  let idxOf (idx : Fin n) : Fin n₀ := if h : idx.val < n₀ then ⟨idx.val, h⟩ else ⟨0, hn₀⟩
  colorPred_eq_of_orderEmbed (predMonoEmbedX hm) (fun {_ _} => Iff.rfl)
    (fun r => ⟨r.val, lt_of_lt_of_le r.isLt hn⟩)
    (fun r => by simp [predMonoEmbedY, r.isLt]) (fun _ => Iff.rfl)
    (fun idx hle => Or.inl ⟨idxOf idx, hle, rfl, rfl⟩)
    (fun ⟨idx, hle⟩ => ⟨idxOf idx, hle⟩)

/-- **Unconditional randomized asymmetric communication lower bound for Predecessor**
([Sen and Venkatesh, Section 5, Theorem 1][SenVenkatesh2008]; cf.
[Miltersen, Nisan, Safra and Wigderson, Section 4.2, Theorem 13][MiltersenNisanSafraWigderson1998]):
for any `1 ≤ r`, `1 ≤ a`, `1 ≤ b`, if a `2 * r`-round public-coin `[a, b]`-bit Alice-first protocol
solves `colorPred m n` with worst-case error at most `1 / 6`, then letting
`kA = 72 * a * r ^ 2` and `kB = 72 * b * r ^ 2`:
`m < (2 * Nat.clog 2 kB + 1) * kA ^ r ∨ n < 2 * kB ^ r`. -/
theorem colorPred_publicCoin_lower_bound {m n a b r : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (μ : PublicCoinAsym (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool a b (2 * r) true)
    (hsol : μ.Solves (1 / 6) (colorPred m n)) :
    let kA := 72 * a * r ^ 2
    let kB := 72 * b * r ^ 2
    m < (2 * Nat.clog 2 kB + 1) * kA ^ r ∨ n < 2 * kB ^ r := by
  dsimp only
  set kA := 72 * a * r ^ 2
  set kB := 72 * b * r ^ 2
  set rB := Nat.clog 2 kB
  have hge2 (c : ℕ) (hc : 1 ≤ c) : 2 ≤ 72 * c * r ^ 2 := by nlinarith
  by_contra! ⟨hm_ge, hn_ge⟩
  have hm0_le : predHardM kA rB r ≤ m :=
    (Nat.le_add_right _ _).trans ((predHardM_le (hge2 a ha) r).trans hm_ge)
  have hn0_le : predHardN kB r ≤ n :=
    (Nat.le_of_succ_le (predHardN_add_one_le (hge2 b hb) r)).trans hn_ge
  let ν0 := predHardDist kA kB (by positivity) (by positivity) r
  let embX := predMonoEmbedX hm0_le
  let embY := predMonoEmbedY (n := n) hm0_le (predHardN_pos (kB := kB) r)
  obtain ⟨P, hP⟩ := hsol.exists_distError_le (ν0.map fun xy => (embX xy.1, embY xy.2))
  rw [← AsymProto.distError_comap_of_support embX embY P ν0 (colorPred m n)
    (colorPred (predHardM kA rB r) (predHardN kB r))
    fun q _ => colorPred_mono_embed hm0_le (predHardN_pos r) hn0_le q.1 q.2] at hP
  have hlb := colorPred_hardDist_error_ge (a := a) (b := b) (by positivity) (by positivity) r
    (P.comap embX embY)
  have hsqrt (c : ℕ) (hc : 1 ≤ c) :
      (r : ℝ) * Real.sqrt ((c : ℝ) * Real.log 2 / (2 * ((72 * c * r ^ 2 : ℕ) : ℝ))) < 1 / 12 := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    rw [← lt_div_iff₀' hr_pos, Real.sqrt_lt' (by positivity), div_pow,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num),
      mul_pos hc_pos (sq_pos_of_pos hr_pos)]
  linarith [hsqrt a ha, hsqrt b hb]

/-- **Unconditional static cell-probe lower bound for Predecessor**
([Sen and Venkatesh, Section 5, Theorem 1][SenVenkatesh2008]; cf.
[Miltersen, Nisan, Safra and Wigderson, Section 4.2, Theorem 13][MiltersenNisanSafraWigderson1998]):
for any `1 ≤ S`, `1 ≤ w`, if a `StaticCellProbe` with `S` cells of `w`-bit words answers
`colorPred m n` in `r` probes, then letting `a = max (Nat.clog 2 S) 1`,
`kA = 72 * a * (r + 1) ^ 2`, `kB = 72 * w * (r + 1) ^ 2`:
`m < (2 * Nat.clog 2 kB + 1) * kA ^ (r + 1) ∨ n < 2 * kB ^ (r + 1)`. -/
theorem colorPred_staticCellProbe_lower_bound {m n S w r : ℕ}
    (hS : 1 ≤ S) (hw : 1 ≤ w)
    (ds : StaticCellProbe (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool S w)
    (hrun : ds.RunsInProbes r)
    (hds : ∀ x T, ds.eval x T = colorPred m n x T) :
    let a := max (Nat.clog 2 S) 1
    let kA := 72 * a * (r + 1) ^ 2
    let kB := 72 * w * (r + 1) ^ 2
    m < (2 * Nat.clog 2 kB + 1) * kA ^ (r + 1) ∨ n < 2 * kB ^ (r + 1) := by
  refine colorPred_publicCoin_lower_bound (r := r + 1) (by omega) (le_max_right _ _) hw
    (PMF.pure (ds.toAsymProto hS r).padRound) fun x T => ?_
  rw [PublicCoinAsym.errorProb, PMF.errorProb_pure, AsymProto.run_padRound,
    ds.run_toAsymProto hS hrun, hds]
  simp

/-- **Exact zero-error deterministic round-elimination lower bound for Predecessor**:
for any `1 ≤ a`, `1 ≤ b`, `r : ℕ`, if a deterministic `2 * r`-round `[a, b]`-bit Alice-first
protocol solves `colorPred m n` with zero error, then
`m < (2 * b + 1) * (2 ^ a) ^ r ∨ n < 2 * (2 ^ b) ^ r`. -/
theorem colorPred_det_lower_bound {m n a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (P : AsymProto (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool a b (2 * r) true)
    (hP : ∀ x S, P.run x S = colorPred m n x S) :
    m < (2 * b + 1) * (2 ^ a) ^ r ∨ n < 2 * (2 ^ b) ^ r := by
  set kA := 2 ^ a
  set kB := 2 ^ b
  have hkA_ge2 : 2 ≤ kA := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha
  have hkB_ge2 : 2 ≤ kB := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hb
  by_contra! ⟨hm_ge, hn_ge⟩
  have hm0_le : predHardM kA b r ≤ m :=
    (Nat.le_add_right _ _).trans ((predHardM_le hkA_ge2 r).trans hm_ge)
  have hn0_le : predHardN kB r ≤ n :=
    (Nat.le_of_succ_le (predHardN_add_one_le hkB_ge2 r)).trans hn_ge
  let Sent (m' n' : ℕ) := {S : Fin n' → Fin (2 ^ m') × Bool // HasZeroSentinel S}
  suffices ∀ (r' : ℕ)
      (Q : AsymProto (Fin (2 ^ predHardM kA b r')) (Sent (predHardM kA b r') (predHardN kB r'))
        Bool a b (2 * r') true),
      (∀ x S, Q.run x S = colorPred (predHardM kA b r') (predHardN kB r') x S.val) → False from
    this r (P.comap (predMonoEmbedX hm0_le) fun S => predMonoEmbedY hm0_le (predHardN_pos r) S.val)
      fun x S => by
        rw [AsymProto.run_comap, hP]
        exact colorPred_mono_embed hm0_le (predHardN_pos r) hn0_le x S.val
  intro r'
  induction r' with
  | zero =>
      rintro ⟨z⟩ hQ
      dsimp only [predHardM, predHardN] at hQ
      have h (c : Bool) : z = c := (hQ 0 ⟨fun _ => (0, c), ⟨0, rfl⟩⟩).trans
        (show colorPred 1 1 0 (fun _ => (0, c)) = c by cases c <;> decide)
      exact Bool.noConfusion ((h false).symm.trans (h true))
  | succ r' ih =>
      intro Q hQ
      dsimp only [predHardM, predHardN] at Q hQ
      obtain ⟨Q_bob, hQ_bob⟩ := det_round_elim_alice_prefix (le_rfl : 2 ^ a ≤ kA)
        (fun x (S : Sent _ _) => colorPred _ _ x S.val)
        (Q.comap encodeBlocks fun ⟨i, prev, S⟩ =>
          ⟨predAliceEmbedY ⟨i, prev, S.val⟩, predAliceEmbedY_hasZero _⟩)
        fun x i S => by
          rw [AsymProto.run_comap, hQ]
          exact colorPred_aliceEmbed x i S.prop
      have : Nonempty (Sent (predHardM kA b r') (predHardN kB r')) :=
        ⟨⟨fun _ => (0, false), ⟨⟨0, predHardN_pos r'⟩, rfl⟩⟩⟩
      obtain ⟨Q_next, hQ_next⟩ := det_round_elim_bob (le_rfl : 2 ^ b ≤ kB)
        (fun x (S : Sent _ _) => colorPred _ _ x S.val)
        (Q_bob.comap (predBobEmbedX le_rfl) fun Svec =>
          ⟨predBobEmbedY le_rfl (predHardN_pos r') (fun j => (Svec j).val),
            predBobEmbed_hasZero le_rfl (Nat.two_pow_pos b) (predHardN_pos r')
              fun j => (Svec j).prop⟩)
        fun j x Svec => by
          rw [AsymProto.run_comap, hQ_bob]
          exact colorPred_bobEmbed (S := fun j => (Svec j).val) le_rfl (predHardN_pos r') j x
            (Svec j).prop
      exact ih Q_next hQ_next

end Cslib.Communication
