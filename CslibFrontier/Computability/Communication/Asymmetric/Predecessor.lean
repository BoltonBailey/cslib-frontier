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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
  refine ⟨⟨r0.val, lt_of_lt_of_le r0.isLt (Nat.le_mul_of_pos_left n' hkB_pos)⟩, ?_⟩
  have hdiv : r0.val / n' = 0 := Nat.div_eq_of_lt r0.isLt
  have hmod : r0.val % n' = r0.val := Nat.mod_eq_of_lt r0.isLt
  simp [predBobEmbedY, predBobEmbedX, hdiv, hmod, hr0]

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
  · have hmem_emb (r : Fin nSmall) (hr : r ∈ candsSmall) : emb r ∈ candsBig := by
      simp only [candsBig, mem_filter, mem_univ, true_and, hemb_val]
      exact (hemb_le r).mpr (mem_filter.mp hr).2
    have hkmax : (candsBig.sup fun idx => (SBig idx).1) =
        lift (candsSmall.sup fun r => (SSmall r).1) := by
      apply le_antisymm
      · refine Finset.sup_le fun idx hidx => ?_
        rcases hdom idx (mem_filter.mp hidx).2 with ⟨r, hr, hkey, _⟩ | h
        · rw [hkey]
          exact hlift.mpr (Finset.le_sup (f := fun r => (SSmall r).1)
            (mem_filter.mpr ⟨mem_univ r, hr⟩))
        · exact (h _).1
      · obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image candsSmall (fun r => (SSmall r).1) hsmall
        have heq : (SSmall r).1 = candsSmall.sup fun r => (SSmall r).1 :=
          le_antisymm (Finset.le_sup (f := fun r => (SSmall r).1) hr)
            (Finset.sup_le fun r' hr' => hrmax r' hr')
        rw [← heq]
        have hle := Finset.le_sup (f := fun idx => (SBig idx).1) (hmem_emb r hr)
        rwa [hemb_val] at hle
    constructor
    · rintro ⟨idx, hidx, hkey, hcol⟩
      rw [hkmax] at hkey
      rcases hdom idx (mem_filter.mp hidx).2 with ⟨r, hr, hkeq, hceq⟩ | h
      · have heq : lift (SSmall r).1 = lift (candsSmall.sup fun r => (SSmall r).1) :=
          hkeq.symm.trans hkey
        exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩,
          le_antisymm (hlift.mp heq.le) (hlift.mp heq.ge), hceq ▸ hcol⟩
      · exact absurd hkey (ne_of_lt ((h _).2 hcol))
    · rintro ⟨r, hr, hkey, hcol⟩
      refine ⟨emb r, hmem_emb r hr, by rw [hemb_val, hkmax, hkey], ?_⟩
      rw [hemb_val]
      exact hcol
  · constructor
    · rintro ⟨idx, hidx, -, -⟩
      obtain ⟨r, hr⟩ := hne ⟨idx, (mem_filter.mp hidx).2⟩
      exact absurd ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩ hsmall
    · rintro ⟨r, hr, -, -⟩
      exact absurd ⟨r, hr⟩ hsmall

private theorem colorPred_bobEmbed {m' rB kB n' : ℕ} (hkB : kB ≤ 2 ^ rB) (hn' : 0 < n')
    (j : Fin kB) (x' : Fin (2 ^ m')) {S : Fin kB → (Fin n' → Fin (2 ^ m') × Bool)}
    (hsent : HasZeroSentinel (S j)) :
    colorPred (m' + rB) (kB * n') (predBobEmbedX hkB (j, x')) (predBobEmbedY hkB hn' S) =
      colorPred m' n' x' (S j) := by
  let lift (v : Fin (2 ^ m')) : Fin (2 ^ (m' + rB)) := predBobEmbedX hkB (j, v)
  have hlift : ∀ {u v : Fin (2 ^ m')}, lift u ≤ lift v ↔ u ≤ v := by
    intro u v
    simp only [lift, predBobEmbedX, Fin.le_def]
    omega
  let mkIdx (r : Fin n') : Fin (kB * n') :=
    ⟨j.val * n' + r.val, by
      have h1 : (j.val + 1) * n' ≤ kB * n' := Nat.mul_le_mul_right n' j.isLt
      rw [Nat.add_mul, one_mul] at h1
      omega⟩
  have hmkIdx_val (r : Fin n') :
      predBobEmbedY hkB hn' S (mkIdx r) = (lift (S j r).1, (S j r).2) := by
    have hdiv : (mkIdx r).val / n' = j.val := by
      simp only [mkIdx]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn', Nat.div_eq_of_lt r.isLt, zero_add]
    have hmod : (mkIdx r).val % n' = r.val := by
      simp only [mkIdx]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    simp only [predBobEmbedY, lift, hdiv, hmod, Fin.eta]
  refine colorPred_eq_of_orderEmbed lift hlift mkIdx hmkIdx_val (fun _ => hlift) ?_ ?_
  · intro idx hle
    set j' : Fin kB := ⟨idx.val / n', Nat.div_lt_of_lt_mul (mul_comm kB n' ▸ idx.isLt)⟩
    set r' : Fin n' := ⟨idx.val % n', Nat.mod_lt idx.val hn'⟩
    change j'.val * 2 ^ m' + (S j' r').1.val ≤ j.val * 2 ^ m' + x'.val at hle
    by_cases hlt : j'.val < j.val
    · right
      intro v
      have hmul : (j'.val + 1) * 2 ^ m' ≤ j.val * 2 ^ m' := Nat.mul_le_mul_right _ hlt
      have hlt_key := (S j' r').1.isLt
      rw [Nat.add_mul, one_mul] at hmul
      change j'.val * 2 ^ m' + (S j' r').1.val ≤ j.val * 2 ^ m' + v.val ∧
        (_ → j'.val * 2 ^ m' + (S j' r').1.val < j.val * 2 ^ m' + v.val)
      exact ⟨by omega, fun _ => by omega⟩
    · have hjj : j' = j := Fin.ext (by
        by_contra hne
        have hmul : (j.val + 1) * 2 ^ m' ≤ j'.val * 2 ^ m' := Nat.mul_le_mul_right _ (by omega)
        have hlt_x := x'.isLt
        rw [Nat.add_mul, one_mul] at hmul
        omega)
      subst hjj
      refine Or.inl ⟨r', ?_, rfl, rfl⟩
      change (S j' r').1.val ≤ x'.val
      omega
  · intro _
    obtain ⟨r0, hr0⟩ := hsent
    refine ⟨r0, ?_⟩
    change (S j r0).1.val ≤ x'.val
    omega

/-- Base-`2 ^ m'` big-endian block encoding of `x : Fin kA → Fin (2 ^ m')`
into `Fin (2 ^ (kA * m'))`. -/
private def encodeBlocks {kA m' : ℕ} (x : Fin kA → Fin (2 ^ m')) : Fin (2 ^ (kA * m')) :=
  ⟨∑ j : Fin kA, (x j).val * (2 ^ m') ^ (kA - 1 - j.val), by
    have hlt : ∀ (r : ℕ) (f : Fin r → Fin (2 ^ m')),
        ∑ j : Fin r, (f j).val * (2 ^ m') ^ (r - 1 - j.val) < (2 ^ m') ^ r := by
      intro r
      induction r with
      | zero =>
          intro _
          simp
      | succ r ih =>
          intro f
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.succ_sub_one, Nat.sub_zero, Fin.val_succ]
          have hsub : ∀ j : Fin r, r - (j.val + 1) = r - 1 - j.val := fun _ => by omega
          simp_rw [hsub]
          have htail := ih (fun j => f j.succ)
          have hhead : (f 0).val + 1 ≤ 2 ^ m' := (f 0).isLt
          have hmul : ((f 0).val + 1) * (2 ^ m') ^ r ≤ (2 ^ m') ^ (r + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_right _ hhead
          rw [Nat.add_mul, one_mul] at hmul
          omega
    rw [mul_comm, pow_mul]
    exact hlt kA x⟩

/-- Place `x` in blocks `< i`, `v` in block `i`, and `0` in blocks `> i`. -/
private def embedBlock {kA m' : ℕ} (x : Fin kA → Fin (2 ^ m')) (i : Fin kA) (v : Fin (2 ^ m')) :
    Fin (2 ^ (kA * m')) :=
  encodeBlocks fun j : Fin kA =>
    if j < i then x j else if j = i then v else ⟨0, Nat.two_pow_pos m'⟩

/-- Split the big-endian block sum `encodeBlocks f` at coordinate `i` into `< i`, `i`, and `> i`. -/
private theorem encodeBlocks_split_at {kA m' : ℕ} (f : Fin kA → Fin (2 ^ m')) (i : Fin kA) :
    (encodeBlocks f).val =
      (∑ j ∈ univ.filter (· < i), (f j).val * (2 ^ m') ^ (kA - 1 - j.val)) +
      (f i).val * (2 ^ m') ^ (kA - 1 - i.val) +
      (∑ j ∈ univ.filter (i < ·), (f j).val * (2 ^ m') ^ (kA - 1 - j.val)) := by
  change ∑ j : Fin kA, _ = _
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ≤ i)]
  have hgt : univ.filter (fun j : Fin kA => ¬ j ≤ i) = univ.filter (i < ·) := by
    ext j
    simp
  have hle : univ.filter (· ≤ i) = insert i (univ.filter (· < i)) := by
    ext j
    simp [le_iff_lt_or_eq, or_comm]
  rw [hgt, hle, Finset.sum_insert (by simp), add_comm ((f i).val * _)]

private theorem embedBlock_val {kA m' : ℕ} (x : Fin kA → Fin (2 ^ m')) (i : Fin kA)
    (v : Fin (2 ^ m')) :
    (embedBlock x i v).val =
      (∑ j ∈ univ.filter (· < i), (x j).val * (2 ^ m') ^ (kA - 1 - j.val)) +
      v.val * (2 ^ m') ^ (kA - 1 - i.val) := by
  rw [embedBlock, encodeBlocks_split_at _ i]
  have hpref : ∑ j ∈ univ.filter (· < i),
      ((if j < i then x j else if j = i then v else ⟨0, Nat.two_pow_pos m'⟩).val *
        (2 ^ m') ^ (kA - 1 - j.val)) =
      ∑ j ∈ univ.filter (· < i), (x j).val * (2 ^ m') ^ (kA - 1 - j.val) :=
    Finset.sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
  have hsuf : ∑ j ∈ univ.filter (i < ·),
      ((if j < i then x j else if j = i then v else ⟨0, Nat.two_pow_pos m'⟩).val *
        (2 ^ m') ^ (kA - 1 - j.val)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hgt : i < j := (mem_filter.mp hj).2
      simp [not_lt.mpr hgt.le, hgt.ne']
  rw [hpref, hsuf, add_zero]
  simp

private theorem embedBlock_le_iff {kA m' : ℕ} (x : Fin kA → Fin (2 ^ m')) (i : Fin kA)
    {v₁ v₂ : Fin (2 ^ m')} :
    embedBlock x i v₁ ≤ embedBlock x i v₂ ↔ v₁ ≤ v₂ := by
  change (embedBlock x i v₁).val ≤ (embedBlock x i v₂).val ↔ v₁.val ≤ v₂.val
  rw [embedBlock_val, embedBlock_val]
  have hB : 0 < (2 ^ m') ^ (kA - 1 - i.val) := pow_pos (Nat.two_pow_pos m') _
  refine ⟨fun h => Nat.le_of_mul_le_mul_right (by omega) hB, fun h => ?_⟩
  have := Nat.mul_le_mul_right ((2 ^ m') ^ (kA - 1 - i.val)) h
  omega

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

/-- Lexicographic comparison of big-endian block encodings agreeing on all blocks `< i` and with
zeros after `i` on the left-hand side. -/
private theorem encodeBlocks_le_iff {kA m' : ℕ} (x : Fin kA → Fin (2 ^ m')) (i : Fin kA)
    (v : Fin (2 ^ m')) :
    embedBlock x i v ≤ encodeBlocks x ↔ v ≤ x i := by
  have hsuf_x_lt :
      ∑ j ∈ univ.filter (i < ·), (x j).val * (2 ^ m') ^ (kA - 1 - j.val) <
        (2 ^ m') ^ (kA - 1 - i.val) := by
    set rem := kA - 1 - i.val
    let tailX : Fin rem → Fin (2 ^ m') := fun r => x ⟨i.val + 1 + r.val, by omega⟩
    have hsum_eq :
        ∑ j ∈ univ.filter (i < ·), (x j).val * (2 ^ m') ^ (kA - 1 - j.val) =
          (encodeBlocks tailX).val := by
      change _ = ∑ r : Fin rem, (tailX r).val * (2 ^ m') ^ (rem - 1 - r.val)
      refine Finset.sum_bij (fun j hj => ⟨j.val - (i.val + 1), by
          have : i.val < j.val := (mem_filter.mp hj).2
          omega⟩)
        (fun _ _ => mem_univ _)
        (fun a ha b hb h => by
          have ha' : i.val < a.val := (mem_filter.mp ha).2
          have hb' : i.val < b.val := (mem_filter.mp hb).2
          have hv : a.val - (i.val + 1) = b.val - (i.val + 1) := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun r _ => ⟨⟨i.val + 1 + r.val, by omega⟩,
          mem_filter.mpr ⟨mem_univ _, show i.val < i.val + 1 + r.val by omega⟩,
          Fin.ext (by
            dsimp only
            omega)⟩)
        (fun j hj => by
          have hj' : i.val < j.val := (mem_filter.mp hj).2
          have h1 : (⟨i.val + 1 + (j.val - (i.val + 1)), by omega⟩ : Fin kA) = j :=
            Fin.ext (by
              dsimp only
              omega)
          have h2 : rem - 1 - (j.val - (i.val + 1)) = kA - 1 - j.val := by omega
          simp only [tailX, h1, h2])
    rw [hsum_eq]
    calc (encodeBlocks tailX).val < 2 ^ (rem * m') := (encodeBlocks tailX).isLt
      _ = (2 ^ m') ^ rem := by rw [mul_comm, pow_mul]
  change (embedBlock x i v).val ≤ (encodeBlocks x).val ↔ v.val ≤ (x i).val
  rw [embedBlock_val, encodeBlocks_split_at x i]
  set B := (2 ^ m') ^ (kA - 1 - i.val)
  constructor
  · intro hle
    by_contra hgt
    have h2 : ((x i).val + 1) * B ≤ v.val * B := Nat.mul_le_mul_right B (by omega)
    rw [Nat.add_mul, one_mul] at h2
    omega
  · intro hle
    have h2 : v.val * B ≤ (x i).val * B := Nat.mul_le_mul_right B hle
    omega

private theorem colorPred_aliceEmbed {kA m' n' : ℕ} (x : Fin kA → Fin (2 ^ m')) (i : Fin kA)
    {S' : Fin n' → Fin (2 ^ m') × Bool} (hsent : HasZeroSentinel S') :
    colorPred (kA * m') (n' + 1) (encodeBlocks x) (predAliceEmbedY ⟨i, fun j _ => x j, S'⟩) =
      colorPred m' n' (x i) S' := by
  have hcast (r : Fin n') :
      predAliceEmbedY ⟨i, fun j _ => x j, S'⟩ r.castSucc = (embedBlock x i (S' r).1, (S' r).2) := by
    simp only [predAliceEmbedY, Fin.lastCases_castSucc, embedBlock]
    congr 2
  refine colorPred_eq_of_orderEmbed (embedBlock x i) (embedBlock_le_iff x i) Fin.castSucc
    hcast (fun r => encodeBlocks_le_iff x i (S' r).1) ?_ ?_
  · intro idx hle
    induction idx using Fin.lastCases with
    | last =>
        right
        intro v
        simp only [predAliceEmbedY, Fin.lastCases_last]
        exact ⟨Fin.zero_le _, by simp⟩
    | cast r =>
        rw [hcast] at hle ⊢
        exact Or.inl ⟨r, (encodeBlocks_le_iff x i (S' r).1).mp hle, rfl, rfl⟩
  · intro _
    obtain ⟨r0, hr0⟩ := hsent
    refine ⟨r0, ?_⟩
    change (S' r0).1.val ≤ (x i).val
    omega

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
  | 0 => by
      simp [predHardM]
      omega
  | r + 1 => by
      have ih := predHardM_le (rB := rB) hkA r
      simp only [predHardM, pow_succ]
      have h1 : 2 * rB ≤ kA * rB := Nat.mul_le_mul_right rB hkA
      nlinarith

private theorem predHardN_add_one_le {kB : ℕ} (hkB : 2 ≤ kB) :
    ∀ r, predHardN kB r + 1 ≤ 2 * kB ^ r
  | 0 => by simp [predHardN]
  | r + 1 => by
      have ih := predHardN_add_one_le hkB r
      simp only [predHardN, pow_succ]
      nlinarith

private theorem predHardN_le {kB : ℕ} (hkB : 2 ≤ kB) (r : ℕ) :
    predHardN kB r ≤ 2 * kB ^ r :=
  Nat.le_of_succ_le (predHardN_add_one_le hkB r)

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
  | 0, P => by
      cases P with
      | output z =>
          simp only [Nat.cast_zero, zero_mul, add_zero, AsymProto.distError, AsymProto.run_output,
            predHardDist]
          rw [PMF.sum_map_mul]
          have hval (c : Bool) :
              colorPred 1 1 ⟨0, Nat.two_pow_pos 1⟩ (fun _ => (⟨0, Nat.two_pow_pos 1⟩, c)) = c := by
            cases c <;> decide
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
      -- Step 1: Pull `P` back along Alice-prefix embedding to `aliceElimPrefix kA`.
      let P_alice := P.comap encodeBlocks predAliceEmbedY
      have hP_alice_err :
          P_alice.distError (aliceElimDist kA hkA νBob)
            (aliceElimPrefix kA (colorPred (predHardM kA rB r + rB) (kB * predHardN kB r))) =
          P.distError (predHardDist kA kB hkA hkB (r + 1))
            (colorPred (kA * (predHardM kA rB r + rB)) (kB * predHardN kB r + 1)) := by
        refine AsymProto.distError_comap_of_support encodeBlocks predAliceEmbedY P _ _ _ ?_
        rintro ⟨x, ⟨i, prev, S⟩⟩ hq
        obtain ⟨rfl, hS_bob⟩ := mem_support_aliceElimDist hkA νBob hq
        supp_cases hS_bob [νBob] with ⟨_, ⟨⟨⟨j, x'⟩, Svec⟩, hqb, rfl⟩, rfl⟩
        have hsent_all : ∀ j' : Fin kB, HasZeroSentinel (Svec j') := fun j' => by
          rcases (PMF.mem_support_map_iff _ _ _).mp (mem_support_bobElimDist hkB νr hqb j') with
            ⟨xyr, hxyr, hxyr_eq⟩
          exact hxyr_eq ▸ predHardDist_hasZero kA kB hkA hkB r xyr hxyr
        exact colorPred_aliceEmbed x i (predBobEmbed_hasZero hkBle hkB (predHardN_pos r) hsent_all)
      -- Step 2: Eliminate Alice's first `a`-bit message.
      obtain ⟨P_bob, hP_bob⟩ := dist_round_elim_alice_prefix hkA νBob
        (colorPred (predHardM kA rB r + rB) (kB * predHardN kB r)) P_alice hP_alice_err.le
      -- Step 3: Pull `P_bob` back along Bob-bucket embedding to `bobElim kB`.
      let P_bob' := P_bob.comap (predBobEmbedX hkBle) (predBobEmbedY hkBle (predHardN_pos r))
      have hP_bob'_err :
          P_bob'.distError (bobElimDist kB hkB νr)
            (bobElim kB (colorPred (predHardM kA rB r) (predHardN kB r))) =
          P_bob.distError νBob (colorPred (predHardM kA rB r + rB) (kB * predHardN kB r)) := by
        refine AsymProto.distError_comap_of_support (predBobEmbedX hkBle)
          (predBobEmbedY hkBle (predHardN_pos r)) P_bob _ _ _ ?_
        rintro ⟨⟨j, x'⟩, Svec⟩ hqb
        dsimp only
        rcases (PMF.mem_support_map_iff _ _ _).mp (mem_support_bobElimDist hkB νr hqb j) with
          ⟨xyr, hxyr, hxyr_eq⟩
        exact colorPred_bobEmbed hkBle (predHardN_pos r) j x'
          (hxyr_eq ▸ predHardDist_hasZero kA kB hkA hkB r xyr hxyr)
      -- Step 4: Eliminate Bob's `b`-bit message.
      obtain ⟨P_next, hP_next⟩ := dist_round_elim_bob hkB νr
        (colorPred (predHardM kA rB r) (predHardN kB r)) P_bob' (hP_bob'_err.le.trans hP_bob)
      have ih := colorPred_hardDist_error_ge hkA hkB r P_next
      have hfinal :
          P.distError (predHardDist kA kB hkA hkB (r + 1))
            (colorPred (kA * (predHardM kA rB r + rB)) (kB * predHardN kB r + 1)) +
            Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
            Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (kB : ℝ))) +
            (r : ℝ) * (Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
              Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (kB : ℝ)))) =
          P.distError (predHardDist kA kB hkA hkB (r + 1))
            (colorPred (kA * (predHardM kA rB r + rB)) (kB * predHardN kB r + 1)) +
            ((r + 1 : ℕ) : ℝ) * (Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
              Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (kB : ℝ)))) := by
        push_cast
        ring
      exact ih.trans ((add_le_add hP_next le_rfl).trans (le_of_eq hfinal))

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
    colorPred m n (predMonoEmbedX hm x) (predMonoEmbedY hm hn₀ S) = colorPred m₀ n₀ x S := by
  let idxOf (idx : Fin n) : Fin n₀ := if h : idx.val < n₀ then ⟨idx.val, h⟩ else ⟨0, hn₀⟩
  refine colorPred_eq_of_orderEmbed (predMonoEmbedX hm) (fun {_ _} => Iff.rfl)
    (fun r => ⟨r.val, lt_of_lt_of_le r.isLt hn⟩)
    (fun r => by simp [predMonoEmbedY, r.isLt]) (fun _ => Iff.rfl) ?_ ?_
  · intro idx hle
    exact Or.inl ⟨idxOf idx, hle, rfl, rfl⟩
  · rintro ⟨idx, hle⟩
    exact ⟨idxOf idx, hle⟩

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
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r (by omega)
  have hkA_ge2 : 2 ≤ kA := by
    have hpos := Nat.mul_pos ha hr2
    dsimp only [kA]
    rw [mul_assoc]
    omega
  have hkB_ge2 : 2 ≤ kB := by
    have hpos := Nat.mul_pos hb hr2
    dsimp only [kB]
    rw [mul_assoc]
    omega
  by_contra hnot
  push Not at hnot
  obtain ⟨hm_ge, hn_ge⟩ := hnot
  have hm0_le : predHardM kA rB r ≤ m :=
    (Nat.le_add_right _ _).trans ((predHardM_le hkA_ge2 r).trans hm_ge)
  have hn0_le : predHardN kB r ≤ n := (predHardN_le hkB_ge2 r).trans hn_ge
  let ν0 := predHardDist kA kB (by omega) (by omega) r
  let embX := predMonoEmbedX hm0_le
  let embY := predMonoEmbedY (n := n) hm0_le (predHardN_pos (kB := kB) r)
  obtain ⟨P, hP⟩ := hsol.exists_distError_le (ν0.map fun xy => (embX xy.1, embY xy.2))
  have hP0_err :
      (P.comap embX embY).distError ν0
        (colorPred (predHardM kA rB r) (predHardN kB r)) ≤ 1 / 6 := by
    rw [AsymProto.distError_comap_of_support embX embY P ν0 (colorPred m n) _
      (fun q _ => colorPred_mono_embed hm0_le (predHardN_pos r) hn0_le q.1 q.2)]
    exact hP
  have hlb := colorPred_hardDist_error_ge (a := a) (b := b) (by omega : 0 < kA) (by omega : 0 < kB)
    r (P.comap embX embY)
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hsqrt (c : ℕ) (hc : 1 ≤ c) :
      (r : ℝ) * Real.sqrt ((c : ℝ) * Real.log 2 / (2 * ((72 * c * r ^ 2 : ℕ) : ℝ))) < 1 / 12 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hsq : Real.sqrt ((c : ℝ) * Real.log 2 / (2 * ((72 * c * r ^ 2 : ℕ) : ℝ))) <
        1 / (12 * (r : ℝ)) := by
      rw [Real.sqrt_lt' (by positivity), div_pow, one_pow, mul_pow]
      have hden : 2 * ((72 * c * r ^ 2 : ℕ) : ℝ) = (c : ℝ) * (12 ^ 2 * (r : ℝ) ^ 2) := by
        push_cast
        ring
      rw [hden, mul_div_mul_left _ _ hc_pos.ne']
      exact div_lt_div_of_pos_right hlog2_lt (by positivity)
    have hmul := mul_lt_mul_of_pos_left hsq hr_pos
    have hcancel : (r : ℝ) * (1 / (12 * (r : ℝ))) = 1 / 12 := by field_simp [hr_pos.ne']
    linarith
  rw [mul_add] at hlb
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
  dsimp only
  let P : AsymProto (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool
      (max (Nat.clog 2 S) 1) w (2 * (r + 1)) true :=
    (ds.toAsymProto hS r).padRound
  let μP : PublicCoinAsym (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool
      (max (Nat.clog 2 S) 1) w (2 * (r + 1)) true := PMF.pure P
  have hsol : μP.Solves (1 / 6) (colorPred m n) := by
    intro x T
    have hrunP : P.run x T = colorPred m n x T := by
      rw [AsymProto.run_padRound, ds.run_toAsymProto hS hrun x T, hds x T]
    change PMF.errorProb _ (PMF.pure P) (x, T) ≤ 1 / 6
    rw [PMF.errorProb_pure]
    simp [hrunP]
  exact colorPred_publicCoin_lower_bound (r := r + 1) (by omega) (le_max_right _ _) hw μP hsol

/-- **Exact zero-error deterministic round-elimination lower bound for Predecessor**:
for any `1 ≤ a`, `1 ≤ b`, `r : ℕ`, if a deterministic `2 * r`-round `[a, b]`-bit Alice-first
protocol solves `colorPred m n` with zero error, then
`m < (2 * b + 1) * (2 ^ a) ^ r ∨ n < 2 * (2 ^ b) ^ r`. -/
theorem colorPred_det_lower_bound {m n a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (P : AsymProto (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool a b (2 * r) true)
    (hP : ∀ x S, P.run x S = colorPred m n x S) :
    m < (2 * b + 1) * (2 ^ a) ^ r ∨ n < 2 * (2 ^ b) ^ r := by
  classical
  set kA := 2 ^ a
  set kB := 2 ^ b
  have hkA_ge2 : 2 ≤ kA := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha
  have hkB_ge2 : 2 ≤ kB := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hb
  by_contra hnot
  push Not at hnot
  obtain ⟨hm_ge, hn_ge⟩ := hnot
  have hm0_le : predHardM kA b r ≤ m :=
    (Nat.le_add_right _ _).trans ((predHardM_le hkA_ge2 r).trans hm_ge)
  have hn0_le : predHardN kB r ≤ n := (predHardN_le hkB_ge2 r).trans hn_ge
  let Sent (m' n' : ℕ) := {S : Fin n' → Fin (2 ^ m') × Bool // HasZeroSentinel S}
  have himp : ∀ (r' : ℕ)
      (Q : AsymProto (Fin (2 ^ predHardM kA b r')) (Sent (predHardM kA b r') (predHardN kB r'))
        Bool a b (2 * r') true),
      (∀ x S, Q.run x S = colorPred (predHardM kA b r') (predHardN kB r') x S.val) → False := by
    intro r'
    induction r' with
    | zero =>
        intro Q hQ
        cases Q with
        | output z =>
            have hf := hQ ⟨0, Nat.two_pow_pos 1⟩
              ⟨fun _ => (⟨0, Nat.two_pow_pos 1⟩, false), ⟨⟨0, by simp [predHardN]⟩, rfl⟩⟩
            have ht := hQ ⟨0, Nat.two_pow_pos 1⟩
              ⟨fun _ => (⟨0, Nat.two_pow_pos 1⟩, true), ⟨⟨0, by simp [predHardN]⟩, rfl⟩⟩
            simp only [AsymProto.run_output, predHardM, predHardN] at hf ht
            have h0 : colorPred 1 1 ⟨0, Nat.two_pow_pos 1⟩
                (fun _ => (⟨0, Nat.two_pow_pos 1⟩, false)) = false := by decide
            have h1 : colorPred 1 1 ⟨0, Nat.two_pow_pos 1⟩
                (fun _ => (⟨0, Nat.two_pow_pos 1⟩, true)) = true := by decide
            rw [h0] at hf
            rw [h1] at ht
            cases hf.symm.trans ht
    | succ r' ih =>
        intro Q hQ
        dsimp only [predHardM, predHardN] at Q hQ
        let Q_alice := Q.comap encodeBlocks
          fun (⟨i, prev, S⟩ : PrefixBobInput kA (Fin (2 ^ (predHardM kA b r' + b)))
            (Sent (predHardM kA b r' + b) (kB * predHardN kB r'))) =>
            ⟨predAliceEmbedY ⟨i, prev, S.val⟩, predAliceEmbedY_hasZero _⟩
        obtain ⟨Q_bob, hQ_bob⟩ := det_round_elim_alice_prefix (le_rfl : 2 ^ a ≤ kA)
          (fun x (S : Sent (predHardM kA b r' + b) (kB * predHardN kB r')) =>
            colorPred (predHardM kA b r' + b) (kB * predHardN kB r') x S.val)
          Q_alice (fun x i S => by
            dsimp only [Q_alice]
            rw [AsymProto.run_comap, hQ]
            exact colorPred_aliceEmbed x i S.property)
        have : Nonempty (Sent (predHardM kA b r') (predHardN kB r')) :=
          ⟨⟨fun _ => (⟨0, Nat.two_pow_pos _⟩, false), ⟨⟨0, predHardN_pos r'⟩, rfl⟩⟩⟩
        let Q_bob' := Q_bob.comap (predBobEmbedX le_rfl)
          fun (Svec : Fin kB → Sent (predHardM kA b r') (predHardN kB r')) =>
            ⟨predBobEmbedY le_rfl (predHardN_pos r') (fun j => (Svec j).val),
              predBobEmbed_hasZero le_rfl (by omega) (predHardN_pos r')
                (fun j => (Svec j).property)⟩
        obtain ⟨Q_next, hQ_next⟩ := det_round_elim_bob (le_rfl : 2 ^ b ≤ kB)
          (fun x (S : Sent (predHardM kA b r') (predHardN kB r')) =>
            colorPred (predHardM kA b r') (predHardN kB r') x S.val)
          Q_bob' (fun j x Svec => by
            dsimp only [Q_bob']
            rw [AsymProto.run_comap, hQ_bob]
            exact colorPred_bobEmbed le_rfl (predHardN_pos r') j x (Svec j).property)
        exact ih Q_next hQ_next
  exact himp r
    (P.comap (predMonoEmbedX hm0_le) fun S => predMonoEmbedY hm0_le (predHardN_pos r) S.val)
    fun x S => by
      rw [AsymProto.run_comap, hP]
      exact colorPred_mono_embed hm0_le (predHardN_pos r) hn0_le x S.val

end Cslib.Communication
