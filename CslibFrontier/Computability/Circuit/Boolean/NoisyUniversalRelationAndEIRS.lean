/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.NoisyUniversalRelationAndEIRS.FRPU
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Foundations.Data.BitString.Flip
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Seeded Public-Coin `FRPU` Universal Relation and Error-Tolerant `KW_f ⋄ UR_m` Composition

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
error-tolerant communication complexity of `UR_n` and `KW_f ⋄ UR_m`:

1. **Distributional `UR_n` Lower Bounds & `FRPU` `Θ(log n + k)` Noisy Binary Search**
   [FeigeRaghavanPelegUpfal1994]: exact diagonal Cauchy–Schwarz
   (`universalRel_leafCount_lower_bound`) and single-flip leaf-count
   (`universalRel_hammingOne_lower_bound`) lower bounds, matched by specializing the arbitrary-
   horizon pure-`ℕ` FRPU noisy binary-search walk in
   `CslibFrontier.Computability.Circuit.Boolean.NoisyUniversalRelationAndEIRS.FRPU` to
   `T = 2 * Nat.clog 2 n + 2 * k` (`depth_frpuUniversalProtocol_le`,
   `frpuUniversalProtocol_error_le`).
2. **Error-Tolerant Single-Flip `log m` Block-Splice Composition & Seeded `KW_f ⋄ UR_m` Bounds:**
   a direct failure-weighted single-flip block-splice leaf-count inequality
   `formulaSize_mul_le_leafCount_add_eirsFailures` at the randomized `m * formulaSize f` scale
   (contributing `+ log₂ m` in depth, tailored to randomized `O(log m + r)` `UR_m` — not the
   deterministic linear-in-`m` `UR ⋄ UR` composition of [EdmondsImpagliazzoRudichSgall2001], and
   distinct from the deterministic `2 ^ m * formulaSize f` composition of
   [GavinskyMeirWeinsteinWigderson2017] in
   `CslibFrontier/Computability/Communication/UniversalCompositionEIRSGMWW.lean`). Averaging over a
   finite seed yields `m * formulaSize f ≤ 2 * L` when `2 * 4 ^ (k - 1) ≤ 2 ^ r` (`r ≥ 2 * k - 1`,
   `seeded_kwUniversalCompose_leaf_lower_bound`) and `2 ^ r ≤ 4 * L` when `r ≤ m`
   (`seeded_kwUniversalCompose_error_lower_bound`) even under two-sided consistency
   `∀ j, u j = v j ↔ x j = y j`, paired with a seeded sequential protocol of depth
   `≤ formulaDepth f + 20 * ⌈log₂ m⌉ + 20 * r` and error `≤ 2 ^ (-(r + 1))` under standard
   one-sided KRW consistency `∀ j, u j ≠ v j → x j ≠ y j`
   (`exists_seeded_kwUniversalCompose_protocol`, matching `Cslib.Communication.KWUniversalCompose`
   in `CslibFrontier/Computability/Communication/KRWUniversal.lean`). In the high-confidence window
   `2 * k - 1 ≤ r ≤ m`, both lower bounds fire simultaneously so the inner cost is `Θ(log m + r)`;
   for `r > m` (with `r ≥ 2 * k - 1`) only the leaf bound fires (since zero-error `UR_m` uses
   `O(m)` bits), and for `r < 2 * k - 1` (with `r ≤ m`) only the error bound fires.

## Main definitions

* `Cslib.Circuits.Boolean.universalRelFailures`: count of distinct pairs on which a protocol fails
  `UniversalRel (Fin n)`.
* `Cslib.Circuits.Boolean.hammingOneFailures`: count of single-bit-flip pairs on which a protocol
  misses the flipped bit.
* `Cslib.Circuits.Boolean.FRPUSeed`: finite public-coin seed type for `2 * ⌈log₂ n⌉ + 2 * k`
  steps of FRPU noisy binary search.
* `Cslib.Circuits.Boolean.frpuUniversalProtocol`: explicit finite-seed public-coin FRPU protocol
  for `UniversalRel (Fin n)`.
* `Cslib.Circuits.Boolean.KWURInput`: Alice/Bob input type for the composed KRW relation
  `KW_f ⋄ UR_m`.
* `Cslib.Circuits.Boolean.eirsBlockSplice`: single-flip block-splice map enforcing two-sided KRW
  consistency on every pair `(u, v)`.
* `Cslib.Circuits.Boolean.eirsFailures`: failure count across all valid two-sided-consistent
  single-flip spliced inputs for `f`.

## Main results

* `Cslib.Circuits.Boolean.universalRel_leafCount_lower_bound`: diagonal Cauchy–Schwarz leaf-count
  lower bound `4 ^ n ≤ 2 * p.leafCount * (universalRelFailures p + 2 ^ n)`.
* `Cslib.Circuits.Boolean.universalRel_hammingOne_lower_bound`: single-flip leaf-count lower bound
  `n * 2 ^ n ≤ 2 ^ n * p.leafCount + hammingOneFailures p`.
* `Cslib.Circuits.Boolean.depth_frpuUniversalProtocol_le`: worst-case depth bound
  `≤ 20 * Nat.clog 2 n + 20 * k` for `frpuUniversalProtocol`.
* `Cslib.Circuits.Boolean.frpuUniversalProtocol_error_le`: per-pair failure bound `≤ 2 ^ (-(k + 1))`
  over uniform `FRPUSeed n k` for `frpuUniversalProtocol`.
* `Cslib.Circuits.Boolean.formulaSize_mul_le_leafCount_add_eirsFailures`: exact error-tolerant
  single-flip `log m` block-splice leaf-count inequality for `KW_f ⋄ UR_m`.
* `Cslib.Circuits.Boolean.seeded_kwUniversalCompose_leaf_lower_bound`: seeded `KW_f ⋄ UR_m` leaf
  lower bound `m * formulaSize f ≤ 2 * L` under error `≤ 2 ^ (-r)` with `2 * 4 ^ (k - 1) ≤ 2 ^ r`.
* `Cslib.Circuits.Boolean.seeded_kwUniversalCompose_error_lower_bound`: seeded `KW_f ⋄ UR_m` error
  lower bound `2 ^ r ≤ 4 * L` for surjective `f` under error `≤ 2 ^ (-r)` with `r ≤ m`.
* `Cslib.Circuits.Boolean.exists_seeded_kwUniversalCompose_protocol`: seeded `KW_f ⋄ UR_m` upper
  bound of depth `≤ formulaDepth f + 20 * Nat.clog 2 m + 20 * r` and error `≤ 2 ^ (-(r + 1))` under
  one-sided KRW consistency `∀ j, u j ≠ v j → x j ≠ y j`.

## References

* [U. Feige, P. Raghavan, D. Peleg, and E. Upfal, *Computing with noisy
  information*][FeigeRaghavanPelegUpfal1994]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [J. Edmonds, R. Impagliazzo, S. Rudich, and J. Sgall, *Communication complexity towards lower
  bounds on circuit depth*][EdmondsImpagliazzoRudichSgall2001]
* [D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson, *Toward better formula lower bounds: an
  information complexity approach to the KRW composition
  conjecture*][GavinskyMeirWeinsteinWigderson2017]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Communication Finset

/-! ### 1. Distributional lower bounds for `UniversalRel (Fin n)` -/

/-- Count of distinct pairs `(x, y)` (`x ≠ y`) on which `p` outputs a non-differing index. -/
@[expose] def universalRelFailures {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) : ℕ :=
  ((univ ×ˢ univ).filter fun xy : BitString n × BitString n =>
    xy.1 ≠ xy.2 ∧ xy.1 (p.run xy.1 xy.2) = xy.2 (p.run xy.1 xy.2)).card

/-- Count of single-bit-flip pairs `(x, x ⊕ e_j)` on which `p` misses the flipped bit `j`. -/
@[expose] def hammingOneFailures {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) : ℕ :=
  ((univ ×ˢ univ).filter fun xj : BitString n × Fin n =>
    let y := Function.update xj.1 xj.2 (!xj.1 xj.2)
    xj.1 (p.run xj.1 y) = y (p.run xj.1 y)).card

private theorem sum_leaf_diag_card {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) :
    open Classical in
    ∑ rb : Fin p.leafCount × Bool,
      (univ.filter fun x : BitString n =>
        x ∈ p.leafAlice rb.1 ∧ x ∈ p.leafBob rb.1 ∧ x (p.leafOutput rb.1) = rb.2).card = 2 ^ n := by
  classical
  have hleaves := p.sum_eq_sum_leaves (fun x y : BitString n => if x = y then (1 : ℕ) else 0)
  have hlhs : (∑ x : BitString n, ∑ y : BitString n, if x = y then (1 : ℕ) else 0) = 2 ^ n := by
    simp
  rw [hlhs] at hleaves
  rw [hleaves, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool, sum_filter]
  simp only [card_filter, ← sum_add_distrib, Finset.sum_ite_eq, mem_filter, mem_univ, true_and]
  refine sum_congr rfl fun x _ => ?_
  by_cases hxa : x ∈ p.leafAlice r <;> by_cases hxb : x ∈ p.leafBob r <;>
    cases x (p.leafOutput r) <;> simp [hxa, hxb]

private theorem sum_leaf_agree_card {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) :
    open Classical in
    ∑ rb : Fin p.leafCount × Bool,
      (univ.filter fun x : BitString n =>
        x ∈ p.leafAlice rb.1 ∧ x (p.leafOutput rb.1) = rb.2).card *
      (univ.filter fun y : BitString n =>
        y ∈ p.leafBob rb.1 ∧ y (p.leafOutput rb.1) = rb.2).card =
      universalRelFailures p + 2 ^ n := by
  classical
  have hleaves := p.sum_eq_sum_leaves
    (fun x y : BitString n => if x (p.run x y) = y (p.run x y) then (1 : ℕ) else 0)
  have hlhs :
      (∑ x : BitString n, ∑ y : BitString n,
        if x (p.run x y) = y (p.run x y) then (1 : ℕ) else 0) =
        universalRelFailures p + 2 ^ n := by
    have hdiag : (∑ x : BitString n, ∑ y : BitString n, if x = y then (1 : ℕ) else 0) = 2 ^ n := by
      simp
    rw [← hdiag, universalRelFailures, card_filter, Finset.univ_product_univ, Fintype.sum_prod_type]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y <;> simp [hxy]
  rw [← hlhs, hleaves, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  have hpt (a b : Bool) :
      (if a = b then (1 : ℕ) else 0) =
        ∑ c : Bool, (if a = c then 1 else 0) * (if b = c then 1 else 0) := by
    cases a <;> cases b <;> decide
  calc
    ∑ c : Bool,
        (univ.filter fun x : BitString n => x ∈ p.leafAlice r ∧ x (p.leafOutput r) = c).card *
        (univ.filter fun y : BitString n => y ∈ p.leafBob r ∧ y (p.leafOutput r) = c).card
      = ∑ c : Bool,
          (∑ x with x ∈ p.leafAlice r, if x (p.leafOutput r) = c then (1 : ℕ) else 0) *
          (∑ y with y ∈ p.leafBob r, if y (p.leafOutput r) = c then (1 : ℕ) else 0) := by
          refine sum_congr rfl fun c _ => ?_
          simp only [card_filter, sum_filter]
          congr 1 <;> refine sum_congr rfl fun _ _ => by rw [ite_and]
    _ = ∑ x with x ∈ p.leafAlice r, ∑ y with y ∈ p.leafBob r,
          ∑ c : Bool, (if x (p.leafOutput r) = c then 1 else 0) *
            (if y (p.leafOutput r) = c then 1 else 0) := by
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x with x ∈ p.leafAlice r, ∑ y with y ∈ p.leafBob r,
          if x (p.run x y) = y (p.run x y) then (1 : ℕ) else 0 :=
          sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
            rw [p.run_eq_leafOutput (mem_filter.mp hx).2 (mem_filter.mp hy).2, ← hpt]

/-- **Diagonal Cauchy–Schwarz distributional lower bound for `UniversalRel (Fin n)`** (attained with
equality on every `1`-leaf protocol for `n ≥ 1`):
`4 ^ n ≤ 2 * p.leafCount * (universalRelFailures p + 2 ^ n)`. -/
theorem universalRel_leafCount_lower_bound {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) :
    4 ^ n ≤ 2 * p.leafCount * (universalRelFailures p + 2 ^ n) := by
  classical
  let A (r : Fin p.leafCount) (b : Bool) : Finset (BitString n) :=
    univ.filter fun x => x ∈ p.leafAlice r ∧ x (p.leafOutput r) = b
  let B (r : Fin p.leafCount) (b : Bool) : Finset (BitString n) :=
    univ.filter fun y => y ∈ p.leafBob r ∧ y (p.leafOutput r) = b
  let D (r : Fin p.leafCount) (b : Bool) : Finset (BitString n) :=
    univ.filter fun x => x ∈ p.leafAlice r ∧ x ∈ p.leafBob r ∧ x (p.leafOutput r) = b
  have hD_le (rb : Fin p.leafCount × Bool) :
      (D rb.1 rb.2).card ^ 2 ≤ (A rb.1 rb.2).card * (B rb.1 rb.2).card := by
    rw [sq]
    exact Nat.mul_le_mul
      (card_le_card fun _ hx => by simp_all [D, A])
      (card_le_card fun _ hx => by simp_all [D, B])
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin p.leafCount × Bool)))
    (f := fun rb => (D rb.1 rb.2).card)
  rw [sum_leaf_diag_card p, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at hcs
  have h4n : 4 ^ n = (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  calc
    4 ^ n = (2 ^ n) ^ 2 := h4n
    _ ≤ p.leafCount * 2 * ∑ rb : Fin p.leafCount × Bool, (D rb.1 rb.2).card ^ 2 := hcs
    _ ≤ p.leafCount * 2 * ∑ rb : Fin p.leafCount × Bool, (A rb.1 rb.2).card * (B rb.1 rb.2).card :=
      Nat.mul_le_mul_left _ (sum_le_sum fun rb _ => hD_le rb)
    _ = 2 * p.leafCount * (universalRelFailures p + 2 ^ n) := by
      rw [sum_leaf_agree_card p, Nat.mul_comm p.leafCount 2]

/-- **Single-flip distributional leaf-count lower bound for `UniversalRel (Fin n)`** (attained with
equality on every `1`-leaf protocol for `n ≥ 1`, and implying
`n * 2 ^ n ≤ 2 ^ n * 2 ^ p.depth + hammingOneFailures p` via `Protocol.leafCount_le_two_pow_depth`):
`n * 2 ^ n ≤ 2 ^ n * p.leafCount + hammingOneFailures p`. -/
theorem universalRel_hammingOne_lower_bound {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) :
    n * 2 ^ n ≤ 2 ^ n * p.leafCount + hammingOneFailures p := by
  let P (xj : BitString n × Fin n) : Prop :=
    let y := Function.update xj.1 xj.2 (!xj.1 xj.2)
    xj.1 (p.run xj.1 y) = y (p.run xj.1 y)
  have htot : ((univ ×ˢ univ).filter fun xj => ¬ P xj).card + hammingOneFailures p = n * 2 ^ n := by
    rw [add_comm, hammingOneFailures,
      Finset.card_filter_add_card_filter_not (p := P),
      card_product, card_univ, card_univ, BitString.card, Fintype.card_fin, mul_comm]
  have hgood_le : ((univ ×ˢ univ).filter fun xj => ¬ P xj).card ≤ 2 ^ n * p.leafCount := by
    rw [Finset.univ_product_univ, card_filter, Fintype.sum_prod_type]
    calc
      ∑ x : BitString n, ∑ j : Fin n, (if ¬ P (x, j) then 1 else 0)
        ≤ ∑ _x : BitString n, p.leafCount := by
          refine sum_le_sum fun x _ => ?_
          rw [← card_filter]
          have hsub : (univ.filter fun j : Fin n => ¬ P (x, j)) ⊆ univ.image p.leafOutput := by
            intro j hj
            have hne : ¬ P (x, j) := (mem_filter.mp hj).2
            let y := Function.update x j (!x j)
            have hrun_eq : p.run x y = j := by
              by_contra hdiff
              exact hne (Function.update_of_ne hdiff (!x j) x).symm
            exact mem_image.mpr ⟨p.leaf x y, mem_univ _, by
              rw [← p.run_eq_leafOutput_leaf x y, hrun_eq]⟩
          exact (card_le_card hsub).trans (card_image_le.trans (by simp))
      _ = 2 ^ n * p.leafCount := by simp
  omega

/-! ### 2. Seeded public-coin `FRPU` noisy binary search for `UniversalRel (Fin n)` -/

/-- Finite public-coin seed type for `2 * ⌈log₂ n⌉ + 2 * k` steps of FRPU noisy binary search. -/
abbrev FRPUSeed (n k : ℕ) : Type :=
  Fin (2 * Nat.clog 2 n + 2 * k) → (Fin 4 → BitString (2 ^ Nat.clog 2 n)) ×
    (Fin 4 → BitString (2 ^ Nat.clog 2 n))

/-- **Explicit finite-seed public-coin FRPU noisy binary-search protocol** for
`UniversalRel (Fin n)` (Feige, Raghavan, Peleg, and Upfal, 1994), achieving depth
`≤ 20 * Nat.clog 2 n + 20 * k` (`depth_frpuUniversalProtocol_le`) and per-pair error
`≤ 2 ^ (-(k + 1))` (`frpuUniversalProtocol_error_le`). -/
def frpuUniversalProtocol (n k : ℕ) (hn : 1 ≤ n) (seed : FRPUSeed n k) :
    Protocol (BitString n) (BitString n) (Fin n) :=
  frpuWalkProtocol n (2 * Nat.clog 2 n + 2 * k) hn seed

/-- **Worst-case depth bound for `frpuUniversalProtocol`:** for every seed `s : FRPUSeed n k` and
`n ≥ 1`, `(frpuUniversalProtocol n k hn s).depth ≤ 20 * Nat.clog 2 n + 20 * k` (at most `10` bits
across each of the `2 * ⌈log₂ n⌉ + 2 * k` noisy tree-walk steps). -/
theorem depth_frpuUniversalProtocol_le {n k : ℕ} (hn : 1 ≤ n) (s : FRPUSeed n k) :
    (frpuUniversalProtocol n k hn s).depth ≤ 20 * Nat.clog 2 n + 20 * k := by
  have h := depth_frpuWalkProtocol_le hn s
  unfold frpuUniversalProtocol
  omega

/-- **All-regime per-pair error bound for `frpuUniversalProtocol`:** for every `n ≥ 1`, confidence
parameter `k : ℕ`, and distinct pair `x ≠ y` in `BitString n`, `frpuUniversalProtocol n k hn s`
outputs a non-differing bit on at most a `2 ^ (-(k + 1))` fraction of seeds `FRPUSeed n k`. -/
theorem frpuUniversalProtocol_error_le {n k : ℕ} (hn : 1 ≤ n) {x y : BitString n} (hne : x ≠ y) :
    2 ^ (k + 1) * (univ.filter fun s : FRPUSeed n k =>
      let i := (frpuUniversalProtocol n k hn s).run x y
      x i = y i).card ≤ Fintype.card (FRPUSeed n k) := by
  set t := Nat.clog 2 n
  set T := 2 * t + 2 * k
  have htail := frpuWalkProtocol_fail_bound (T := T) hn (by omega) hne
  have hsub : T - t + 1 = t + 2 * k + 1 := by omega
  rw [hsub] at htail
  have hconst : 2 ^ (k + 1) * (11 ^ T * 2 ^ T) ≤ 16 ^ T * 2 ^ (t + 2 * k + 1) := by
    have hT' : T = 2 * (t + k) := by omega
    have hpow : 2 ^ (k + 1) * 2 ^ (t + k) = 2 ^ (t + 2 * k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2e : (2 ^ 2) ^ (t + k) = 2 ^ (t + k) * 2 ^ (t + k) := by
      rw [← mul_pow]
      rfl
    calc
      2 ^ (k + 1) * (11 ^ T * 2 ^ T)
        = (11 ^ 2 * 2) ^ (t + k) * (2 ^ (k + 1) * 2 ^ (t + k)) := by
            rw [hT', pow_mul, pow_mul, mul_pow, h2e]
            ring
      _ = 242 ^ (t + k) * 2 ^ (t + 2 * k + 1) := by
            rw [hpow]
            rfl
      _ ≤ 256 ^ (t + k) * 2 ^ (t + 2 * k + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) (t + k))
      _ = 16 ^ T * 2 ^ (t + 2 * k + 1) := by
            rw [hT', pow_mul]
            rfl
  let F := univ.filter fun s : FRPUSeed n k =>
    let i := (frpuUniversalProtocol n k hn s).run x y
    x i = y i
  have hmul :
      (16 ^ T * 2 ^ (t + 2 * k + 1)) * (2 ^ (k + 1) * F.card) ≤
        (16 ^ T * 2 ^ (t + 2 * k + 1)) * Fintype.card (FRPUSeed n k) :=
    calc
      _ = 2 ^ (k + 1) * (16 ^ T * (F.card * 2 ^ (t + 2 * k + 1))) := by ring
      _ ≤ 2 ^ (k + 1) * (11 ^ T * 2 ^ T * Fintype.card (FRPUSeed n k)) :=
          Nat.mul_le_mul_left _ htail
      _ = (2 ^ (k + 1) * (11 ^ T * 2 ^ T)) * Fintype.card (FRPUSeed n k) := by ring
      _ ≤ (16 ^ T * 2 ^ (t + 2 * k + 1)) * Fintype.card (FRPUSeed n k) :=
          Nat.mul_le_mul_right _ hconst
  exact Nat.le_of_mul_le_mul_left hmul
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-! ### 3. Error-tolerant single-flip `log m` block-splice composition -/

/-- Alice/Bob input type for the composed KRW relation `KW_f ⋄ UR_m`. -/
abbrev KWURInput (k m : ℕ) : Type := BitString k × (Fin k → BitString m)

/-- Single-flip block-splice map assigning block `j` to `z j ⊕ e_{δ j}` when `u j = true` and `z j`
when `u j = false`, enforcing two-sided KRW consistency `u j = v j ↔ x j = y j` on all `(u, v)`. -/
@[expose] def eirsBlockSplice {k m : ℕ} (u : BitString k) (z : Fin k → BitString m)
    (δ : Fin k → Fin m) : Fin k → BitString m :=
  fun j => if u j then Function.update (z j) (δ j) (!(z j (δ j))) else z j

/-- Failure count of `p` across all valid two-sided-consistent single-flip spliced inputs
`((u, eirsBlockSplice u z δ), (v, eirsBlockSplice v z δ))` with `f u = true` and `f v = false`. -/
@[expose] def eirsFailures {k m : ℕ} (f : BooleanFunction k)
    (p : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m)) : ℕ :=
  (((univ.filter fun uv : BitString k × BitString k => f uv.1 = true ∧ f uv.2 = false) ×ˢ
    (univ : Finset ((Fin k → BitString m) × (Fin k → Fin m)))).filter fun ⟨⟨u, v⟩, ⟨z, δ⟩⟩ =>
      let ax := eirsBlockSplice u z δ
      let by_ := eirsBlockSplice v z δ
      let out := p.run (u, ax) (v, by_)
      ¬ (u out.1 ≠ v out.1 ∧ ax out.1 out.2 ≠ by_ out.1 out.2)).card

private def matchingLeafCount {X Y Z : Type*} (P : Z → Prop) [DecidablePred P] :
    Protocol X Y Z → ℕ
  | .output z => if P z then 1 else 0
  | .alice _ p₀ p₁ => matchingLeafCount P p₀ + matchingLeafCount P p₁
  | .bob _ p₀ p₁ => matchingLeafCount P p₀ + matchingLeafCount P p₁

private theorem leafSize_kwFormula_comap_map_le {k m : ℕ}
    (p : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m))
    (fA fB : BitString k → KWURInput k m) (A B : Set (BitString k))
    (P : Fin k × Fin m → Prop) [DecidablePred P]
    (hP : ∀ u ∈ A, ∀ v ∈ B, P (p.run (fA u) (fB v))) :
    (((p.comap fA fB).map Prod.fst).kwFormula A B).leafSize ≤ matchingLeafCount P p := by
  induction p generalizing A B with
  | output out =>
    simp only [Protocol.comap, Protocol.map, Protocol.kwFormula, matchingLeafCount]
    by_cases hA : A = ∅
    · simp [hA]
    · by_cases hB : B = ∅
      · simp [hA, hB]
      · obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hA
        obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hB
        have hout : P out := hP u hu v hv
        simp only [hout, ↓reduceIte]
        split_ifs <;> simp
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.map, Protocol.kwFormula, Formula.leafSize_or,
      matchingLeafCount]
    refine Nat.add_le_add
      (ih₀ _ _ fun u ⟨huA, hus⟩ v hvB => ?_) (ih₁ _ _ fun u ⟨huA, hus⟩ v hvB => ?_) <;>
      simpa only [Protocol.run_alice, hus, Bool.cond_false, Bool.cond_true] using hP u huA v hvB
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.map, Protocol.kwFormula, Formula.leafSize_and,
      matchingLeafCount]
    refine Nat.add_le_add
      (ih₀ _ _ fun u huA v ⟨hvB, hvs⟩ => ?_) (ih₁ _ _ fun u huA v ⟨hvB, hvs⟩ => ?_) <;>
      simpa only [Protocol.run_bob, hvs, Bool.cond_false, Bool.cond_true] using hP u huA v hvB

private theorem eirsBlockSplice_eq_of_ne_delta {k m : ℕ} (u : BitString k)
    (z : Fin k → BitString m) (δ : Fin k → Fin m) (j : Fin k) {b : Fin m} (hb : b ≠ δ j) :
    eirsBlockSplice u z δ j b = z j b := by
  unfold eirsBlockSplice
  cases u j <;> simp [Function.update_of_ne hb]

private theorem eirsBlockSplice_consistent {k m : ℕ} (u v : BitString k)
    (z : Fin k → BitString m) (δ : Fin k → Fin m) (j : Fin k) :
    u j = v j ↔ eirsBlockSplice u z δ j = eirsBlockSplice v z δ j := by
  refine ⟨fun h => by simp [eirsBlockSplice, h], fun h => ?_⟩
  have hb := congrFun h (δ j)
  unfold eirsBlockSplice at hb
  cases hu : u j <;> cases hv : v j
  · rfl
  · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, Function.update_self] at hb
    exact absurd hb (by cases z j (δ j) <;> decide)
  · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, Function.update_self] at hb
    exact absurd hb (by cases z j (δ j) <;> decide)
  · rfl

private theorem card_filter_delta_eq {k m : ℕ} [NeZero k] (i : Fin k) (b : Fin m) :
    (univ.filter fun zδ : (Fin k → BitString m) × (Fin k → Fin m) =>
      zδ.2 i = b).card = 2 ^ m * (m * 2 ^ m) ^ (k - 1) := by
  have hprod :
      (univ.filter fun zδ : (Fin k → BitString m) × (Fin k → Fin m) => zδ.2 i = b) =
        (univ : Finset (Fin k → BitString m)) ×ˢ
        Fintype.piFinset (fun j : Fin k => if j = i then {b} else (univ : Finset (Fin m))) := by
    ext ⟨z, δ⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, Fintype.mem_piFinset]
    refine ⟨fun h j => ?_, fun h => by simpa using h i⟩
    split_ifs with hj
    · subst hj
      simp [h]
    · exact mem_univ _
  rw [hprod, card_product, card_univ, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
    BitString.card, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have hrest :
      ∏ j ∈ univ.erase i, (if j = i then ({b} : Finset (Fin m)) else univ).card = m ^ (k - 1) := by
    rw [prod_congr rfl (g := fun _ => m) fun j hj => by simp [(mem_erase.mp hj).1], prod_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hk : k = (k - 1) + 1 := by
    have := NeZero.pos k
    omega
  have hpow : (2 ^ m) ^ k = (2 ^ m) ^ (k - 1) * 2 ^ m := by
    rw [← pow_succ, ← hk]
  simp only [↓reduceIte, card_singleton, one_mul, hrest]
  rw [hpow, mul_pow]
  ring

private theorem sum_matchingLeafCount_delta {k m : ℕ} [NeZero k]
    (p : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m)) :
    ∑ zδ : (Fin k → BitString m) × (Fin k → Fin m),
        matchingLeafCount (fun out => out.2 = zδ.2 out.1) p =
      2 ^ m * (m * 2 ^ m) ^ (k - 1) * p.leafCount := by
  induction p with
  | output out =>
    simp only [matchingLeafCount, Protocol.leafCount_output, mul_one, ← card_filter]
    simpa only [eq_comm] using card_filter_delta_eq out.1 out.2
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp only [matchingLeafCount, Protocol.leafCount_alice, Protocol.leafCount_bob,
      sum_add_distrib, ih₀, ih₁, Nat.mul_add]

private theorem card_spliceParams (k m : ℕ) :
    Fintype.card ((Fin k → BitString m) × (Fin k → Fin m)) = (m * 2 ^ m) ^ k := by
  simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_bool]
  rw [mul_pow, mul_comm]

/-- **Error-tolerant single-flip `log m` block-splice composition inequality for `KW_f ⋄ UR_m`:**
for every `k ≥ 1`, `m : ℕ`, `f : BooleanFunction k`, and protocol `p` (even with nonzero error),
`formulaSize f * (m * 2 ^ m) ^ k ≤ 2 ^ m * (m * 2 ^ m) ^ (k - 1) * p.leafCount +
 formulaSize f * eirsFailures f p` (equivalently `m * formulaSize f ≤ p.leafCount` at zero error).
This gives the randomized `log₂ m` block-splice scale matching `O(log m + r)` noisy `UR_m` (not the
deterministic linear-in-`m` `UR ⋄ UR` composition of [EdmondsImpagliazzoRudichSgall2001], and
distinct from the deterministic `2 ^ m * formulaSize f` composition of
[GavinskyMeirWeinsteinWigderson2017] in
`CslibFrontier/Computability/Communication/UniversalCompositionEIRSGMWW.lean`). -/
theorem formulaSize_mul_le_leafCount_add_eirsFailures {k m : ℕ} [NeZero k]
    (f : BooleanFunction k)
    (p : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m)) :
    formulaSize f * (m * 2 ^ m) ^ k ≤
      2 ^ m * (m * 2 ^ m) ^ (k - 1) * p.leafCount + formulaSize f * eirsFailures f p := by
  let U := (Fin k → BitString m) × (Fin k → Fin m)
  let AB : Finset (BitString k × BitString k) :=
    univ.filter fun uv => f uv.1 = true ∧ f uv.2 = false
  let fails (uv : BitString k × BitString k) (zδ : U) : Prop :=
    let ax := eirsBlockSplice uv.1 zδ.1 zδ.2
    let by_ := eirsBlockSplice uv.2 zδ.1 zδ.2
    let out := p.run (uv.1, ax) (uv.2, by_)
    ¬ (uv.1 out.1 ≠ uv.2 out.1 ∧ ax out.1 out.2 ≠ by_ out.1 out.2)
  let failOf (zδ : U) : ℕ := (AB.filter fun uv => fails uv zδ).card
  have hpoint (zδ : U) :
      formulaSize f ≤
        matchingLeafCount (fun out => out.2 = zδ.2 out.1) p + formulaSize f * failOf zδ := by
    rcases zδ with ⟨z, δ⟩
    by_cases hfail : failOf (z, δ) = 0
    · rw [hfail, mul_zero, add_zero]
      have hok (u v : BitString k) (hu : f u = true) (hv : f v = false) :
          ¬ fails (u, v) (z, δ) := by
        intro hbad
        have hpos : 0 < failOf (z, δ) :=
          card_pos.mpr ⟨(u, v), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu, hv⟩, hbad⟩⟩
        omega
      let fA (u : BitString k) : KWURInput k m := (u, eirsBlockSplice u z δ)
      let fB (v : BitString k) : KWURInput k m := (v, eirsBlockSplice v z δ)
      let p' : KWProtocol (Fin k) := (p.comap fA fB).map Prod.fst
      have hsolves : p'.Solves DiffersAt {u | f u = true} {v | f v = false} :=
        fun u hu v hv => by
          simpa only [p', Protocol.run_map, Protocol.run_comap, fA, fB, DiffersAt] using
            (not_not.mp (hok u v hu hv)).1
      have hcomp : (p'.kwFormula {u | f u = true} {v | f v = false}).Computes interpretation f :=
        fun u => by
          cases hfu : f u
          · exact Protocol.eval_kwFormula_of_mem_right hsolves hfu
          · exact Protocol.eval_kwFormula_of_mem_left hsolves hfu
      refine (formulaSize_le hcomp).trans (leafSize_kwFormula_comap_map_le p fA fB _ _
        (fun out => out.2 = δ out.1) fun u hu v hv => ?_)
      have hbit := (not_not.mp (hok u v hu hv)).2
      by_contra hne
      rw [eirsBlockSplice_eq_of_ne_delta u z δ _ hne,
        eirsBlockSplice_eq_of_ne_delta v z δ _ hne] at hbit
      exact hbit rfl
    · exact le_add_of_le_right (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hfail))
  have hsum_fail : ∑ zδ : U, failOf zδ = eirsFailures f p := by
    simp only [eirsFailures, failOf, fails, card_filter, AB]
    rw [sum_product_right]
  have hsum := sum_le_sum fun zδ (_ : zδ ∈ (univ : Finset U)) => hpoint zδ
  rwa [sum_const, card_univ, card_spliceParams, smul_eq_mul, mul_comm, sum_add_distrib,
    sum_matchingLeafCount_delta, ← mul_sum, hsum_fail] at hsum

/-! ### 4. Seeded public-coin lower and upper bounds for `KW_f ⋄ UR_m` -/

/-- Double-counting averaging bound from per-input failure rate `≤ 2 ^ (-r)` over seeds `S`. -/
private theorem two_pow_mul_sum_card_filter_le {α S : Type*} [Fintype S]
    (I : Finset α) (bad : S → α → Prop) [∀ s a, Decidable (bad s a)] (r : ℕ)
    (herr : ∀ a ∈ I, 2 ^ r * (univ.filter fun s => bad s a).card ≤ Fintype.card S) :
    2 ^ r * ∑ s : S, (I.filter fun a => bad s a).card ≤ I.card * Fintype.card S := by
  simp only [card_filter]
  rw [sum_comm, mul_sum]
  exact (sum_le_sum fun a ha => by simpa only [card_filter] using herr a ha).trans_eq
    (by rw [sum_const, smul_eq_mul])

private theorem exists_sensitive_pair {k : ℕ} {f : BooleanFunction k}
    (hf : Function.Surjective f) :
    ∃ (u v : BitString k) (j₀ : Fin k),
      f u = true ∧ f v = false ∧ u j₀ ≠ v j₀ ∧ ∀ j : Fin k, j ≠ j₀ → u j = v j := by
  obtain ⟨u₁, hu₁⟩ := hf true
  obtain ⟨v₁, hv₁⟩ := hf false
  have hne_uv : f u₁ ≠ f v₁ := by
    rw [hu₁, hv₁]
    decide
  obtain ⟨x, j₀, hne⟩ := BitString.exists_update_ne_of_nonconstant ⟨u₁, v₁, hne_uv⟩
  let y := Function.update x j₀ (!x j₀)
  have hj₀ : x j₀ ≠ y j₀ := by
    simp only [y, Function.update_self]
    cases x j₀ <;> decide
  cases hx : f x
  · have hy : f y = true := by
      cases hy' : f y
      · exact absurd (hy'.trans hx.symm) hne
      · rfl
    exact ⟨y, x, j₀, hy, hx, hj₀.symm, fun j hj => Function.update_of_ne hj _ x⟩
  · have hy : f y = false := by
      cases hy' : f y
      · rfl
      · exact absurd (hy'.trans hx.symm) hne
    exact ⟨x, y, j₀, hx, hy, hj₀, fun j hj => (Function.update_of_ne hj _ x).symm⟩

/-- AM–GM bound on `true`/`false` input pairs of any `k`-bit Boolean function (`k ≥ 1`). -/
private theorem card_true_false_pairs_le_four_pow {k : ℕ} [NeZero k] (f : BooleanFunction k) :
    (univ.filter fun uv : BitString k × BitString k => f uv.1 = true ∧ f uv.2 = false).card ≤
      4 ^ (k - 1) := by
  let A := univ.filter fun u : BitString k => f u = true
  let B := univ.filter fun v : BitString k => f v = false
  have hAB : (univ.filter fun uv : BitString k × BitString k =>
      f uv.1 = true ∧ f uv.2 = false) = A ×ˢ B := by
    ext ⟨u, v⟩
    simp [A, B]
  have hsum : A.card + B.card = 2 ^ k := by
    have hB : B = univ.filter fun v : BitString k => ¬ f v = true := by
      ext v
      simp [B]
    rw [hB, Finset.card_filter_add_card_filter_not, card_univ, BitString.card]
  have hcs : (A.card + B.card) ^ 2 ≤ 2 * (A.card ^ 2 + B.card ^ 2) := by
    simpa [Fintype.sum_bool] using
      sq_sum_le_card_mul_sum_sq (s := (univ : Finset Bool))
        (f := fun b : Bool => if b then A.card else B.card)
  have heq :
      2 * (A.card + B.card) ^ 2 = 2 * (A.card ^ 2 + B.card ^ 2) + 4 * (A.card * B.card) := by
    ring
  have h4ab : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by omega
  have h4k : (2 ^ k) ^ 2 = 4 * 4 ^ (k - 1) := by
    rw [← pow_mul, mul_comm, pow_mul, show 2 ^ 2 = 4 from rfl,
      ← pow_succ', Nat.sub_add_cancel (NeZero.pos k)]
  rw [hAB, card_product]
  rw [hsum, h4k] at h4ab
  omega

private theorem sum_eirsFailures_le_of_per_input_err {k m r : ℕ} [NeZero k]
    (f : BooleanFunction k) {S : Type*} [Fintype S]
    (ps : S → Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m))
    (herr : ∀ u v : BitString k, f u = true → f v = false →
      ∀ x y : Fin k → BitString m, (∀ j, u j = v j ↔ x j = y j) →
        2 ^ r * (univ.filter fun s : S =>
          let out := (ps s).run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤ Fintype.card S)
    (hr : 2 * 4 ^ (k - 1) ≤ 2 ^ r) :
    2 * ∑ s : S, eirsFailures f (ps s) ≤ (m * 2 ^ m) ^ k * Fintype.card S := by
  let AB : Finset (BitString k × BitString k) :=
    univ.filter fun uv => f uv.1 = true ∧ f uv.2 = false
  let U := (Fin k → BitString m) × (Fin k → Fin m)
  have herr_sum :
      2 ^ r * ∑ s : S, eirsFailures f (ps s) ≤ AB.card * (m * 2 ^ m) ^ k * Fintype.card S := by
    have h := two_pow_mul_sum_card_filter_le (AB ×ˢ (univ : Finset U))
      (fun s q =>
        let ax := eirsBlockSplice q.1.1 q.2.1 q.2.2
        let by_ := eirsBlockSplice q.1.2 q.2.1 q.2.2
        let out := (ps s).run (q.1.1, ax) (q.1.2, by_)
        ¬ (q.1.1 out.1 ≠ q.1.2 out.1 ∧ ax out.1 out.2 ≠ by_ out.1 out.2))
      r fun ⟨⟨u, v⟩, ⟨z, δ⟩⟩ hq => by
        have huv := (mem_filter.mp (mem_product.mp hq).1).2
        exact herr u v huv.1 huv.2 (eirsBlockSplice u z δ) (eirsBlockSplice v z δ)
          (eirsBlockSplice_consistent u v z δ)
    simpa only [eirsFailures, AB, U, card_product, card_univ, card_spliceParams] using h
  have hstep :
      4 ^ (k - 1) * (2 * ∑ s : S, eirsFailures f (ps s)) ≤
        4 ^ (k - 1) * ((m * 2 ^ m) ^ k * Fintype.card S) :=
    calc
      _ = (2 * 4 ^ (k - 1)) * ∑ s : S, eirsFailures f (ps s) := by ring
      _ ≤ 2 ^ r * ∑ s : S, eirsFailures f (ps s) := Nat.mul_le_mul_right _ hr
      _ ≤ AB.card * (m * 2 ^ m) ^ k * Fintype.card S := herr_sum
      _ ≤ 4 ^ (k - 1) * (m * 2 ^ m) ^ k * Fintype.card S :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_true_false_pairs_le_four_pow f))
      _ = 4 ^ (k - 1) * ((m * 2 ^ m) ^ k * Fintype.card S) := by ring
  exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos (by decide))

/-- **Seeded public-coin leaf-count lower bound for `KW_f ⋄ UR_m`:** under the confidence threshold
`2 * 4 ^ (k - 1) ≤ 2 ^ r` (i.e. `r ≥ 2 * k - 1`), any finite-seed protocol family `ps` with
`≤ L` leaves per seed and per-input error `≤ 2 ^ (-r)` on two-sided-consistent inputs
(`∀ j, u j = v j ↔ x j = y j`) satisfies `m * formulaSize f ≤ 2 * L` (hence
`m * formulaSize f ≤ 2 * 2 ^ d` when every seed has depth `≤ d`). Combined with
`seeded_kwUniversalCompose_error_lower_bound` (`r ≤ m`) and
`exists_seeded_kwUniversalCompose_protocol`, the inner cost is `Θ(log m + r)` throughout
`2 * k - 1 ≤ r ≤ m`; when `r > m` (with `r ≥ 2 * k - 1`) this leaf bound continues to hold while
the error bound saturates. -/
theorem seeded_kwUniversalCompose_leaf_lower_bound {k m r L : ℕ} [NeZero k]
    (f : BooleanFunction k) {S : Type*} [Fintype S] [Nonempty S]
    (ps : S → Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m))
    (hleaf : ∀ s, (ps s).leafCount ≤ L)
    (herr : ∀ u v : BitString k, f u = true → f v = false →
      ∀ x y : Fin k → BitString m, (∀ j, u j = v j ↔ x j = y j) →
        2 ^ r * (univ.filter fun s : S =>
          let out := (ps s).run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤ Fintype.card S)
    (hr : 2 * 4 ^ (k - 1) ≤ 2 ^ r) :
    m * formulaSize f ≤ 2 * L := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  have h2fail := sum_eirsFailures_le_of_per_input_err f ps herr hr
  have havg := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) =>
    (formulaSize_mul_le_leafCount_add_eirsFailures f (ps s)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hleaf s)) _)
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    ← mul_sum] at havg
  have h2avg :
      2 * (Fintype.card S * (formulaSize f * (m * 2 ^ m) ^ k)) ≤
        2 * (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1) * L)) +
          formulaSize f * ((m * 2 ^ m) ^ k * Fintype.card S) :=
    calc
      _ ≤ 2 * (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1) * L) +
            formulaSize f * ∑ s : S, eirsFailures f (ps s)) := Nat.mul_le_mul_left 2 havg
      _ = 2 * (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1) * L)) +
            formulaSize f * (2 * ∑ s : S, eirsFailures f (ps s)) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ h2fail) _
  have hsub :
      Fintype.card S * (formulaSize f * (m * 2 ^ m) ^ k) ≤
        2 * Fintype.card S * 2 ^ m * (m * 2 ^ m) ^ (k - 1) * L := by
    have h1 : formulaSize f * ((m * 2 ^ m) ^ k * Fintype.card S) =
        Fintype.card S * (formulaSize f * (m * 2 ^ m) ^ k) := by ring
    have h2 : 2 * (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1) * L)) =
        2 * Fintype.card S * 2 ^ m * (m * 2 ^ m) ^ (k - 1) * L := by ring
    omega
  have hpow : (m * 2 ^ m) ^ k = m * (2 ^ m * (m * 2 ^ m) ^ (k - 1)) := by
    have hk : k = (k - 1) + 1 := by
      have := NeZero.pos k
      omega
    conv_lhs => rw [hk, pow_succ]
    ring
  have hfactor_pos : 0 < Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1)) :=
    Nat.mul_pos Fintype.card_pos
      (Nat.mul_pos (Nat.pow_pos (by decide))
        (Nat.pow_pos (Nat.mul_pos hmpos (Nat.pow_pos (by decide)))))
  refine Nat.le_of_mul_le_mul_left ?_ hfactor_pos
  calc
    (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1))) * (m * formulaSize f)
      = Fintype.card S * (formulaSize f * (m * 2 ^ m) ^ k) := by
          rw [hpow]
          ring
    _ ≤ 2 * Fintype.card S * 2 ^ m * (m * 2 ^ m) ^ (k - 1) * L := hsub
    _ = (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1))) * (2 * L) := by ring

/-- **Seeded public-coin error-parameter lower bound for `KW_f ⋄ UR_m`:** for any surjective
`f : BooleanFunction k` and `r ≤ m`, any finite-seed protocol family `ps` with `≤ L` leaves per
seed and per-input error `≤ 2 ^ (-r)` on two-sided-consistent inputs
(`∀ j, u j = v j ↔ x j = y j`) satisfies `2 ^ r ≤ 4 * L` (hence `2 ^ r ≤ 4 * 2 ^ d` when every
seed has depth `≤ d`), via embedding `UR_m` on a single sensitive coordinate of `f`. This holds
for all `r ≤ m` even below the `r ≥ 2 * k - 1` threshold of
`seeded_kwUniversalCompose_leaf_lower_bound`, and saturates at `r = m` since deterministic `UR_m`
uses `O(m)` bits with zero error. -/
theorem seeded_kwUniversalCompose_error_lower_bound {k m r L : ℕ}
    {f : BooleanFunction k} (hf : Function.Surjective f) {S : Type*} [Fintype S] [Nonempty S]
    (ps : S → Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m))
    (hleaf : ∀ s, (ps s).leafCount ≤ L)
    (herr : ∀ u v : BitString k, f u = true → f v = false →
      ∀ x y : Fin k → BitString m, (∀ j, u j = v j ↔ x j = y j) →
        2 ^ r * (univ.filter fun s : S =>
          let out := (ps s).run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤ Fintype.card S)
    (hrm : r ≤ m) :
    2 ^ r ≤ 4 * L := by
  obtain ⟨u₀, v₀, j₀, hu₀, hv₀, hj₀, hagree⟩ := exists_sensitive_pair hf
  let embedA (a : BitString m) : KWURInput k m :=
    (u₀, fun j => if j = j₀ then a else fun _ => false)
  let embedB (b : BitString m) : KWURInput k m :=
    (v₀, fun j => if j = j₀ then b else fun _ => false)
  let qs (s : S) : Protocol (BitString m) (BitString m) (Fin m) :=
    ((ps s).comap embedA embedB).map Prod.snd
  have h4m : 2 ^ m * 2 ^ m = 4 ^ m := by
    rw [← mul_pow]
    rfl
  have hq_err_sum :
      2 ^ r * ∑ s : S, universalRelFailures (qs s) ≤ 4 ^ m * Fintype.card S := by
    have h := two_pow_mul_sum_card_filter_le
      ((univ : Finset (BitString m)) ×ˢ (univ : Finset (BitString m)))
      (fun s ab => ab.1 ≠ ab.2 ∧ ab.1 ((qs s).run ab.1 ab.2) = ab.2 ((qs s).run ab.1 ab.2))
      r fun ⟨a, b⟩ _ => by
        by_cases hab : a = b
        · subst hab
          simp
        · have hcons (j : Fin k) : u₀ j = v₀ j ↔ (embedA a).2 j = (embedB b).2 j := by
            by_cases hj : j = j₀
            · subst hj
              simp [embedA, embedB, hj₀, hab]
            · simp [embedA, embedB, hj, hagree j hj]
          refine (Nat.mul_le_mul_left (2 ^ r) (card_le_card fun s hs => ?_)).trans
            (herr u₀ v₀ hu₀ hv₀ (embedA a).2 (embedB b).2 hcons)
          simp only [mem_filter, mem_univ, true_and] at hs ⊢
          rintro ⟨huv, hbit⟩
          have hi : ((ps s).run (embedA a) (embedB b)).1 = j₀ := by
            by_contra hne
            exact huv (hagree _ hne)
          have hfa : a ((ps s).run (embedA a) (embedB b)).2 =
              b ((ps s).run (embedA a) (embedB b)).2 := by
            simpa only [qs, Protocol.run_map, Protocol.run_comap] using hs.2
          simp only [embedA, embedB, hi, ↓reduceIte] at hbit
          exact hbit hfa
    simpa only [universalRelFailures, card_product, card_univ, BitString.card, h4m] using h
  have hcs_avg := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) =>
    (universalRel_leafCount_lower_bound (qs s)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by
        simpa only [qs, Protocol.leafCount_map, Protocol.leafCount_comap] using hleaf s)))
  rw [sum_const, card_univ, smul_eq_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul] at hcs_avg
  have h2rm : 2 ^ r * 2 ^ m ≤ 4 ^ m :=
    (Nat.mul_le_mul_right (2 ^ m) (Nat.pow_le_pow_right (by decide) hrm)).trans_eq h4m
  have hpos : 0 < Fintype.card S * 4 ^ m :=
    Nat.mul_pos Fintype.card_pos (Nat.pow_pos (by decide))
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    (Fintype.card S * 4 ^ m) * 2 ^ r
      = 2 ^ r * (Fintype.card S * 4 ^ m) := by ring
    _ ≤ 2 ^ r * (2 * L * ((∑ s : S, universalRelFailures (qs s)) + Fintype.card S * 2 ^ m)) :=
        Nat.mul_le_mul_left _ hcs_avg
    _ = 2 * L * (2 ^ r * (∑ s : S, universalRelFailures (qs s)) +
          Fintype.card S * (2 ^ r * 2 ^ m)) := by ring
    _ ≤ 2 * L * (4 ^ m * Fintype.card S + Fintype.card S * 4 ^ m) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hq_err_sum (Nat.mul_le_mul_left _ h2rm))
    _ = (Fintype.card S * 4 ^ m) * (4 * L) := by ring

/-- **Seeded public-coin upper bound for `KW_f ⋄ UR_m` under one-sided KRW consistency:** composing
a depth-optimal `KW_f` protocol with `frpuUniversalProtocol m r hm` via `Protocol.bind` achieves
depth `≤ formulaDepth f + 20 * Nat.clog 2 m + 20 * r` and per-input error `≤ 2 ^ (-(r + 1))` on all
inputs satisfying standard one-sided KRW consistency `∀ j, u j ≠ v j → x j ≠ y j` (matching
`Cslib.Communication.KWUniversalCompose` in
`CslibFrontier/Computability/Communication/KRWUniversal.lean`), matching the inner `Θ(log m + r)`
lower bounds of `seeded_kwUniversalCompose_leaf_lower_bound` and
`seeded_kwUniversalCompose_error_lower_bound` throughout `2 * k - 1 ≤ r ≤ m`. -/
theorem exists_seeded_kwUniversalCompose_protocol {k m r : ℕ} [NeZero k] (hm : 1 ≤ m)
    (f : BooleanFunction k) :
    ∃ ps : FRPUSeed m r → Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m),
      (∀ s, (ps s).depth ≤ formulaDepth f + 20 * Nat.clog 2 m + 20 * r) ∧
      ∀ u v : BitString k, f u = true → f v = false →
        ∀ x y : Fin k → BitString m, (∀ j, u j ≠ v j → x j ≠ y j) →
          2 ^ (r + 1) * (univ.filter fun s : FRPUSeed m r =>
            let out := (ps s).run (u, x) (v, y)
            ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤
              Fintype.card (FRPUSeed m r) := by
  obtain ⟨F, hF, hFd⟩ := exists_computes_depthWith_eq_formulaDepth f
  obtain ⟨pKW, hpKW, hpKWd⟩ := exists_kwProtocol_of_computes hF
  let ps (s : FRPUSeed m r) : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m) :=
    (pKW.comap Prod.fst Prod.fst).bind fun j =>
      ((frpuUniversalProtocol m r hm s).comap (fun ax => ax.2 j) (fun by_ => by_.2 j)).map (j, ·)
  refine ⟨ps, fun s => ?_, fun u v hu hv x y hcons => ?_⟩
  · have hb : (ps s).depth ≤ (pKW.comap Prod.fst Prod.fst).depth + (20 * Nat.clog 2 m + 20 * r) :=
      Protocol.depth_bind_le fun _ => by
        simpa only [Protocol.depth_map, Protocol.depth_comap] using
          depth_frpuUniversalProtocol_le (n := m) (k := r) hm s
    simp only [Protocol.depth_comap] at hb
    omega
  · let j : Fin k := pKW.run u v
    have huj : u j ≠ v j := hpKW u hu v hv
    have hfilter :
        (univ.filter fun s : FRPUSeed m r =>
          let out := (ps s).run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)) =
        (univ.filter fun s : FRPUSeed m r =>
          let i := (frpuUniversalProtocol m r hm s).run (x j) (y j)
          x j i = y j i) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, ps, Protocol.run_bind, Protocol.run_map,
        Protocol.run_comap]
      refine ⟨fun h => ?_, fun heq h => h.2 heq⟩
      by_contra hne
      exact h ⟨huj, hne⟩
    rw [hfilter]
    exact frpuUniversalProtocol_error_le (n := m) (k := r) hm (hcons j huj)

end Cslib.Circuits.Boolean
