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

/-- **Diagonal Cauchy–Schwarz distributional lower bound for `UniversalRel (Fin n)`** (attained with
equality on every `1`-leaf protocol for `n ≥ 1`):
`4 ^ n ≤ 2 * p.leafCount * (universalRelFailures p + 2 ^ n)`. -/
theorem universalRel_leafCount_lower_bound {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) :
    4 ^ n ≤ 2 * p.leafCount * (universalRelFailures p + 2 ^ n) := by
  classical
  let A (r : Fin p.leafCount) (b : Bool) :=
    (univ.filter (· ∈ p.leafAlice r)).filter fun x : BitString n => x (p.leafOutput r) = b
  let B (r : Fin p.leafCount) (b : Bool) :=
    (univ.filter (· ∈ p.leafBob r)).filter fun y : BitString n => y (p.leafOutput r) = b
  let D (r : Fin p.leafCount) (b : Bool) :=
    ((univ.filter (· ∈ p.leafAlice r)).filter (· ∈ p.leafBob r)).filter
      fun x : BitString n => x (p.leafOutput r) = b
  have hdiag : ∑ rb : Fin p.leafCount × Bool, (D rb.1 rb.2).card = 2 ^ n := by
    rw [← show (∑ x : BitString n, ∑ y : BitString n, if x = y then (1 : ℕ) else 0) = 2 ^ n by simp,
      p.sum_eq_sum_leaves, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    simp only [D, Bool.eq_false_iff]
    rw [card_filter_add_card_filter_not, card_filter]
    simp only [Finset.sum_ite_eq, mem_filter, mem_univ, true_and]
  have hagree : ∑ rb : Fin p.leafCount × Bool, (A rb.1 rb.2).card * (B rb.1 rb.2).card =
      universalRelFailures p + 2 ^ n := by
    have hlhs : (∑ x : BitString n, ∑ y : BitString n,
        if x (p.run x y) = y (p.run x y) then (1 : ℕ) else 0) = universalRelFailures p + 2 ^ n := by
      rw [show (2 ^ n : ℕ) = ∑ x : BitString n, ∑ y : BitString n, if x = y then 1 else 0 by simp,
        universalRelFailures, card_filter, univ_product_univ, Fintype.sum_prod_type]
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by by_cases hxy : x = y <;> simp [hxy]
    rw [← hlhs, p.sum_eq_sum_leaves, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    simp only [A, B, card_filter]
    simp_rw [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [p.run_eq_leafOutput (mem_filter.mp hx).2 (mem_filter.mp hy).2]
    cases x (p.leafOutput r) <;> cases y (p.leafOutput r) <;> rfl
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin p.leafCount × Bool)))
    (f := fun rb => (D rb.1 rb.2).card)
  rw [hdiag, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    mul_comm p.leafCount 2] at hcs
  rw [show 4 ^ n = (2 ^ n) ^ 2 by rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, mul_comm, pow_mul],
    ← hagree]
  refine hcs.trans <| Nat.mul_le_mul_left _ <| sum_le_sum fun rb _ => ?_
  rw [sq]
  exact Nat.mul_le_mul (card_le_card (filter_subset_filter _ (filter_subset _ _)))
    (card_le_card fun _ hx => by simp_all [D, B])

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
  have hx (x : BitString n) : n ≤ p.leafCount + (univ.filter fun j : Fin n => P (x, j)).card := by
    have hsub : (univ.filter fun j : Fin n => ¬ P (x, j)) ⊆ univ.image p.leafOutput := fun j hj =>
      mem_image.mpr ⟨p.leaf x (Function.update x j (!x j)), mem_univ _, by
        rw [← p.run_eq_leafOutput_leaf]
        exact by_contra fun hdiff =>
          (mem_filter.mp hj).2 (Function.update_of_ne hdiff (!x j) x).symm⟩
    have hle : (univ.filter fun j : Fin n => ¬ P (x, j)).card ≤ p.leafCount :=
      (card_le_card hsub).trans (card_image_le.trans (by simp))
    have htot : (univ.filter fun j : Fin n => P (x, j)).card +
        (univ.filter fun j : Fin n => ¬ P (x, j)).card = n := by
      simpa [card_univ] using card_filter_add_card_filter_not (s := univ) fun j : Fin n => P (x, j)
    omega
  simpa only [sum_const, card_univ, BitString.card, smul_eq_mul, mul_comm _ n, sum_add_distrib,
    hammingOneFailures, univ_product_univ, card_filter, Fintype.sum_prod_type] using
    sum_le_sum fun x (_ : x ∈ (univ : Finset (BitString n))) => hx x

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
  dsimp only [frpuUniversalProtocol]
  set t := Nat.clog 2 n
  set T := 2 * t + 2 * k
  have htail := frpuWalkProtocol_fail_bound (T := T) hn (by omega) hne
  have hT : T = 2 * (t + k) := by omega
  have h1 (c : ℕ) :
      16 ^ T * (c * 2 ^ (T - Nat.clog 2 n + 1)) = 512 ^ (t + k) * (2 ^ (k + 1) * c) := by
    rw [show T - Nat.clog 2 n + 1 = (t + k) + (k + 1) by omega, hT, pow_add, pow_mul,
      show 512 ^ (t + k) = (16 ^ 2) ^ (t + k) * 2 ^ (t + k) from mul_pow (16 ^ 2) 2 (t + k)]
    ring
  rw [h1, show 11 ^ T * 2 ^ T = 484 ^ (t + k) by
    rw [hT, pow_mul, pow_mul, ← mul_pow, show 11 ^ 2 * 2 ^ 2 = 484 from rfl]] at htail
  exact Nat.le_of_mul_le_mul_left
    (htail.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)))
    (Nat.pow_pos (by decide))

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
  let AB : Finset (BitString k × BitString k) :=
    univ.filter fun uv => f uv.1 = true ∧ f uv.2 = false
  let fails (u v : BitString k) (z : Fin k → BitString m) (δ : Fin k → Fin m) : Prop :=
    let out := p.run (u, eirsBlockSplice u z δ) (v, eirsBlockSplice v z δ)
    ¬ (u out.1 ≠ v out.1 ∧ eirsBlockSplice u z δ out.1 out.2 ≠ eirsBlockSplice v z δ out.1 out.2)
  let failOf (z : Fin k → BitString m) (δ : Fin k → Fin m) : ℕ :=
    (AB.filter fun uv => fails uv.1 uv.2 z δ).card
  have hsum_match : ∀ q : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m),
      ∑ δ : Fin k → Fin m, matchingLeafCount (fun out => out.2 = δ out.1) q =
        m ^ (k - 1) * q.leafCount := by
    intro q
    induction q with
    | output out =>
      simp only [matchingLeafCount, Protocol.leafCount_output, mul_one, ← card_filter]
      rw [show (univ.filter fun δ : Fin k → Fin m => out.2 = δ out.1) =
          Fintype.piFinset (fun j : Fin k =>
            if j = out.1 then {out.2} else (univ : Finset (Fin m))) by
        ext δ
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        exact ⟨fun h j => by split_ifs with hj <;> simp_all,
          fun h => by simpa [eq_comm] using h out.1⟩,
        Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ out.1),
        prod_congr rfl (g := fun _ => m) fun j hj => by simp [(mem_erase.mp hj).1]]
      simp [card_erase_of_mem]
    | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
      simp only [matchingLeafCount, Protocol.leafCount_alice, Protocol.leafCount_bob,
        sum_add_distrib, ih₀, ih₁, Nat.mul_add]
  have hpoint (z : Fin k → BitString m) (δ : Fin k → Fin m) :
      formulaSize f ≤
        matchingLeafCount (fun out => out.2 = δ out.1) p + formulaSize f * failOf z δ := by
    rcases Nat.eq_zero_or_pos (failOf z δ) with hfail | hpos
    · rw [hfail, mul_zero, add_zero]
      have hok {u v} (hu : f u = true) (hv : f v = false) : ¬ fails u v z δ := fun hbad =>
        (eq_empty_iff_forall_notMem.mp (card_eq_zero.mp hfail) (u, v))
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu, hv⟩, hbad⟩)
      let fA (u : BitString k) : KWURInput k m := (u, eirsBlockSplice u z δ)
      let fB (v : BitString k) : KWURInput k m := (v, eirsBlockSplice v z δ)
      have hsolves : ((p.comap fA fB).map Prod.fst).Solves DiffersAt
          {u | f u = true} {v | f v = false} := fun u hu v hv => by
        simpa only [Protocol.run_map, Protocol.run_comap, fA, fB, DiffersAt] using
          (not_not.mp (hok hu hv)).1
      have hcomp : (((p.comap fA fB).map Prod.fst).kwFormula
          {u | f u = true} {v | f v = false}).Computes interpretation f := fun u => by
        cases h : f u
        exacts [Protocol.eval_kwFormula_of_mem_right hsolves h,
          Protocol.eval_kwFormula_of_mem_left hsolves h]
      have hleaf : ∀ (q : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m))
          (A B : Set (BitString k)),
          (∀ u ∈ A, ∀ v ∈ B, (q.run (fA u) (fB v)).2 = δ (q.run (fA u) (fB v)).1) →
          (((q.comap fA fB).map Prod.fst).kwFormula A B).leafSize ≤
            matchingLeafCount (fun out => out.2 = δ out.1) q := by
        intro q A B hP
        induction q generalizing A B with
        | output out =>
          simp only [Protocol.comap, Protocol.map, Protocol.kwFormula, matchingLeafCount]
          split_ifs <;> first
            | exact absurd (hP _ (Set.ne_empty_iff_nonempty.mp ‹¬ A = ∅›).some_mem _
                (Set.ne_empty_iff_nonempty.mp ‹¬ B = ∅›).some_mem) ‹¬ out.2 = δ out.1›
            | simp
        | alice _ _ _ ih₀ ih₁ =>
          exact Nat.add_le_add (ih₀ _ _ fun u ⟨hu, hs⟩ v hv => by simpa [hs] using hP u hu v hv)
            (ih₁ _ _ fun u ⟨hu, hs⟩ v hv => by simpa [hs] using hP u hu v hv)
        | bob _ _ _ ih₀ ih₁ =>
          exact Nat.add_le_add (ih₀ _ _ fun u hu v ⟨hv, hs⟩ => by simpa [hs] using hP u hu v hv)
            (ih₁ _ _ fun u hu v ⟨hv, hs⟩ => by simpa [hs] using hP u hu v hv)
      refine (formulaSize_le hcomp).trans (hleaf p _ _ fun u hu v hv => by_contra fun hne => ?_)
      have hbit := (not_not.mp (hok hu hv)).2
      dsimp only [fA, fB] at hne
      simp only [eirsBlockSplice] at hbit
      split_ifs at hbit <;> simp [Function.update_of_ne hne] at hbit
    · exact le_add_of_le_right (Nat.le_mul_of_pos_right _ hpos)
  have hsum := sum_le_sum fun z (_ : z ∈ (univ : Finset (Fin k → BitString m))) =>
    sum_le_sum fun δ (_ : δ ∈ (univ : Finset (Fin k → Fin m))) => hpoint z δ
  have hpow : (2 ^ m) ^ k = (2 ^ m) ^ (k - 1) * 2 ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos k)]
  simp only [sum_add_distrib, hsum_match, sum_const, card_univ, Fintype.card_pi, prod_const,
    Fintype.card_fin, Fintype.card_bool, smul_eq_mul, ← mul_sum, hpow] at hsum
  rw [mul_pow, mul_pow, hpow]
  simpa only [mul_comm, mul_left_comm, mul_assoc, eirsFailures, failOf, fails, card_filter, AB,
    sum_product_right, Fintype.sum_prod_type] using hsum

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
  let U := (Fin k → BitString m) × (Fin k → Fin m)
  let AB : Finset (BitString k × BitString k) :=
    univ.filter fun uv => f uv.1 = true ∧ f uv.2 = false
  have hcardAB : AB.card ≤ 4 ^ (k - 1) := by
    have hAB : AB = (univ.filter fun u : BitString k => f u = true) ×ˢ
        (univ.filter fun v : BitString k => ¬ f v = true) := by
      ext ⟨u, v⟩
      simp [AB]
    set a := (univ.filter fun u : BitString k => f u = true).card
    set b := (univ.filter fun v : BitString k => ¬ f v = true).card
    have h4ab : 4 * (a * b) ≤ 4 * 4 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos k), show 4 = 2 ^ 2 from rfl, ← pow_mul,
        mul_comm 2 k, pow_mul,
        ← show a + b = 2 ^ k by rw [card_filter_add_card_filter_not, card_univ, BitString.card]]
      rcases le_total a b with h | h <;> obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h <;> rw [hd]
      · exact Nat.le_of_add_right_le (le_of_eq (by ring : 4 * (a * (a + d)) + d ^ 2 = _))
      · exact Nat.le_of_add_right_le (le_of_eq (by ring : 4 * ((b + d) * b) + d ^ 2 = _))
    rw [hAB, card_product]
    exact Nat.le_of_mul_le_mul_left h4ab (by decide)
  have h2fail : 2 * ∑ s : S, eirsFailures f (ps s) ≤ (m * 2 ^ m) ^ k * Fintype.card S := by
    have herr_sum :
        2 ^ r * ∑ s : S, eirsFailures f (ps s) ≤ AB.card * (m * 2 ^ m) ^ k * Fintype.card S := by
      simpa only [eirsFailures, AB, U, card_product, card_univ,
        show Fintype.card U = (m * 2 ^ m) ^ k by simp [U, Fintype.card_pi, mul_pow, mul_comm]] using
        two_pow_mul_sum_card_filter_le (AB ×ˢ (univ : Finset U))
          (fun s ⟨⟨u, v⟩, ⟨z, δ⟩⟩ =>
            let out := (ps s).run (u, eirsBlockSplice u z δ) (v, eirsBlockSplice v z δ)
            ¬ (u out.1 ≠ v out.1 ∧
              eirsBlockSplice u z δ out.1 out.2 ≠ eirsBlockSplice v z δ out.1 out.2))
          r fun ⟨⟨u, v⟩, ⟨z, δ⟩⟩ hq => by
            have huv := (mem_filter.mp (mem_product.mp hq).1).2
            refine herr u v huv.1 huv.2 (eirsBlockSplice u z δ) (eirsBlockSplice v z δ) fun j =>
              ⟨fun h => by simp [eirsBlockSplice, h], fun h => ?_⟩
            have hb := congrFun h (δ j)
            simp only [eirsBlockSplice] at hb
            cases hu : u j <;> cases hv : v j <;> simp_all
    have h4pos : 0 < 4 ^ (k - 1) := Nat.pow_pos (by decide)
    refine Nat.le_of_mul_le_mul_left ?_ h4pos
    rw [← mul_assoc, mul_comm (4 ^ (k - 1)) 2, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hr).trans <|
      herr_sum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcardAB))
  set P := 2 ^ m * (m * 2 ^ m) ^ (k - 1)
  set N := Fintype.card S * P
  have hpow : (m * 2 ^ m) ^ k = m * P := by
    rw [show (m * 2 ^ m) ^ k = (m * 2 ^ m) ^ (k - 1) * (m * 2 ^ m) by
      rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos k)]]
    ring
  have havg := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) =>
    (formulaSize_mul_le_leafCount_add_eirsFailures f (ps s)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hleaf s)) _)
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    ← mul_sum, hpow] at havg
  rw [hpow] at h2fail
  have hpos : 0 < N := Nat.mul_pos Fintype.card_pos <| Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.pow_pos (Nat.mul_pos hmpos (Nat.pow_pos (by decide))))
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have h1 := Nat.mul_le_mul_left 2 havg
  have h2 := Nat.mul_le_mul_left (formulaSize f) h2fail
  rw [show 2 * (Fintype.card S * (formulaSize f * (m * P))) = 2 * (N * (m * formulaSize f)) by ring,
    show 2 * (Fintype.card S * (P * L) + formulaSize f * ∑ s : S, eirsFailures f (ps s)) =
      N * (2 * L) + formulaSize f * (2 * ∑ s : S, eirsFailures f (ps s)) by ring] at h1
  rw [show formulaSize f * (m * P * Fintype.card S) = N * (m * formulaSize f) by ring] at h2
  omega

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
  obtain ⟨u₀, v₀, j₀, hu₀, hv₀, hj₀, hagree⟩ : ∃ (u v : BitString k) (j₀ : Fin k),
      f u = true ∧ f v = false ∧ u j₀ ≠ v j₀ ∧ ∀ j : Fin k, j ≠ j₀ → u j = v j := by
    obtain ⟨u₁, hu₁⟩ := hf true
    obtain ⟨v₁, hv₁⟩ := hf false
    obtain ⟨x, j₀, hne⟩ := BitString.exists_update_ne_of_nonconstant (f := f)
      ⟨u₁, v₁, ne_of_eq_of_ne hu₁ (ne_of_ne_of_eq (by decide) hv₁.symm)⟩
    cases hx : f x <;> cases hy : f (Function.update x j₀ (!x j₀))
    · exact absurd (hy.trans hx.symm) hne
    · exact ⟨_, x, j₀, hy, hx, by simp, fun j hj => Function.update_of_ne hj _ x⟩
    · exact ⟨x, _, j₀, hx, hy, by simp, fun j hj => (Function.update_of_ne hj _ x).symm⟩
    · exact absurd (hy.trans hx.symm) hne
  let embedA (a : BitString m) : KWURInput k m :=
    (u₀, fun j => if j = j₀ then a else fun _ => false)
  let embedB (b : BitString m) : KWURInput k m :=
    (v₀, fun j => if j = j₀ then b else fun _ => false)
  let qs (s : S) : Protocol (BitString m) (BitString m) (Fin m) :=
    ((ps s).comap embedA embedB).map Prod.snd
  have h4m : 2 ^ m * 2 ^ m = 4 ^ m := (mul_pow 2 2 m).symm
  have hq_err_sum :
      2 ^ r * ∑ s : S, universalRelFailures (qs s) ≤ 4 ^ m * Fintype.card S := by
    have h := two_pow_mul_sum_card_filter_le
      ((univ : Finset (BitString m)) ×ˢ (univ : Finset (BitString m)))
      (fun s ab => ab.1 ≠ ab.2 ∧ ab.1 ((qs s).run ab.1 ab.2) = ab.2 ((qs s).run ab.1 ab.2))
      r fun ⟨a, b⟩ _ => by
        rcases eq_or_ne a b with rfl | hab
        · simp
        refine (Nat.mul_le_mul_left (2 ^ r) (card_le_card fun s hs => ?_)).trans
          (herr u₀ v₀ hu₀ hv₀ (embedA a).2 (embedB b).2 fun j => by
            by_cases hj : j = j₀ <;> simp [embedA, embedB, hj, hj₀, hab, hagree])
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        rintro ⟨huv, hbit⟩
        have hi : ((ps s).run (embedA a) (embedB b)).1 = j₀ :=
          by_contra fun hne => huv (hagree _ hne)
        simp only [embedA, embedB, hi, ↓reduceIte] at hbit
        exact hbit (by simpa only [qs, Protocol.run_map, Protocol.run_comap] using hs.2)
    simpa only [universalRelFailures, card_product, card_univ, BitString.card, h4m] using h
  have hcs_avg := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) =>
    (universalRel_leafCount_lower_bound (qs s)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by
        simpa only [qs, Protocol.leafCount_map, Protocol.leafCount_comap] using hleaf s)))
  rw [sum_const, card_univ, smul_eq_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul] at hcs_avg
  have h2rm : 2 ^ r * 2 ^ m ≤ 4 ^ m :=
    (Nat.mul_le_mul_right (2 ^ m) (Nat.pow_le_pow_right (by decide) hrm)).trans_eq h4m
  have h1 := Nat.mul_le_mul_left (2 ^ r) hcs_avg
  have h2 := Nat.mul_le_mul_left (2 * L)
    (Nat.add_le_add hq_err_sum (Nat.mul_le_mul_left (Fintype.card S) h2rm))
  rw [show 2 ^ r * (Fintype.card S * 4 ^ m) = Fintype.card S * 4 ^ m * 2 ^ r by ring,
    show 2 ^ r * (2 * L * ((∑ s : S, universalRelFailures (qs s)) + Fintype.card S * 2 ^ m)) =
      2 * L * (2 ^ r * (∑ s : S, universalRelFailures (qs s)) +
        Fintype.card S * (2 ^ r * 2 ^ m)) by ring] at h1
  rw [show 2 * L * (4 ^ m * Fintype.card S + Fintype.card S * 4 ^ m) =
      Fintype.card S * 4 ^ m * (4 * L) by ring] at h2
  exact Nat.le_of_mul_le_mul_left (h1.trans h2)
    (Nat.mul_pos Fintype.card_pos (Nat.pow_pos (by decide)))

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
  · have hb : (ps s).depth ≤ pKW.depth + (20 * Nat.clog 2 m + 20 * r) := by
      simpa only [Protocol.depth_comap] using
        Protocol.depth_bind_le (p := pKW.comap Prod.fst Prod.fst)
        fun _ => by simpa only [Protocol.depth_map, Protocol.depth_comap] using
          depth_frpuUniversalProtocol_le (n := m) (k := r) hm s
    omega
  · have huj : u (pKW.run u v) ≠ v (pKW.run u v) := hpKW u hu v hv
    convert frpuUniversalProtocol_error_le (n := m) (k := r) hm (hcons _ huj) using 2
    congr 1
    ext s
    simp [ps, Protocol.run_bind, Protocol.run_map, Protocol.run_comap, huj]

end Cslib.Circuits.Boolean
