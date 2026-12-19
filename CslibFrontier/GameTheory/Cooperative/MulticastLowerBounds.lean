/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.GameTheory.Cooperative.MulticastCostSharing.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multicast Cost Sharing: Randomized Communication, Cut-Link, and Round Lower Bounds

This module completes the distributed complexity lower bounds for multicast cost sharing from
[FeigenbaumPapadimitriouShenker2001] and [FeigenbaumSchapiraShenker2007], Chapter 14
(§14.2.2, Theorems 14.1–14.2, pp. 369–370), building on
`CslibFrontier/GameTheory/Cooperative/MulticastCostSharing.lean` and
`CslibFrontier/Computability/Communication/Disjointness.lean`:

1. **Theorem 14.1 (randomized and deterministic `Ω(|P|)` communication over linearly many links
   for `SH`)** ([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007], p. 369):
   - On the fixed multicast tree `disjointnessMulticast n m` (`|V| = m + 2`, `|P| = 3 n`
     receivers, single cost-`1` trunk link `(0, 1)` followed by a bridge of `m` zero-cost links
     `1 — 2 — … — (m + 1)`), Alice's `n` receivers reside at node `1` (upstream of all `m` bridge
     links) and Bob's `2 n` receivers reside at node `m + 1` (downstream of all `m` bridge links).
   - Under `disjointnessBidProfile n x y` (`u = 1 / (3 k)` if bit `k` is `true`, else
     `1 / (3 k + 1)`), a receiver at the bottom node is served by `shMechanism` **if and only if**
     `x` and `y` are NOT disjoint (`mem_disjointnessMulticast_shMechanism_serviced_iff`).
   - By reduction from set disjointness (`Cslib.Communication.disjointness`), **every** public-coin
     randomized (`PublicCoin.le_mul_ecomplexityFun_disjointnessMulticast_shServiced`), private-coin
     randomized (`PrivateCoin.le_mul_ecomplexityFun_disjointnessMulticast_shServiced`), arbitrary
     bounded-error `ε ≤ 1 / 2`
     (`PublicCoin.le_of_ecomplexityFun_disjointnessMulticast_shServiced_le`), and deterministic
     (`Protocol.le_ecomplexityFun_disjointnessMulticast_shServiced`) two-party protocol across any
     of the `m` bridge cuts requires `Ω(n) = Ω(|P|)` bits. Setting `m = n` gives `n = |P| / 3`
     (linearly many) separating bridge links (`disjointnessBridgeLinks_card`).
2. **Theorem 14.2 (marginal cut-link bid dependence and `Ω(diam(T))`-round lower bound for
   `MC`)** ([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007], p. 370):
   - **Cut-link bid dependence**: on a single cost-`1` trunk link with an upstream receiver and a
     downstream receiver across a cut link, `mcMechanism` decisions at the upstream node depend
     strictly on the downstream bid and decisions at the downstream node depend strictly on the
     upstream bid (`mc_requires_upward_info`, `mc_requires_downward_info`), matching the two-way
     information transfer behind Theorem 14.2's bidirectional `2`-message argument.
   - **Synchronous `2 d`-round lower bound**: defines synchronous neighbor-only message-passing
     protocols `SyncTreeProtocol` on `RootedTree.toSimpleGraph`, proves the light-cone locality
     invariant (`SyncTreeProtocol.runOutput_eq_of_eq_on_ball`), and constructs the two-branch tree
     `vBranchMulticast d` whose hop distance is at most `2 d`
     (`vBranchTree_reachableWithin_two_mul`) and whose opposite leaves are at distance at least
     `2 d` (`vBranchTree_not_reachableWithin_leaves`), so any synchronous protocol computing `MC`
     requires at least `2 d` rounds (`mc_syncRounds_ge_diam`).

## Main definitions

* `Cslib.GameTheory.disjointnessMulticast`, `Cslib.GameTheory.disjointnessBidProfile`,
  `Cslib.GameTheory.disjointnessBridgeLinks`: fixed `3 n`-receiver bridge multicast instance
  reducing `Cslib.Communication.disjointness` to `shMechanism` across `m` bridge cuts.
* `Cslib.GameTheory.RootedTree.toSimpleGraph`, `Cslib.GameTheory.RootedTree.ReachableWithin`:
  undirected tree graph and `r`-hop ball relation.
* `Cslib.GameTheory.twoLinkMC`: `3`-vertex two-link multicast instance demonstrating cut-link bid
  dependence for `mcMechanism`.
* `Cslib.GameTheory.SyncTreeProtocol`: synchronous neighbor-only message-passing protocol on a
  rooted tree.
* `Cslib.GameTheory.VBranchNode`, `Cslib.GameTheory.vBranchTree`,
  `Cslib.GameTheory.vBranchMulticast`: two-branch multicast instance with hop diameter `2 d` for
  `d ≥ 1` (`vBranchTree_reachableWithin_two_mul`, `vBranchTree_not_reachableWithin_leaves`).

## Main results

* `Cslib.GameTheory.mem_disjointnessMulticast_shMechanism_serviced_iff`: exact equivalence between
  `shMechanism` service on `disjointnessMulticast` and non-disjointness of `(x, y)`.
* `Cslib.GameTheory.disjointnessBridgeLinks_card`,
  `Cslib.GameTheory.disjointnessBridgeLinks_separates`: all `m` bridge links strictly separate
  Alice's upstream receivers from Bob's downstream receivers (linearly many, `m = |P| / 3`, when
  `m = n`).
* `Cslib.GameTheory.PublicCoin.le_mul_ecomplexityFun_disjointnessMulticast_shServiced`,
  `Cslib.GameTheory.PrivateCoin.le_mul_ecomplexityFun_disjointnessMulticast_shServiced`,
  `Cslib.GameTheory.PublicCoin.le_of_ecomplexityFun_disjointnessMulticast_shServiced_le`,
  `Cslib.GameTheory.Protocol.le_ecomplexityFun_disjointnessMulticast_shServiced`: **Theorem 14.1**
  randomized (public-coin and private-coin) and deterministic `Ω(|P|)` communication lower bounds
  for `SH`.
* `Cslib.GameTheory.mc_requires_upward_info`, `Cslib.GameTheory.mc_requires_downward_info`:
  marginal `MC` service-bit dependence on the remote receiver's bid across cut link `(1, 2)` of
  `twoLinkMC` (cut-link dependence steps motivating **Theorem 14.2**; an asynchronous
  two-message protocol model is not formalized).
* `Cslib.GameTheory.SyncTreeProtocol.runOutput_eq_of_eq_on_ball`,
  `Cslib.GameTheory.vBranchTree_reachableWithin_two_mul`,
  `Cslib.GameTheory.vBranchTree_not_reachableWithin_leaves`,
  `Cslib.GameTheory.mc_syncRounds_ge_diam`: light-cone locality, `≤ 2 d` hop bound, `≥ 2 d`
  opposite-leaf distance lower bound, and `2 d` synchronous round lower bound (**Theorem 14.2**).

## References

* [J. Feigenbaum, C. H. Papadimitriou, S. Shenker, *Sharing the Cost of Multicast
  Transmissions*][FeigenbaumPapadimitriouShenker2001]
* [J. Feigenbaum, M. Schapira, S. Shenker, *Distributed Algorithmic Mechanism
  Design*][FeigenbaumSchapiraShenker2007]
* [B. Kalyanasundaram, G. Schnitger, *The probabilistic communication complexity of set
  intersection*][KalyanasundaramSchnitger1992]
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992]
-/

public section

namespace Cslib.GameTheory

open Finset Cslib.Communication

/-! ## 1. Theorem 14.1: Randomized `Ω(|P|)` lower bound over linearly many links for `SH` -/

section ShapleyDisjointness

private def bridgeTree (m : ℕ) : RootedTree (Fin (m + 2)) where
  root := ⟨0, by omega⟩
  parent v := ⟨v.val - 1, by omega⟩
  parent_root := rfl
  reaches_root v := ⟨v.val, by
    have hiter : ∀ k (w : Fin (m + 2)),
        ((fun u : Fin (m + 2) => (⟨u.val - 1, by omega⟩ : Fin (m + 2)))^[k] w) =
          ⟨w.val - k, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro w
        rw [Function.iterate_succ_apply', ih]
        ext; dsimp; omega
    rw [hiter]
    ext; simp⟩

private theorem bridgeTree_iter (m k : ℕ) (w : Fin (m + 2)) :
    (bridgeTree m).parent^[k] w = ⟨w.val - k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext; simp [bridgeTree]; omega

private theorem bridgeTree_anc_iff (m : ℕ) (u w : Fin (m + 2)) :
    (bridgeTree m).IsAncestor u w ↔ u.val ≤ w.val := by
  refine ⟨?_, fun hle => ⟨w.val - u.val,
    (bridgeTree_iter m _ w).trans (Fin.ext (Nat.sub_sub_self hle))⟩⟩
  rintro ⟨k, rfl⟩
  simp [bridgeTree_iter]

/-- Fixed multicast instance `disjointnessMulticast n m` reducing set disjointness on `n`-bit
strings to `shMechanism` across `m` zero-cost bridge links:
- Path tree on `Fin (m + 2)` (`0` root, `1` Alice's node with trunk cost `1`, `2, …, m + 1`
  zero-cost bridge path with Bob's node at `m + 1`).
- Population `Fin n ⊕ (Fin n × Bool)` of `3 n` receivers: Alice's `n` receivers at node `1` and
  Bob's `2 n` receivers at node `m + 1`. -/
def disjointnessMulticast (n m : ℕ) : MulticastInstance (Fin (m + 2)) (Fin n ⊕ (Fin n × Bool)) where
  tree := bridgeTree m
  edgeCost v := if v.val = 1 then 1 else 0
  edgeCost_root := by simp [bridgeTree]
  edgeCost_nonneg v := by split_ifs <;> norm_num
  loc
    | Sum.inl _ => ⟨1, by omega⟩
    | Sum.inr _ => ⟨m + 1, by omega⟩

/-- The `m` bridge links `(v - 1, v)` (`2 ≤ v.val`) between Alice's node `1` and Bob's node
`m + 1` in `disjointnessMulticast n m`. -/
def disjointnessBridgeLinks (m : ℕ) : Finset (Fin (m + 2)) :=
  Finset.univ.filter fun v : Fin (m + 2) => 2 ≤ v.val

theorem disjointnessBridgeLinks_card (m : ℕ) : (disjointnessBridgeLinks m).card = m := by
  let emb : Fin m ↪ Fin (m + 2) :=
    { toFun := fun i => ⟨i.val + 2, by omega⟩
      inj' := fun a b h => Fin.ext (by have := Fin.mk.inj h; omega) }
  have heq : disjointnessBridgeLinks m = (Finset.univ : Finset (Fin m)).map emb := by
    ext v
    simp only [disjointnessBridgeLinks, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · intro hv
      have hlt := v.isLt
      exact ⟨⟨v.val - 2, by omega⟩, Fin.ext (by change v.val - 2 + 2 = v.val; omega)⟩
    · rintro ⟨i, rfl⟩
      change 2 ≤ i.val + 2; omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every link `v ∈ disjointnessBridgeLinks m` strictly separates Alice's upstream receivers
(`∉ subtreeNodes v`) from Bob's downstream receivers (`∈ subtreeNodes v`). When `m = n`, there
are `n = |P| / 3` (linearly many) such separating links. -/
theorem disjointnessBridgeLinks_separates (n m : ℕ) {v : Fin (m + 2)}
    (hv : v ∈ disjointnessBridgeLinks m) :
    (∀ i : Fin n,
      (disjointnessMulticast n m).loc (Sum.inl i) ∉
        (disjointnessMulticast n m).tree.subtreeNodes v) ∧
    (∀ p : Fin n × Bool,
      (disjointnessMulticast n m).loc (Sum.inr p) ∈
        (disjointnessMulticast n m).tree.subtreeNodes v) := by
  have hv2 : 2 ≤ v.val := (Finset.mem_filter.mp hv).2
  have hvlt := v.isLt
  refine ⟨fun i hmem => ?_, fun p => ?_⟩
  · have hanc := (RootedTree.mem_subtreeNodes _).mp hmem
    change (bridgeTree m).IsAncestor v ⟨1, by omega⟩ at hanc
    rw [bridgeTree_anc_iff] at hanc
    have hval1 : (⟨1, by omega⟩ : Fin (m + 2)).val = 1 := rfl
    omega
  · rw [RootedTree.mem_subtreeNodes]
    change (bridgeTree m).IsAncestor v ⟨m + 1, by omega⟩
    rw [bridgeTree_anc_iff]
    have hvalm : (⟨m + 1, by omega⟩ : Fin (m + 2)).val = m + 1 := rfl
    omega

/-- Every receiver in `disjointnessMulticast n m` shares the single cost-`1` trunk link `(0, 1)`,
so on any nonempty coalition `R`, each `j ∈ R` has exact Shapley cost share `1 / |R|`. -/
theorem disjointnessMulticast_shShare (n m : ℕ)
    (R : Finset (Fin n ⊕ (Fin n × Bool))) (j : Fin n ⊕ (Fin n × Bool)) :
    (disjointnessMulticast n m).shShare R j = if j ∈ R then 1 / (R.card : ℝ) else 0 := by
  rw [MulticastInstance.shShare_apply]
  split_ifs with hjR
  · have hanc1 : ∀ r : Fin n ⊕ (Fin n × Bool),
        (disjointnessMulticast n m).tree.IsAncestor ⟨1, by omega⟩
          ((disjointnessMulticast n m).loc r) := fun r => by
      cases r
      · change (bridgeTree m).IsAncestor ⟨1, by omega⟩ ⟨1, by omega⟩
        rw [bridgeTree_anc_iff]
      · change (bridgeTree m).IsAncestor ⟨1, by omega⟩ ⟨m + 1, by omega⟩
        rw [bridgeTree_anc_iff]
        have h1 : (⟨1, by omega⟩ : Fin (m + 2)).val = 1 := rfl
        have h2 : (⟨m + 1, by omega⟩ : Fin (m + 2)).val = m + 1 := rfl
        omega
    rw [Finset.sum_filter,
      Finset.sum_eq_single (⟨1, by omega⟩ : Fin (m + 2))
        (fun v _ hv => by
          have hne : v.val ≠ 1 := fun h => hv (Fin.ext h)
          simp [disjointnessMulticast, hne])
        (fun h => absurd (Finset.mem_univ _) h)]
    have hflt : (R.filter fun r =>
        (disjointnessMulticast n m).tree.IsAncestor ⟨1, by omega⟩
          ((disjointnessMulticast n m).loc r)) = R :=
      Finset.filter_true_of_mem fun r _ => hanc1 r
    simp only [hanc1 j, ↓reduceIte, hflt]
    rfl
  · rfl

/-- Two-party bid profile on `disjointnessMulticast n m` induced by Alice's `x : BitString n` and
Bob's `y : BitString n`: Alice's receiver `i` bids `1 / (3 (i + 1))` if `x i = true` and
`1 / (3 (i + 1) + 1)` otherwise; Bob's pair `(i, c)` bids `1 / (3 (i + 1))` if `y i = true` and
`1 / (3 (i + 1) + 1)` otherwise. -/
@[expose] noncomputable def disjointnessBidProfile (n : ℕ) (x y : BitString n) :
    Fin n ⊕ (Fin n × Bool) → ℝ
  | Sum.inl i =>
    if x i = true then (1 : ℝ) / ((3 * (i.val + 1) : ℕ) : ℝ)
    else (1 : ℝ) / ((3 * (i.val + 1) + 1 : ℕ) : ℝ)
  | Sum.inr (i, _) =>
    if y i = true then (1 : ℝ) / ((3 * (i.val + 1) : ℕ) : ℝ)
    else (1 : ℝ) / ((3 * (i.val + 1) + 1 : ℕ) : ℝ)

/-- Integer inverse-bid threshold `disjDenom x y j` (`3 (i + 1)` if active, `3 (i + 1) + 1` if
inactive) so `disjointnessBidProfile n x y j = 1 / (disjDenom x y j : ℝ)`. -/
private def disjDenom {n : ℕ} (x y : BitString n) : Fin n ⊕ (Fin n × Bool) → ℕ
  | Sum.inl i => if x i = true then 3 * (i.val + 1) else 3 * (i.val + 1) + 1
  | Sum.inr (i, _) => if y i = true then 3 * (i.val + 1) else 3 * (i.val + 1) + 1

private theorem disjDenom_pos {n : ℕ} (x y : BitString n) (j : Fin n ⊕ (Fin n × Bool)) :
    0 < disjDenom x y j := by
  rcases j with i | ⟨i, c⟩ <;> dsimp [disjDenom] <;> split_ifs <;> omega

private theorem disjointnessBidProfile_eq_inv_denom {n : ℕ} (x y : BitString n)
    (j : Fin n ⊕ (Fin n × Bool)) :
    disjointnessBidProfile n x y j = (1 : ℝ) / ((disjDenom x y j : ℕ) : ℝ) := by
  rcases j with i | ⟨i, c⟩ <;> dsimp [disjointnessBidProfile, disjDenom] <;> split_ifs <;> rfl

private theorem one_div_le_bid_iff {n : ℕ} (x y : BitString n) {s : ℕ} (hs : 0 < s)
    (j : Fin n ⊕ (Fin n × Bool)) :
    (1 : ℝ) / (s : ℝ) ≤ disjointnessBidProfile n x y j ↔ disjDenom x y j ≤ s := by
  rw [disjointnessBidProfile_eq_inv_denom]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hd_pos : (0 : ℝ) < (disjDenom x y j : ℝ) := Nat.cast_pos.mpr (disjDenom_pos x y j)
  rw [one_div_le_one_div hs_pos hd_pos, Nat.cast_le]

/-- **Key counting lemma**: for every positive coalition size `s`, if at least `s` receivers have
`disjDenom x y j ≤ s`, then `x` and `y` intersect at some coordinate `i : Fin n`. -/
private theorem exists_common_true_of_card_le {n : ℕ} {x y : BitString n} {s : ℕ} (hs : 0 < s)
    (hcard : s ≤ (Finset.univ.filter fun j : Fin n ⊕ (Fin n × Bool) =>
      disjDenom x y j ≤ s).card) :
    ∃ i : Fin n, x i = true ∧ y i = true := by
  let k := s / 3
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
  let QA := Finset.univ.filter fun i : Fin n => disjDenom x y (Sum.inl i) ≤ s
  let QB := Finset.univ.filter fun p : Fin n × Bool => disjDenom x y (Sum.inr p) ≤ s
  have hQ_card : (Finset.univ.filter fun j : Fin n ⊕ (Fin n × Bool) =>
      disjDenom x y j ≤ s).card = QA.card + QB.card := by
    simp only [QA, QB, Finset.card_filter, Fintype.sum_sum_type]
  have hlt {b : Bool} {i : Fin n}
      (h : (if b = true then 3 * (i.val + 1) else 3 * (i.val + 1) + 1) ≤ s) : i.val < k := by
    split_ifs at h <;> omega
  have hQA_sub : QA ⊆ A := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt (Finset.mem_filter.mp hi).2⟩
  have hQB_sub : QB ⊆ A ×ˢ (Finset.univ : Finset Bool) := fun p hp =>
    Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt (Finset.mem_filter.mp hp).2⟩,
        Finset.mem_univ _⟩
  have hA_le_k : A.card ≤ k :=
    (Finset.card_le_card_of_injOn Fin.val (fun _ hi => Finset.mem_range.mpr
      (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn).trans_eq (Finset.card_range k)
  have hAB : (A ×ˢ (Finset.univ : Finset Bool)).card = 2 * A.card := by
    simp [Finset.card_product, mul_comm]
  have hQA_eq : QA = A := Finset.eq_of_subset_of_card_le hQA_sub (by finset_card)
  have hQB_eq : QB = A ×ˢ Finset.univ := Finset.eq_of_subset_of_card_le hQB_sub (by finset_card)
  have hs_eq : s = 3 * k := by finset_card
  let i₀ : Fin n := ⟨k - 1, by finset_card⟩
  have hi₀A : i₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change k - 1 < k
    omega⟩
  have htrue {b : Bool}
      (h : (if b = true then 3 * (i₀.val + 1) else 3 * (i₀.val + 1) + 1) ≤ s) : b = true := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, i₀] at h
      omega
    · rfl
  exact ⟨i₀,
    htrue (Finset.mem_filter.mp (show i₀ ∈ QA from hQA_eq ▸ hi₀A)).2,
    htrue (Finset.mem_filter.mp
      (show (i₀, false) ∈ QB from hQB_eq ▸ Finset.mem_product.mpr ⟨hi₀A, Finset.mem_univ false⟩)).2⟩

private theorem exists_common_true_of_shMechanism_nonempty {n m : ℕ} {x y : BitString n}
    (hne : ((disjointnessMulticast n m).shMechanism.serviced
      (disjointnessBidProfile n x y)).Nonempty) :
    ∃ i : Fin n, x i = true ∧ y i = true := by
  set I := disjointnessMulticast n m
  set b := disjointnessBidProfile n x y
  set S := I.shScheme.moulinServiced b
  have hS_pos : 0 < S.card := Finset.card_pos.mpr (by simpa [S, I.shMechanism_serviced] using hne)
  have hgreat := I.shScheme.isGreatest_isWilling_moulinServiced I.shScheme_isCrossMonotone b
  have hS_sub : S ⊆ Finset.univ.filter fun j => disjDenom x y j ≤ S.card := fun j hjS => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    have hw := hgreat.1 j hjS
    rw [MulticastInstance.shScheme_share, disjointnessMulticast_shShare, ite_eq_left hjS] at hw
    exact (one_div_le_bid_iff x y hS_pos j).mp hw
  exact exists_common_true_of_card_le hS_pos (Finset.card_le_card hS_sub)

/-- **Exact disjointness characterization of `SH` on `disjointnessMulticast n m`**: for `0 < n`,
Bob's bottom receiver `Sum.inr (⟨0, hn⟩, false)` is served by `shMechanism` on
`disjointnessBidProfile n x y` if and only if `disjointness x y = false` (i.e., `x` and `y` share
a `true` coordinate). -/
theorem mem_disjointnessMulticast_shMechanism_serviced_iff {n m : ℕ} (hn : 0 < n)
    (x y : BitString n) :
    Sum.inr (⟨0, hn⟩, false) ∈
        (disjointnessMulticast n m).shMechanism.serviced (disjointnessBidProfile n x y) ↔
      disjointness x y = false := by
  constructor
  · intro hmem
    obtain ⟨i, hxi, hyi⟩ := exists_common_true_of_shMechanism_nonempty ⟨_, hmem⟩
    simp only [disjointness, decide_eq_false_iff_not, not_forall]
    exact ⟨i, by simp [hxi, hyi]⟩
  · intro hdisj
    set I := disjointnessMulticast n m
    set b := disjointnessBidProfile n x y
    rw [I.shMechanism_serviced]
    have hgreat := I.shScheme.isGreatest_isWilling_moulinServiced I.shScheme_isCrossMonotone b
    simp only [disjointness, decide_eq_false_iff_not, not_forall, Bool.and_eq_false_iff,
      not_or, Bool.not_eq_false] at hdisj
    obtain ⟨i, hxi, hyi⟩ := hdisj
    let SA : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j ≤ i
    let SB : Finset (Fin n × Bool) := Finset.univ.filter fun p : Fin n × Bool => p.1 ≤ i
    let S : Finset (Fin n ⊕ (Fin n × Bool)) :=
      SA.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ SB.map ⟨Sum.inr, Sum.inr_injective⟩
    have hSA_card : SA.card = i.val + 1 := by
      have himg : SA.image Fin.val = Finset.range (i.val + 1) := by
        ext a
        simp only [Finset.mem_image, SA, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hji, rfl⟩
          exact Nat.lt_succ_of_le hji
        · intro ha
          exact ⟨⟨a, by omega⟩, Fin.le_def.mpr (by dsimp; omega), rfl⟩
      rw [← Finset.card_image_of_injective SA Fin.val_injective, himg, Finset.card_range]
    have hSB_card : SB.card = 2 * (i.val + 1) := by
      have heq : SB = SA ×ˢ (Finset.univ : Finset Bool) := by
        ext ⟨j, c⟩; simp [SA, SB]
      rw [heq, Finset.card_product, hSA_card, Finset.card_univ, Fintype.card_bool]; omega
    have hS_card : S.card = 3 * (i.val + 1) := by
      rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, hSA_card, hSB_card]
      · omega
      · refine Finset.disjoint_left.mpr fun z hA hB => ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp hB
        simp at h
    have hS_willing : I.shScheme.IsWilling b S := fun z hzS => by
      rw [MulticastInstance.shScheme_share, disjointnessMulticast_shShare, ite_eq_left hzS,
        one_div_le_bid_iff x y (by omega : 0 < S.card) z, hS_card]
      rcases Finset.mem_union.mp hzS with hzA | hzB
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hzA
        have hj_le : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
        rcases eq_or_lt_of_le hj_le with heq | hlt
        · have hj_eq : j = i := Fin.ext heq
          subst hj_eq
          simp [disjDenom, hxi]
        · dsimp [disjDenom]; split_ifs <;> omega
      · obtain ⟨⟨j, c⟩, hj, rfl⟩ := Finset.mem_map.mp hzB
        have hj_le : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
        rcases eq_or_lt_of_le hj_le with heq | hlt
        · have hj_eq : j = i := Fin.ext heq
          subst hj_eq
          simp [disjDenom, hyi]
        · dsimp [disjDenom]; split_ifs <;> omega
    have h0_mem : Sum.inr (⟨0, hn⟩, false) ∈ S := by
      refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨(⟨0, hn⟩, false), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
    exact hgreat.2 hS_willing h0_mem

/-- Exact complement form: `shMechanism.serviced` on `disjointnessMulticast` is empty iff `x` and
`y` are disjoint. -/
theorem disjointnessMulticast_shMechanism_serviced_eq_empty_iff {n m : ℕ} (hn : 0 < n)
    (x y : BitString n) :
    (disjointnessMulticast n m).shMechanism.serviced (disjointnessBidProfile n x y) = ∅ ↔
      disjointness x y = true := by
  constructor
  · intro hemp
    cases h : disjointness x y
    · exfalso
      have hmem := (mem_disjointnessMulticast_shMechanism_serviced_iff (m := m) hn x y).mpr h
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    · rfl
  · intro htrue
    by_contra hne
    obtain ⟨i, hxi, hyi⟩ :=
      exists_common_true_of_shMechanism_nonempty (Finset.ne_empty_iff_nonempty.mp hne)
    simp only [disjointness, decide_eq_true_eq] at htrue
    have := htrue i
    simp [hxi, hyi] at this

/-- Boolean service bit for Bob's bottom receiver `Sum.inr (⟨0, hn⟩, false)` on
`disjointnessMulticast n m`. -/
noncomputable def disjointnessShBit (n m : ℕ) (hn : 0 < n) (x y : BitString n) : Bool :=
  decide (Sum.inr (⟨0, hn⟩, false) ∈
    (disjointnessMulticast n m).shMechanism.serviced (disjointnessBidProfile n x y))

theorem disjointnessShBit_eq_not_disjointness {n m : ℕ} (hn : 0 < n) (x y : BitString n) :
    disjointnessShBit n m hn x y = !disjointness x y := by
  unfold disjointnessShBit
  cases h : disjointness x y
  · rw [decide_eq_true ((mem_disjointnessMulticast_shMechanism_serviced_iff (m := m) hn x y).mpr h)]
    rfl
  · rw [decide_eq_false (by
      rw [mem_disjointnessMulticast_shMechanism_serviced_iff (m := m) hn x y, h]; decide)]
    rfl

private theorem publicCoin_ecomplexityFun_not_le {X Y : Type*} (ε : ℝ) (f : X → Y → Bool) :
    PublicCoin.ecomplexityFun ε (fun x y => !f x y) ≤ PublicCoin.ecomplexityFun ε f := by
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  let μ' : PublicCoin X Y Bool := μ.map (Protocol.map (!·))
  have hsol : μ'.Solves ε (fun x y z => (!f x y) = z) Set.univ Set.univ := by
    intro x hx y hy
    have hle := hμ x hx y hy
    have herr : μ'.errorProb (fun x y z => (!f x y) = z) x y =
        μ.errorProb (fun x y z => f x y = z) x y := by
      simp only [PublicCoin.errorProb, μ', Probability.PMF.errorProb,
        PMF.toOuterMeasure_map_apply]
      congr 2
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_map]
      cases f x y <;> cases p.run x y <;> decide
    rwa [herr]
  have hdepth : μ'.depth ≤ μ.depth := by
    refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    rw [Protocol.depth_map]
    exact PublicCoin.depth_le_depth hp
  exact (PublicCoin.ecomplexity_le_depth hsol).trans hdepth

/-- **Theorem 14.1 (public-coin randomized `Ω(|P|)` communication lower bound for `SH`)**
([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007], p. 369): any public-coin
randomized two-party protocol with error `1 / 3` across any of the `m` bridge links of
`disjointnessMulticast n m` (`|P| = 3 n` receivers) computing whether Bob's bottom receiver is
served by `shMechanism` requires `Ω(n) = Ω(|P|)` bits (`n ≤ 2 ^ 16 * R + 2 ^ 12`). -/
theorem PublicCoin.le_mul_ecomplexityFun_disjointnessMulticast_shServiced {n m : ℕ} (hn : 0 < n) :
    (n : ℕ∞) ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3) (disjointnessShBit n m hn) + 2 ^ 12 := by
  have hfun : (fun x y : BitString n => !disjointnessShBit n m hn x y) = disjointness := by
    funext x y
    rw [disjointnessShBit_eq_not_disjointness, Bool.not_not]
  have hle : PublicCoin.ecomplexityFun (1 / 3) (disjointness : BitString n → BitString n → Bool) ≤
      PublicCoin.ecomplexityFun (1 / 3) (disjointnessShBit n m hn) := by
    rw [← hfun]
    exact publicCoin_ecomplexityFun_not_le (1 / 3) (disjointnessShBit n m hn)
  exact (PublicCoin.le_mul_ecomplexityFun_disjointness_add n).trans (by gcongr)

/-- **Theorem 14.1 (private-coin randomized `Ω(|P|)` communication lower bound for `SH`)**
([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007], p. 369): any private-coin
randomized two-party protocol with error `1 / 3` across any of the `m` bridge links of
`disjointnessMulticast n m` requires `Ω(n) = Ω(|P|)` bits (`n ≤ 2 ^ 16 * R + 2 ^ 12`). -/
theorem PrivateCoin.le_mul_ecomplexityFun_disjointnessMulticast_shServiced {n m : ℕ} (hn : 0 < n) :
    (n : ℕ∞) ≤ 2 ^ 16 * PrivateCoin.ecomplexityFun (1 / 3) (disjointnessShBit n m hn) + 2 ^ 12 :=
  (PublicCoin.le_mul_ecomplexityFun_disjointnessMulticast_shServiced hn).trans
    (by gcongr; exact PublicCoin.ecomplexityFun_le_privateCoin)

/-- **Theorem 14.1 (arbitrary bounded-error `ε ≤ 1 / 2` public-coin lower bound for `SH`)**
([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007], p. 369): if a public-coin
protocol computes `disjointnessShBit n m hn` with error `ε ≤ 1 / 2` and cost at most `c`, then
`n ≤ 2 ^ 10 * r * c + 2 ^ 12` for every `r` with `(4 * ε * (1 - ε)) ^ r ≤ 1 / 64`. -/
theorem PublicCoin.le_of_ecomplexityFun_disjointnessMulticast_shServiced_le
    {n m c r : ℕ} (hn : 0 < n) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hr : (4 * ε * (1 - ε)) ^ r ≤ 1 / 64)
    (hc : PublicCoin.ecomplexityFun ε (disjointnessShBit n m hn) ≤ c) :
    n ≤ 2 ^ 10 * r * c + 2 ^ 12 := by
  have hfun : (fun x y : BitString n => !disjointnessShBit n m hn x y) = disjointness := by
    funext x y
    rw [disjointnessShBit_eq_not_disjointness, Bool.not_not]
  refine PublicCoin.le_of_ecomplexityFun_disjointness_le hε hr ?_
  rw [← hfun]
  exact (publicCoin_ecomplexityFun_not_le ε (disjointnessShBit n m hn)).trans hc

/-- **Theorem 14.1 (deterministic `(n + 1)`-bit lower bound across every bridge link of
`disjointnessMulticast n m`)** ([FeigenbaumPapadimitriouShenker2001];
[FeigenbaumSchapiraShenker2007], p. 369). -/
theorem Protocol.le_ecomplexityFun_disjointnessMulticast_shServiced {n m : ℕ} (hn : 0 < n) :
    (n + 1 : ℕ∞) ≤ Protocol.ecomplexityFun (disjointnessShBit n m hn) := by
  have hfun : disjointnessShBit n m hn = fun x y : BitString n => !disjointness x y :=
    funext fun x => funext fun y => disjointnessShBit_eq_not_disjointness hn x y
  rw [hfun, Protocol.ecomplexityFun_not]
  exact (ecomplexity_disjointness hn).ge

end ShapleyDisjointness

/-! ## 2. Theorem 14.2: Cut-link bid dependence and `Ω(diam(T))`-round lower bound for `MC` -/

section MarginalCostLowerBounds

/-! ### Marginal cut-link bid dependence for `MC` (Theorem 14.2 motivation, p. 370) -/

/-- Two-link path multicast instance (`0 — 1 — 2`, trunk link `(0, 1)` of cost `1`, cut link
`(1, 2)` of cost `0`) with upstream receiver `false` at node `1` and downstream receiver `true` at
node `2`. -/
def twoLinkMC : MulticastInstance (Fin 3) Bool where
  tree := bridgeTree 1
  edgeCost v := if v.val = 1 then 1 else 0
  edgeCost_root := by simp [bridgeTree]
  edgeCost_nonneg v := by split_ifs <;> norm_num
  loc
    | false => ⟨1, by omega⟩
    | true => ⟨2, by omega⟩

/-- Edge-cost specification of `twoLinkMC`: trunk link `1` costs `1`, and all other vertices
cost `0`. -/
@[simp] theorem twoLinkMC_edgeCost (v : Fin 3) :
    twoLinkMC.edgeCost v = if v.val = 1 then 1 else 0 := by
  rfl

/-- Receiver `false` of `twoLinkMC` sits at the upstream node `1`. -/
@[simp] theorem twoLinkMC_loc_false : twoLinkMC.loc false = ⟨1, by omega⟩ := by
  rfl

/-- Receiver `true` of `twoLinkMC` sits at the downstream node `2`. -/
@[simp] theorem twoLinkMC_loc_true : twoLinkMC.loc true = ⟨2, by omega⟩ := by
  rfl

/-- Root of `twoLinkMC.tree`: vertex `0`. -/
@[simp] theorem twoLinkMC_tree_root : twoLinkMC.tree.root = ⟨0, by omega⟩ := by
  rfl

/-- Parent pointer of `twoLinkMC.tree`: `0 ↦ 0`, `1 ↦ 0`, and `2 ↦ 1`. -/
@[simp] theorem twoLinkMC_tree_parent (v : Fin 3) :
    twoLinkMC.tree.parent v = ⟨v.val - 1, by omega⟩ := by
  rfl

/-- Total tree cost of any subset `R : Finset Bool` in `twoLinkMC`: `1` iff `R` is nonempty. -/
theorem twoLinkMC_cost (R : Finset Bool) :
    twoLinkMC.toCostSharingGame.cost R = if R.Nonempty then 1 else 0 := by
  rw [MulticastInstance.toCostSharingGame_cost_eq_sum]
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin 3)
    (fun v _ hv => by
      have hne : v.val ≠ 1 := fun h => hv (Fin.ext h)
      simp [twoLinkMC, hne])
    (fun h => absurd (Finset.mem_univ _) h)]
  have hanc : ∀ j : Bool, twoLinkMC.tree.IsAncestor ⟨1, by omega⟩ (twoLinkMC.loc j) := fun j => by
    cases j <;> change (bridgeTree 1).IsAncestor ⟨1, by omega⟩ _ <;>
      rw [bridgeTree_anc_iff] <;> decide
  have hiff : (∃ j ∈ R, twoLinkMC.tree.IsAncestor ⟨1, by omega⟩ (twoLinkMC.loc j)) ↔ R.Nonempty :=
    ⟨fun ⟨j, hj, _⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, hj, hanc j⟩⟩
  simp only [hiff]
  rfl

/-- Helper for any 2-receiver (`Bool`) cost-`1` multicast instance: when receiver `a` bids `1 / 2`
and the other receiver `!a` bids `0`, `a` is not served; when `!a` bids `1`, `a` is served. -/
private theorem bool_unitCost_mc_flip {V : Type*} [Fintype V] [DecidableEq V]
    (M : MulticastInstance V Bool)
    (hcost : ∀ R : Finset Bool, M.toCostSharingGame.cost R = if R.Nonempty then 1 else 0)
    (a : Bool) :
    let b₀ : Bool → ℝ := fun j => if j = a then 1 / 2 else 0
    let b₁ : Bool → ℝ := fun j => if j = a then 1 / 2 else 1
    b₀ a = b₁ a ∧
    a ∉ M.mcMechanism.serviced b₀ ∧
    a ∈ M.mcMechanism.serviced b₁ := by
  intro b₀ b₁
  refine ⟨by simp [b₀, b₁], ?_, ?_⟩
  · rw [M.mcMechanism_serviced]
    intro hmem
    have hge := M.maxNetWelfare_nonneg b₀
    rw [← M.netWelfare_mcReceivers b₀, MulticastInstance.netWelfare_apply, hcost] at hge
    have hne : (M.mcReceivers b₀).Nonempty := ⟨a, hmem⟩
    simp only [hne, ↓reduceIte] at hge
    have hsum : ∑ j ∈ M.mcReceivers b₀, b₀ j ≤ 1 / 2 :=
      calc ∑ j ∈ M.mcReceivers b₀, b₀ j
          ≤ ∑ j : Bool, b₀ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => by
              cases a <;> cases j <;> norm_num [b₀]
        _ = 1 / 2 := by cases a <;> simp [b₀]
    linarith
  · rw [M.mcMechanism_serviced]
    have huniv : M.IsWelfareMaximizingSet b₁ Finset.univ := fun S => by
      simp only [MulticastInstance.netWelfare_apply, hcost]
      have huniv_ne : (Finset.univ : Finset Bool).Nonempty := ⟨a, Finset.mem_univ _⟩
      simp only [huniv_ne, ↓reduceIte]
      have hsum_univ : ∑ j : Bool, b₁ j = 3 / 2 := by cases a <;> simp [b₁] <;> norm_num
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · rw [Finset.sum_empty, hsum_univ]; norm_num
      · simp only [hSne, ↓reduceIte, hsum_univ]
        have hle : ∑ j ∈ S, b₁ j ≤ ∑ j : Bool, b₁ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => by
            cases a <;> cases j <;> norm_num [b₁]
        linarith
    exact (M.isGreatest_isWelfareMaximizingSet_mcReceivers b₁).2 huniv (Finset.mem_univ _)

/-- **Cut-link upward bid dependence**: a single-link marginal bid-dependence step (motivating
Theorem 14.2's two-message discussion, without formalizing a two-message asynchronous protocol
bound): across cut link `(1, 2)` of `twoLinkMC`, the upstream receiver `false` (at node `1`) has
fixed bid `1 / 2`, yet its `MC` membership bit depends strictly on the downstream bid at node `2`
(`0` vs. `1`). -/
theorem mc_requires_upward_info :
    let b₀ : Bool → ℝ := fun j => if j = false then 1 / 2 else 0
    let b₁ : Bool → ℝ := fun j => if j = false then 1 / 2 else 1
    b₀ false = b₁ false ∧
    false ∉ twoLinkMC.mcMechanism.serviced b₀ ∧
    false ∈ twoLinkMC.mcMechanism.serviced b₁ :=
  bool_unitCost_mc_flip twoLinkMC twoLinkMC_cost false

/-- **Cut-link downward bid dependence**: a single-link marginal bid-dependence step (motivating
Theorem 14.2's two-message discussion, without formalizing a two-message asynchronous protocol
bound): across cut link `(1, 2)` of `twoLinkMC`, the downstream receiver `true` (at node `2`) has
fixed bid `1 / 2`, yet its `MC` membership bit depends strictly on the upstream bid at node `1`
(`0` vs. `1`). -/
theorem mc_requires_downward_info :
    let b₀ : Bool → ℝ := fun j => if j = true then 1 / 2 else 0
    let b₁ : Bool → ℝ := fun j => if j = true then 1 / 2 else 1
    b₀ true = b₁ true ∧
    true ∉ twoLinkMC.mcMechanism.serviced b₀ ∧
    true ∈ twoLinkMC.mcMechanism.serviced b₁ :=
  bool_unitCost_mc_flip twoLinkMC twoLinkMC_cost true

/-! ### Synchronous message-passing protocols on rooted trees and `Ω(diam(T))` round lower bound -/

namespace RootedTree

/-- Undirected tree graph induced by a `RootedTree V`: `u` and `v` are adjacent iff one is the
non-root child of the other. -/
@[expose] def toSimpleGraph {V : Type*} (T : RootedTree V) : SimpleGraph V where
  Adj u v := (u ≠ T.root ∧ T.parent u = v) ∨ (v ≠ T.root ∧ T.parent v = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    classical
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩ <;>
    · have hlt := T.depth_parent_lt hu
      rw [hp] at hlt
      exact lt_irrefl _ hlt⟩

/-- `T.ReachableWithin r u w` holds iff vertex `w` is at graph distance at most `r` from `u` in
`T.toSimpleGraph`. -/
@[expose] def ReachableWithin {V : Type*} (T : RootedTree V) : ℕ → V → V → Prop
  | 0, u, w => u = w
  | r + 1, u, w =>
      T.ReachableWithin r u w ∨ ∃ z, T.toSimpleGraph.Adj u z ∧ T.ReachableWithin r z w

theorem reachableWithin_refl {V : Type*} (T : RootedTree V) :
    ∀ r u, T.ReachableWithin r u u
  | 0, _ => rfl
  | r + 1, u => Or.inl (T.reachableWithin_refl r u)

end RootedTree

/-- A **synchronous neighbor-only message-passing protocol** on a rooted tree `T`: each node
initializes its state from its local input, and in each synchronous round sends a message to each
adjacent neighbor in `T.toSimpleGraph` and updates its state from its previous state and received
neighbor messages. -/
structure SyncTreeProtocol {V : Type*} (T : RootedTree V) (In State Msg Out : Type*) where
  /-- Initial local state at node `u` from its local input. -/
  init : V → In → State
  /-- Message sent by node `u` to neighbor `v` given `u`'s current state. -/
  send : V → V → State → Msg
  /-- Next state at node `u` from its current state and the map of messages received from adjacent
  neighbors (`none` for non-neighbors). -/
  update : V → State → (V → Option Msg) → State
  /-- Local output extracted at node `u` from its final state. -/
  output : V → State → Out

namespace SyncTreeProtocol

variable {V In State Msg Out : Type*} {T : RootedTree V}

/-- State of every node after `r` synchronous communication rounds on local input profile `inp`. -/
@[expose] noncomputable def runState (P : SyncTreeProtocol T In State Msg Out) (inp : V → In) :
    ℕ → V → State
  | 0, u => P.init u (inp u)
  | r + 1, u =>
    letI := Classical.propDecidable
    let prev := P.runState inp r
    P.update u (prev u) fun v =>
      if T.toSimpleGraph.Adj u v then some (P.send v u (prev v)) else none

/-- Round-`0` state of `runState`: every node `u` holds its initial state `P.init u (inp u)`. -/
@[simp] theorem runState_zero (P : SyncTreeProtocol T In State Msg Out) (inp : V → In) (u : V) :
    P.runState inp 0 u = P.init u (inp u) :=
  rfl

/-- Successor round of `runState`: node `u` updates from `P.runState inp r` using neighbor
messages along `T.toSimpleGraph.Adj u`. -/
theorem runState_succ (P : SyncTreeProtocol T In State Msg Out) (inp : V → In) (r : ℕ)
    (u : V) :
    P.runState inp (r + 1) u =
      letI := Classical.propDecidable
      let prev := P.runState inp r
      P.update u (prev u) fun v =>
        if T.toSimpleGraph.Adj u v then some (P.send v u (prev v)) else none :=
  rfl

/-- Local output of node `u` after `r` synchronous rounds on local input profile `inp`. -/
@[expose] noncomputable def runOutput (P : SyncTreeProtocol T In State Msg Out) (inp : V → In)
    (r : ℕ) (u : V) : Out :=
  P.output u (P.runState inp r u)

/-- Round-`0` output of `runOutput`: `P.output u (P.init u (inp u))`. -/
@[simp] theorem runOutput_zero (P : SyncTreeProtocol T In State Msg Out) (inp : V → In) (u : V) :
    P.runOutput inp 0 u = P.output u (P.init u (inp u)) :=
  rfl

/-- **Light-cone locality**: after `r` synchronous rounds, node `u`'s state depends only on local
inputs at vertices within graph distance `r` of `u`. -/
theorem runState_eq_of_eq_on_ball (P : SyncTreeProtocol T In State Msg Out)
    {inp₁ inp₂ : V → In} :
    ∀ (r : ℕ) (u : V),
      (∀ w, T.ReachableWithin r u w → inp₁ w = inp₂ w) →
      P.runState inp₁ r u = P.runState inp₂ r u
  | 0, u, h => by
    change P.init u (inp₁ u) = P.init u (inp₂ u)
    rw [h u rfl]
  | r + 1, u, h => by
    classical
    unfold runState
    dsimp only
    have hu : P.runState inp₁ r u = P.runState inp₂ r u :=
      P.runState_eq_of_eq_on_ball r u fun w hw => h w (Or.inl hw)
    have hnb : (fun v => if T.toSimpleGraph.Adj u v then some (P.send v u (P.runState inp₁ r v))
        else none) =
      (fun v => if T.toSimpleGraph.Adj u v then some (P.send v u (P.runState inp₂ r v))
        else none) := by
      funext v
      split_ifs with hadj
      · have hv : P.runState inp₁ r v = P.runState inp₂ r v :=
          P.runState_eq_of_eq_on_ball r v fun w hw => h w (Or.inr ⟨v, hadj, hw⟩)
        rw [hv]
      · rfl
    rw [hu, hnb]

theorem runOutput_eq_of_eq_on_ball (P : SyncTreeProtocol T In State Msg Out)
    {inp₁ inp₂ : V → In} {r : ℕ} {u : V}
    (h : ∀ w, T.ReachableWithin r u w → inp₁ w = inp₂ w) :
    P.runOutput inp₁ r u = P.runOutput inp₂ r u :=
  congrArg (P.output u) (P.runState_eq_of_eq_on_ball r u h)

end SyncTreeProtocol

/-- Vertices of the two-branch rooted tree of depth `d + 1` (hop upper bound `2 d` for `d ≥ 1`):
`root`, `trunk` (child of `root`, link cost `1`), and two zero-cost branches `branch false k` and
`branch true k` of length `d` hanging off `trunk`. -/
inductive VBranchNode (d : ℕ)
  | root
  | trunk
  | branch (side : Bool) (step : Fin d)
  deriving DecidableEq

instance instFintypeVBranchNode (d : ℕ) : Fintype (VBranchNode d) :=
  Fintype.ofEquiv (Option (Option (Bool × Fin d)))
    { toFun
        | none => .root
        | some none => .trunk
        | some (some (side, step)) => .branch side step
      invFun
        | .root => none
        | .trunk => some none
        | .branch side step => some (some (side, step))
      left_inv := fun x => by rcases x with _ | _ | ⟨_, _⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Parent pointer for `vBranchTree d`. -/
@[expose] def vBranchParent {d : ℕ} : VBranchNode d → VBranchNode d
  | .root => .root
  | .trunk => .root
  | .branch side step =>
    if h : step.val = 0 then .trunk
    else .branch side ⟨step.val - 1, by omega⟩

/-- Iterating `vBranchParent` `k + 1` times from `branch side k` reaches `trunk`. -/
theorem vBranchParent_iter_branch {d : ℕ} (side : Bool) :
    ∀ (k : ℕ) (hk : k < d), vBranchParent^[k + 1] (VBranchNode.branch side ⟨k, hk⟩) = .trunk
  | 0, hk => by simp [vBranchParent]
  | k + 1, hk => by
    rw [Function.iterate_succ_apply]
    have hstep : vBranchParent (VBranchNode.branch side ⟨k + 1, hk⟩) =
        VBranchNode.branch side ⟨k, by omega⟩ := by
      simp [vBranchParent]
    rw [hstep]
    exact vBranchParent_iter_branch side k (by omega)

/-- Rooted two-branch tree `vBranchTree d` with hop upper bound `2 d` for `d ≥ 1`
(`vBranchTree_reachableWithin_two_mul`) and opposite-leaf distance `≥ 2 d`
(`vBranchTree_not_reachableWithin_leaves`, when `d ≥ 1`). -/
@[expose] def vBranchTree (d : ℕ) : RootedTree (VBranchNode d) where
  root := .root
  parent := vBranchParent
  parent_root := rfl
  reaches_root
    | .root => ⟨0, rfl⟩
    | .trunk => ⟨1, rfl⟩
    | .branch side ⟨k, hk⟩ => ⟨k + 2, by
        rw [show k + 2 = 1 + (k + 1) by omega, Function.iterate_add_apply,
          vBranchParent_iter_branch side k hk]
        rfl⟩

/-- Signed branch coordinate (`-d, …, -1` on the `false` branch, `0` at `root`/`trunk`, and
`+1, …, +d` on the `true` branch), changing by at most `1` across every tree edge. -/
private def vBranchCoord {d : ℕ} : VBranchNode d → ℤ
  | .root => 0
  | .trunk => 0
  | .branch false step => -((step.val : ℤ) + 1)
  | .branch true step => (step.val : ℤ) + 1

private theorem abs_vBranchCoord_sub_le_one {d : ℕ} {u v : VBranchNode d}
    (h : (vBranchTree d).toSimpleGraph.Adj u v) :
    |vBranchCoord u - vBranchCoord v| ≤ 1 := by
  have hpar : ∀ w : VBranchNode d, |vBranchCoord w - vBranchCoord (vBranchParent w)| ≤ 1 := by
    intro w
    cases w with
    | root => simp [vBranchParent, vBranchCoord]
    | trunk => simp [vBranchParent, vBranchCoord]
    | branch side step =>
      cases side <;> dsimp [vBranchParent] <;> split_ifs with h0
      · simp [vBranchCoord, h0]
      · have hpos : 0 < step.val := Nat.pos_of_ne_zero h0
        have hcast : ((step.val - 1 : ℕ) : ℤ) = (step.val : ℤ) - 1 := by omega
        simp only [vBranchCoord, hcast]
        rw [show -((step.val : ℤ) + 1) - -((step.val : ℤ) - 1 + 1) = -1 by ring]
        norm_num
      · simp [vBranchCoord, h0]
      · have hpos : 0 < step.val := Nat.pos_of_ne_zero h0
        have hcast : ((step.val - 1 : ℕ) : ℤ) = (step.val : ℤ) - 1 := by omega
        simp only [vBranchCoord, hcast]
        rw [show ((step.val : ℤ) + 1) - ((step.val : ℤ) - 1 + 1) = 1 by ring]
        norm_num
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hpar u
  · rw [abs_sub_comm]; exact hpar v

private theorem abs_vBranchCoord_sub_le_of_reachableWithin {d : ℕ} :
    ∀ (r : ℕ) {u v : VBranchNode d}, (vBranchTree d).ReachableWithin r u v →
      |vBranchCoord u - vBranchCoord v| ≤ (r : ℤ)
  | 0, u, v, h => by rw [h]; simp
  | r + 1, u, v, h => by
    rcases h with h | ⟨z, hadj, hz⟩
    · exact (abs_vBranchCoord_sub_le_of_reachableWithin r h).trans (by omega)
    · have h1 := abs_vBranchCoord_sub_le_one hadj
      have h2 := abs_vBranchCoord_sub_le_of_reachableWithin r hz
      have htri := abs_sub_le (vBranchCoord u) (vBranchCoord z) (vBranchCoord v)
      omega

/-- Every pair of vertices in `vBranchTree d` (`1 ≤ d`) is reachable within `2 d` hops
(a `≤ 2 d` hop upper bound, matched between the two opposite leaves by
`vBranchTree_not_reachableWithin_leaves`). -/
theorem vBranchTree_reachableWithin_two_mul {d : ℕ} (hd : 1 ≤ d) (u v : VBranchNode d) :
    (vBranchTree d).ReachableWithin (2 * d) u v := by
  have hmono : ∀ {a b : ℕ} {x y : VBranchNode d}, a ≤ b →
      (vBranchTree d).ReachableWithin a x y → (vBranchTree d).ReachableWithin b x y := by
    intro a b x y hab h
    induction b, hab using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact Or.inl ih
  have hsymm : ∀ {r : ℕ} {x y : VBranchNode d},
      (vBranchTree d).ReachableWithin r x y → (vBranchTree d).ReachableWithin r y x := by
    intro r
    induction r with
    | zero => intro x y h; exact h.symm
    | succ r ih =>
      intro x y h
      rcases h with h | ⟨z, hxz, hzy⟩
      · exact Or.inl (ih h)
      · have hstep : ∀ {k : ℕ} {p q w : VBranchNode d},
            (vBranchTree d).ReachableWithin k p q → (vBranchTree d).toSimpleGraph.Adj q w →
            (vBranchTree d).ReachableWithin (k + 1) p w := by
          intro k
          induction k with
          | zero =>
            intro p q w hpq hqw
            rw [hpq]
            exact Or.inr ⟨w, hqw, rfl⟩
          | succ k ihk =>
            intro p q w hpq hqw
            rcases hpq with hpq | ⟨m, hpm, hmq⟩
            · exact Or.inl (ihk hpq hqw)
            · exact Or.inr ⟨m, hpm, ihk hmq hqw⟩
        exact hstep (ih hzy) hxz.symm
  have htrans : ∀ {a b : ℕ} {x y z : VBranchNode d},
      (vBranchTree d).ReachableWithin a x y → (vBranchTree d).ReachableWithin b y z →
      (vBranchTree d).ReachableWithin (a + b) x z := by
    intro a
    induction a with
    | zero => intro b x y z hxy hyz; rw [hxy]; simpa using hyz
    | succ a iha =>
      intro b x y z hxy hyz
      rcases hxy with hxy | ⟨w, hxw, hwy⟩
      · exact hmono (by omega) (iha hxy hyz)
      · rw [Nat.succ_add]
        exact Or.inr ⟨w, hxw, iha hwy hyz⟩
  have hto_trunk : ∀ x : VBranchNode d, (vBranchTree d).ReachableWithin d x .trunk := by
    intro x
    cases x with
    | root =>
      refine hmono hd (Or.inr ⟨.trunk, Or.inr ⟨(fun h => by cases h), rfl⟩, rfl⟩)
    | trunk => exact (vBranchTree d).reachableWithin_refl d .trunk
    | branch side step =>
      have hbr : ∀ (k : ℕ) (hk : k < d),
          (vBranchTree d).ReachableWithin (k + 1) (VBranchNode.branch side ⟨k, hk⟩) .trunk := by
        intro k
        induction k with
        | zero =>
          intro hk
          exact Or.inr ⟨.trunk,
            Or.inl ⟨(fun h => by cases h), by simp [vBranchTree, vBranchParent]⟩, rfl⟩
        | succ k ihk =>
          intro hk
          refine Or.inr ⟨VBranchNode.branch side ⟨k, by omega⟩,
            Or.inl ⟨(fun h => by cases h), by simp [vBranchTree, vBranchParent]⟩, ihk (by omega)⟩
      exact hmono (by omega) (hbr step.val step.isLt)
  have h1 := hto_trunk u
  have h2 := hsymm (hto_trunk v)
  simpa only [two_mul] using htrans h1 h2

/-- The two opposite leaves of `vBranchTree d` are not reachable within fewer than `2 * d` hops,
matching the `2 * d` hop upper bound of `vBranchTree_reachableWithin_two_mul`. -/
theorem vBranchTree_not_reachableWithin_leaves {d r : ℕ} (hr : r < 2 * d) :
    ¬ (vBranchTree d).ReachableWithin r
      (.branch false ⟨d - 1, by omega⟩) (.branch true ⟨d - 1, by omega⟩) := by
  intro hreach
  have hd : 1 ≤ d := by omega
  have hcoord := abs_vBranchCoord_sub_le_of_reachableWithin r hreach
  have hL :
      vBranchCoord (VBranchNode.branch (d := d) false ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) =
        -(d : ℤ) := by
    simp only [vBranchCoord]
    omega
  have hR :
      vBranchCoord (VBranchNode.branch (d := d) true ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) =
        (d : ℤ) := by
    simp only [vBranchCoord]
    omega
  rw [hL, hR] at hcoord
  have : |-(d : ℤ) - (d : ℤ)| = 2 * (d : ℤ) := by
    rw [show -(d : ℤ) - (d : ℤ) = -(2 * (d : ℤ)) by ring, abs_neg, abs_of_nonneg (by omega)]
  omega

/-- Two-branch multicast instance `vBranchMulticast d hd` (hop diameter `2 d` via
`vBranchTree_reachableWithin_two_mul` and `vBranchTree_not_reachableWithin_leaves`): trunk link
`(root, trunk)` has cost `1`, all `2 d` branch links have cost `0`, receiver `false` sits at the
end of the `false` branch, and receiver `true` sits at the end of the `true` branch. -/
@[expose] def vBranchMulticast (d : ℕ) (hd : 1 ≤ d) : MulticastInstance (VBranchNode d) Bool where
  tree := vBranchTree d
  edgeCost
    | .trunk => 1
    | _ => 0
  edgeCost_root := rfl
  edgeCost_nonneg v := by cases v <;> norm_num
  loc
    | false => .branch false ⟨d - 1, by omega⟩
    | true => .branch true ⟨d - 1, by omega⟩

/-- Total tree cost of any subset `R : Finset Bool` in `vBranchMulticast d hd`: `1` iff `R` is
nonempty. -/
theorem vBranchMulticast_cost (d : ℕ) (hd : 1 ≤ d) (R : Finset Bool) :
    (vBranchMulticast d hd).toCostSharingGame.cost R = if R.Nonempty then 1 else 0 := by
  rw [MulticastInstance.toCostSharingGame_cost_eq_sum]
  rw [Finset.sum_eq_single VBranchNode.trunk
    (fun v _ hv => by cases v <;> simp_all [vBranchMulticast])
    (fun h => absurd (Finset.mem_univ _) h)]
  have hanc : ∀ j : Bool,
      (vBranchMulticast d hd).tree.IsAncestor .trunk ((vBranchMulticast d hd).loc j) := fun j => by
    cases j
    · exact ⟨(d - 1) + 1, vBranchParent_iter_branch false (d - 1) (by omega)⟩
    · exact ⟨(d - 1) + 1, vBranchParent_iter_branch true (d - 1) (by omega)⟩
  have hiff : (∃ j ∈ R, (vBranchMulticast d hd).tree.IsAncestor .trunk
      ((vBranchMulticast d hd).loc j)) ↔ R.Nonempty :=
    ⟨fun ⟨j, hj, _⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, hj, hanc j⟩⟩
  simp only [hiff]
  rfl

/-- **Theorem 14.2 (`Ω(diam(T))` synchronous round lower bound for `MC`)**
([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007], p. 370): on the
two-branch tree `vBranchMulticast d hd` (whose opposite leaves require `2 d` hops by
`vBranchTree_not_reachableWithin_leaves`), any synchronous neighbor-only message-passing protocol
that correctly outputs at each node the `MC` service bit of any resident receiver requires at least
`2 d` rounds. -/
theorem mc_syncRounds_ge_diam {d : ℕ} (hd : 1 ≤ d) {State Msg : Type*}
    (P : SyncTreeProtocol (vBranchTree d) ℝ State Msg Bool) {r : ℕ}
    (hcorrect : ∀ (b : Bool → ℝ),
      let inp : VBranchNode d → ℝ := fun v =>
        if v = (vBranchMulticast d hd).loc false then b false
        else if v = (vBranchMulticast d hd).loc true then b true else 0
      P.runOutput inp r ((vBranchMulticast d hd).loc false) =
        decide (false ∈ (vBranchMulticast d hd).mcMechanism.serviced b)) :
    2 * d ≤ r := by
  by_contra hlt
  let uL := (vBranchMulticast d hd).loc false
  let uR := (vBranchMulticast d hd).loc true
  let b₀ : Bool → ℝ := fun j => if j = false then 1 / 2 else 0
  let b₁ : Bool → ℝ := fun j => if j = false then 1 / 2 else 1
  let inp₀ : VBranchNode d → ℝ := fun v =>
    if v = uL then b₀ false else if v = uR then b₀ true else 0
  let inp₁ : VBranchNode d → ℝ := fun v =>
    if v = uL then b₁ false else if v = uR then b₁ true else 0
  have hnot_reach : ¬ (vBranchTree d).ReachableWithin r uL uR :=
    vBranchTree_not_reachableWithin_leaves (by omega)
  have heq_ball : ∀ w, (vBranchTree d).ReachableWithin r uL w → inp₀ w = inp₁ w := by
    intro w hw
    have hwR : w ≠ uR := fun h => hnot_reach (h ▸ hw)
    simp [inp₀, inp₁, hwR, b₀, b₁]
  have hout_eq : P.runOutput inp₀ r uL = P.runOutput inp₁ r uL :=
    P.runOutput_eq_of_eq_on_ball heq_ball
  rw [hcorrect b₀, hcorrect b₁] at hout_eq
  obtain ⟨_, h0_not, h1_mem⟩ := bool_unitCost_mc_flip (vBranchMulticast d hd)
    (vBranchMulticast_cost d hd) false
  rw [decide_eq_false h0_not, decide_eq_true h1_mem] at hout_eq
  exact Bool.noConfusion hout_eq

end MarginalCostLowerBounds

end Cslib.GameTheory
