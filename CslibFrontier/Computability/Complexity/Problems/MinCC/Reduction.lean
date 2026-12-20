/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Computability.Complexity.Problems.MinCC.EdgeGadget
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.GetD

/-!
# Combinatorial reduction from Vertex Cover to deterministic communication complexity

Given a simple undirected graph on `n` vertices with `m` distinct edges `E : List (ℕ × ℕ)`
(each `e = (u, v)` with `u < v < n` and no duplicate edges) and a vertex-cover budget `k ≤ n`,
we construct a Boolean matrix `reducedMatrix n E k` of dimensions
`reducedRows n E.length k × reducedCols n E.length k` and threshold
`reducedDepth n E.length = Nat.clog 2 (n + 4 * E.length + 1) + 2` such that:

* `reducedMatrix n E k` has deterministic communication complexity at most `reducedDepth n E.length`
  if and only if `(n, E)` has a vertex cover of size at most `k`
  (`ecomplexityFun_reducedMatrix_le_iff`).

This module establishes the combinatorial reduction step toward `NP`-hardness of `MinCC`. The
polynomial-time reduction on the encoded problem is
`CslibFrontier.Computability.Complexity.Problems.MinCC.Hardness`.

The matrix is the block-diagonal sum `diag(f_G, T_r, I_s)` of three blocks:

1. `f_G` (after [JiangRavikumar1993] and [HiraharaIlangoLoff2025]): two rows `(v, 0), (v, 1)` and
   one column `v` per vertex, plus four core rows and five columns per edge using
   `Cslib.Complexity.MinCC.edgeCoreEntry`, `edgeUEntry`, and `edgeVEntry`.
2. `T_r` with `r = 2 ^ (d - 2) - k`: an `(r + 1) × (r + 1)` matrix with `1`s on the diagonal of
   its first `r` rows and all `1`s on its bottom row `z*`. Its `r + 1` diagonal entries form a
   fooling set, while peeling off its top `r` rows leaves a single weight-`1` Bob block.
3. `I_s` with `s = 2 ^ (d - 2) - (n + 4 * m + 1)`: an `s × s` identity matrix.

For the lower bound, collapsing nodes whose two children are both `output true`
(`collapseTrue`) shows that every protocol computing a non-constantly-`true` Boolean function `f`
has at most `2 ^ (p.depth - 1)` `true`-leaves (`trueLeafCount_le_two_pow_pred`), which form a
`1`-partition of `f`. For the upper bound, a vertex cover of size `k` places its `k` cover rows
and the `r` top rows of `T_r` (`2 ^ (d - 2)` rows total) into Alice's `false` branch, and packs
the remaining `n + 1 + s` weight-`1` column blocks and `m` weight-`4` edge blocks (total weight
`2 ^ (d - 2)`) into Alice's `true` branch.

## Main definitions

* `Cslib.Complexity.MinCC.reducedDepth`, `Cslib.Complexity.MinCC.reducedHalf`,
  `Cslib.Complexity.MinCC.reducedR`, `Cslib.Complexity.MinCC.reducedS`,
  `Cslib.Complexity.MinCC.reducedRows`, `Cslib.Complexity.MinCC.reducedCols`: parameters and
  dimensions of the reduced matrix.
* `Cslib.Complexity.MinCC.reducedEntry`, `Cslib.Complexity.MinCC.reducedMatrix`: the block-diagonal
  matrix `diag(f_G, T_r, I_s)`.
* `Cslib.Complexity.MinCC.ValidEdgeList`: normalized duplicate-free simple edge list on `Fin n`.

## Main results

* `Cslib.Complexity.MinCC.exists_trueCover_le_two_pow_pred`: a non-constantly-`true` function with
  a depth-`d` protocol admits a monochromatic `1`-cover of size at most `2 ^ (d - 1)`.
* `Cslib.Complexity.MinCC.ecomplexityFun_reducedMatrix_le_of_cover`: completeness of the reduction.
* `Cslib.Complexity.MinCC.exists_cover_of_ecomplexityFun_reducedMatrix_le`: soundness of the
  reduction.
* `Cslib.Complexity.MinCC.ecomplexityFun_reducedMatrix_le_iff`: exact equivalence between vertex
  covers of size at most `k` and deterministic communication complexity at most `reducedDepth`.

## References

* [S. Hirahara, R. Ilango, B. Loff, *Communication Complexity is NP-hard*][HiraharaIlangoLoff2025]
* [T. Jiang, B. Ravikumar, *Minimal NFA Problems are Hard*][JiangRavikumar1993]
-/

public section

namespace Cslib.Complexity.MinCC

open Cslib.Communication

/-! ### Collapsing `true` subtrees and bounding `1`-leaves -/

/-- Collapse any internal node whose two collapsed children are both `output true` into
`output true`. -/
private def collapseTrue {X Y : Type*} : Protocol X Y Bool → Protocol X Y Bool
  | .output b => .output b
  | .alice s p₀ p₁ =>
    match collapseTrue p₀, collapseTrue p₁ with
    | .output true, .output true => .output true
    | q₀, q₁ => .alice s q₀ q₁
  | .bob s p₀ p₁ =>
    match collapseTrue p₀, collapseTrue p₁ with
    | .output true, .output true => .output true
    | q₀, q₁ => .bob s q₀ q₁

/-- Whether a protocol has no internal node whose two children are both `output true`. -/
private def NoDoubleTrue {X Y : Type*} : Protocol X Y Bool → Prop
  | .output _ => True
  | .alice _ p₀ p₁ | .bob _ p₀ p₁ =>
    ¬(p₀ = .output true ∧ p₁ = .output true) ∧ NoDoubleTrue p₀ ∧ NoDoubleTrue p₁

/-- Number of leaves labelled `true`. -/
private def trueLeafCount {X Y : Type*} : Protocol X Y Bool → ℕ
  | .output true => 1
  | .output false => 0
  | .alice _ p₀ p₁ | .bob _ p₀ p₁ => trueLeafCount p₀ + trueLeafCount p₁

private theorem run_collapseTrue {X Y : Type*} (p : Protocol X Y Bool) :
    (collapseTrue p).run = p.run := by
  induction p with
  | output b => rfl
  | alice s p₀ p₁ ih₀ ih₁ | bob s p₀ p₁ ih₀ ih₁ =>
    funext x y
    dsimp only [collapseTrue]
    split
    · rename_i h₀ h₁
      simp only [Protocol.run_output, Protocol.run_alice, Protocol.run_bob, ← ih₀, ← ih₁, h₀, h₁,
        Bool.cond_self]
    · simp only [Protocol.run_alice, Protocol.run_bob, ih₀, ih₁]

private theorem depth_collapseTrue_le {X Y : Type*} (p : Protocol X Y Bool) :
    (collapseTrue p).depth ≤ p.depth := by
  induction p with
  | output b => exact le_rfl
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    dsimp only [collapseTrue]
    split
    · exact Nat.zero_le _
    · simp only [Protocol.depth_alice, Protocol.depth_bob]
      omega

private theorem noDoubleTrue_collapseTrue {X Y : Type*} (p : Protocol X Y Bool) :
    NoDoubleTrue (collapseTrue p) := by
  induction p with
  | output b => trivial
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    dsimp only [collapseTrue]
    split
    · trivial
    · rename_i h
      exact ⟨fun ⟨h0, h1⟩ => h h0 h1, ih₀, ih₁⟩

/-- A `NoDoubleTrue` protocol has at most `2 ^ (depth - 1)` `true`-leaves. -/
private theorem trueLeafCount_le_two_pow_pred {X Y : Type*} {p : Protocol X Y Bool}
    (hnd : NoDoubleTrue p) : trueLeafCount p ≤ 2 ^ (p.depth - 1) := by
  induction p with
  | output b => cases b <;> simp [trueLeafCount]
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    obtain ⟨hnot, hnd₀, hnd₁⟩ := hnd
    simp only [trueLeafCount, Protocol.depth_alice, Protocol.depth_bob, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos (max p₀.depth p₁.depth) with hmax | hmax
    · rcases p₀ with b₀ | _ | _ <;> rcases p₁ with b₁ | _ | _
      · cases b₀ <;> cases b₁ <;> simp_all [trueLeafCount]
      all_goals simp [Protocol.depth_alice, Protocol.depth_bob] at hmax
    · have h0 := (ih₀ hnd₀).trans (Nat.pow_le_pow_right (by omega)
        (Nat.sub_le_sub_right (le_max_left p₀.depth p₁.depth) 1))
      have h1 := (ih₁ hnd₁).trans (Nat.pow_le_pow_right (by omega)
        (Nat.sub_le_sub_right (le_max_right p₀.depth p₁.depth) 1))
      have h2 : 2 ^ (max p₀.depth p₁.depth - 1) * 2 = 2 ^ max p₀.depth p₁.depth := by
        rw [← pow_succ, Nat.sub_add_cancel hmax]
      omega

private theorem card_filter_leafOutput_true {X Y : Type*} (p : Protocol X Y Bool) :
    (Finset.univ.filter fun i : Fin p.leafCount => p.leafOutput i = true).card =
      trueLeafCount p := by
  induction p with
  | output b =>
    cases b
    · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ => by simp)
    · rw [Finset.filter_true_of_mem fun _ _ => Protocol.leafOutput_output true _,
        Finset.card_univ, Fintype.card_fin]
      rfl
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    simp only [trueLeafCount, ← ih₀, ← ih₁]
    let S₀ := Finset.univ.filter fun i : Fin p₀.leafCount => p₀.leafOutput i = true
    let S₁ := Finset.univ.filter fun i : Fin p₁.leafCount => p₁.leafOutput i = true
    change (Finset.univ.filter fun i : Fin (p₀.leafCount + p₁.leafCount) =>
      Fin.append p₀.leafOutput p₁.leafOutput i = true).card = S₀.card + S₁.card
    rw [← Finset.card_image_of_injective S₀ (Fin.castAdd_injective _ _),
      ← Finset.card_image_of_injective S₁ (Fin.natAdd_injective _ _),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ h₀ h₁ => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h₀
        obtain ⟨_, _, hb⟩ := Finset.mem_image.1 h₁
        have := congrArg Fin.val hb
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega)]
    congr 1
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.append_left, Fin.append_right, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    · exact ⟨fun h => Or.inl ⟨a, h, rfl⟩, fun
        | Or.inl ⟨_, h', he⟩ => Fin.ext he ▸ h'
        | Or.inr ⟨_, _, he⟩ => by omega⟩
    · exact ⟨fun h => Or.inr ⟨b, h, rfl⟩, fun
        | Or.inl ⟨_, _, he⟩ => by omega
        | Or.inr ⟨b', h', he⟩ => (Fin.ext (by omega) : b' = b) ▸ h'⟩

/-- **Exact `1`-partition bound from protocol depth.** If `f : X → Y → Bool` is not identically
`true` and has a protocol of depth at most `d`, then `f⁻¹(true)` is covered by at most
`2 ^ (d - 1)` monochromatic `1`-rectangles. -/
theorem exists_trueCover_le_two_pow_pred {X Y : Type*} {f : X → Y → Bool} {d : ℕ}
    (hfalse : ∃ x y, f x y = false) (hp : Protocol.ecomplexityFun f ≤ d) :
    ∃ (N : ℕ) (S : Finset (Fin N)) (A : Fin N → Set X) (B : Fin N → Set Y),
      S.card ≤ 2 ^ (d - 1) ∧
      (∀ t ∈ S, ∀ x ∈ A t, ∀ y ∈ B t, f x y = true) ∧
      (∀ x y, f x y = true → ∃ t ∈ S, x ∈ A t ∧ y ∈ B t) := by
  obtain ⟨p, hprun, hpdepth⟩ := Protocol.ecomplexityFun_le_iff.1 hp
  let q := collapseTrue p
  have hqrun : q.run = f := (run_collapseTrue p).trans hprun
  refine ⟨q.leafCount, Finset.univ.filter (fun i => q.leafOutput i = true), q.leafAlice, q.leafBob,
    ?_, fun i hi x hx y hy => by
      rw [← hqrun, Protocol.run_eq_leafOutput hx hy, (Finset.mem_filter.1 hi).2],
    fun x y hxy => ⟨q.leaf x y, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [← Protocol.run_eq_leafOutput_leaf, hqrun, hxy]⟩,
      Protocol.mem_leafAlice_leaf, Protocol.mem_leafBob_leaf⟩⟩
  rw [card_filter_leafOutput_true q]
  rcases hq : q with b | ⟨_, _, _⟩ | ⟨_, _, _⟩
  · cases b
    · simp [trueLeafCount]
    · obtain ⟨x, y, hxy⟩ := hfalse
      have h1 : true = false := by simpa [hq] using (congrFun (congrFun hqrun x) y).trans hxy
      exact absurd h1.symm Bool.false_ne_true
  all_goals
    exact hq ▸ (trueLeafCount_le_two_pow_pred (noDoubleTrue_collapseTrue p)).trans
      (Nat.pow_le_pow_right (by omega)
        (Nat.sub_le_sub_right ((depth_collapseTrue_le p).trans hpdepth) 1))

/-! ### Packing Bob-side blocks of weights `1` and `4` into a binary protocol tree -/

/-- A column block for Bob: a predicate deciding membership in the block together with a protocol
computing `f` on that block. -/
private structure BobBlock (X Y : Type*) where
  inCol : Y → Bool
  proto : Protocol X Y Bool

/-- Pack `b1` weight-`1` column blocks (each of depth `≤ 1`) and `b4` weight-`4` column blocks
(each of depth `≤ 3`) whose total weight equals `2 ^ (budget - 1)` into a single protocol of depth
at most `budget`. -/
private def bobBlockTree {X Y : Type*} :
    (budget : ℕ) → List (BobBlock X Y) → List (BobBlock X Y) → Protocol X Y Bool
  | 0, _, _ => .output false
  | 1, b1, _ =>
    match b1 with
    | blk :: _ => blk.proto
    | [] => .output false
  | 2, b1, _ =>
    match b1 with
    | blk0 :: blk1 :: _ => .bob blk0.inCol blk1.proto blk0.proto
    | _ => .output false
  | 3, b1, b4 =>
    match b4 with
    | blk :: _ => blk.proto
    | [] =>
      let left1 := b1.take 2
      let right1 := b1.drop 2
      .bob (fun y => left1.any fun b => b.inCol y)
        (bobBlockTree 2 right1 []) (bobBlockTree 2 left1 [])
  | budget + 4, b1, b4 =>
    let half := 2 ^ (budget + 2)
    let take4 := min b4.length (2 ^ budget)
    let take1 := half - 4 * take4
    let left1 := b1.take take1
    let right1 := b1.drop take1
    let left4 := b4.take take4
    let right4 := b4.drop take4
    .bob (fun y => (left1.any fun b => b.inCol y) || (left4.any fun b => b.inCol y))
      (bobBlockTree (budget + 3) right1 right4)
      (bobBlockTree (budget + 3) left1 left4)

/-- Weight-halving arithmetic for splitting `(b1, b4)` of total weight `2 ^ (budget + 3)` into two
halves of weight `2 ^ (budget + 2)`. -/
private theorem bobBlockTree_split_weights {X Y : Type*} (budget : ℕ)
    (b1 b4 : List (BobBlock X Y)) (hsum : b1.length + 4 * b4.length = 2 ^ (budget + 3)) :
    let take4 := min b4.length (2 ^ budget)
    let take1 := 2 ^ (budget + 2) - 4 * take4
    (b1.take take1).length + 4 * (b4.take take4).length = 2 ^ (budget + 2) ∧
    (b1.drop take1).length + 4 * (b4.drop take4).length = 2 ^ (budget + 2) := by
  have hpow : 2 ^ (budget + 3) = 2 * 2 ^ (budget + 2) := by rw [pow_succ']
  have hpow4 : 2 ^ (budget + 2) = 4 * 2 ^ budget := by
    rw [pow_succ', pow_succ']
    omega
  simp only [List.length_take, List.length_drop]
  omega

private theorem depth_bobBlockTree_le {X Y : Type*} :
    ∀ (budget : ℕ) (b1 b4 : List (BobBlock X Y)),
      1 ≤ budget →
      b1.length + 4 * b4.length = 2 ^ (budget - 1) →
      (∀ b ∈ b1, b.proto.depth ≤ 1) →
      (∀ b ∈ b4, b.proto.depth ≤ 3) →
      (bobBlockTree budget b1 b4).depth ≤ budget
  | 0, _, _, hbud, _, _, _ => by omega
  | 1, b1, _, _, hsum, h1, _ => by
    obtain ⟨blk, rfl⟩ := List.length_eq_one_iff.1 (by omega : b1.length = 1)
    simpa [bobBlockTree] using h1 blk List.mem_cons_self
  | 2, b1, _, _, hsum, h1, _ => by
    match b1, (by omega : b1.length = 2) with
    | [blk0, blk1], _ =>
      have := h1 blk0 List.mem_cons_self
      have := h1 blk1 (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [bobBlockTree, Protocol.depth_bob]
      omega
  | 3, b1, b4, _, hsum, h1, h4 => by
    cases b4 with
    | cons blk _ => simpa [bobBlockTree] using h4 blk List.mem_cons_self
    | nil =>
      have hb1 : b1.length = 4 := by simpa using hsum
      have hl := depth_bobBlockTree_le 2 (b1.take 2) [] (by omega) (by simp [hb1])
        (fun b hb => h1 b (List.mem_of_mem_take hb)) (by simp)
      have hr := depth_bobBlockTree_le 2 (b1.drop 2) [] (by omega) (by simp [hb1])
        (fun b hb => h1 b (List.mem_of_mem_drop hb)) (by simp)
      exact Nat.succ_le_succ (Nat.max_le.2 ⟨hr, hl⟩)
  | budget + 4, b1, b4, _, hsum, h1, h4 => by
    obtain ⟨hleft, hright⟩ := bobBlockTree_split_weights budget b1 b4 hsum
    have hl := depth_bobBlockTree_le (budget + 3) _ _ (by omega) hleft
      (fun b hb => h1 b (List.mem_of_mem_take hb)) (fun b hb => h4 b (List.mem_of_mem_take hb))
    have hr := depth_bobBlockTree_le (budget + 3) _ _ (by omega) hright
      (fun b hb => h1 b (List.mem_of_mem_drop hb)) (fun b hb => h4 b (List.mem_of_mem_drop hb))
    simp only [bobBlockTree, Protocol.depth_bob]
    omega

private theorem run_bobBlockTree {X Y : Type*} (f : X → Y → Bool) :
    ∀ (budget : ℕ) (b1 b4 : List (BobBlock X Y)) (x : X) (y : Y),
      1 ≤ budget →
      b1.length + 4 * b4.length = 2 ^ (budget - 1) →
      (∀ b ∈ b1 ++ b4, b.inCol y = true → b.proto.run x y = f x y) →
      (∃ b ∈ b1 ++ b4, b.inCol y = true) →
      (bobBlockTree budget b1 b4).run x y = f x y
  | 0, _, _, _, _, hbud, _, _, _ => by omega
  | 1, b1, b4, x, y, _, hsum, hok, hex => by
    obtain rfl : b4 = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨blk, rfl⟩ := List.length_eq_one_iff.1 (by omega : b1.length = 1)
    obtain ⟨b, hb, hby⟩ := hex
    exact (by simpa using hb : b = blk) ▸ hok b hb hby
  | 2, b1, b4, x, y, _, hsum, hok, hex => by
    obtain rfl : b4 = [] := List.eq_nil_of_length_eq_zero (by omega)
    match b1, (by omega : b1.length = 2) with
    | [blk0, blk1], _ =>
      simp only [bobBlockTree, Protocol.run_bob]
      cases h0 : blk0.inCol y
      · obtain ⟨b, hb, hby⟩ := hex
        rcases (by simpa using hb : b = blk0 ∨ b = blk1) with rfl | rfl
        · exact absurd (h0.symm.trans hby) Bool.false_ne_true
        · exact hok b (by simp) hby
      · exact hok blk0 List.mem_cons_self h0
  | 3, b1, b4, x, y, _, hsum, hok, hex => by
    cases b4 with
    | cons blk rest =>
      simp only [List.length_cons] at hsum
      obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : b1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain ⟨b, hb, hby⟩ := hex
      exact (by simpa using hb : b = blk) ▸ hok b hb hby
    | nil =>
      have hb1 : b1.length = 4 := by simpa using hsum
      simp only [bobBlockTree, Protocol.run_bob]
      cases hany : (b1.take 2).any fun b => b.inCol y
      · obtain ⟨b, hb, hby⟩ := hex
        refine run_bobBlockTree f 2 (b1.drop 2) [] x y (by omega) (by simp [hb1])
          (fun b' hb' => hok b' (by simpa using List.mem_of_mem_drop (by simpa using hb')))
          ⟨b, ?_, hby⟩
        rw [List.append_nil, ← List.take_append_drop 2 b1, List.mem_append] at hb
        simpa using hb.resolve_left fun h =>
          Bool.false_ne_true (hany.symm.trans (List.any_eq_true.2 ⟨b, h, hby⟩))
      · obtain ⟨b, hb, hby⟩ := List.any_eq_true.1 hany
        exact run_bobBlockTree f 2 (b1.take 2) [] x y (by omega) (by simp [hb1])
          (fun b' hb' => hok b' (by simpa using List.mem_of_mem_take (by simpa using hb')))
          ⟨b, by simpa using hb, hby⟩
  | budget + 4, b1, b4, x, y, _, hsum, hok, hex => by
    obtain ⟨hleft, hright⟩ := bobBlockTree_split_weights budget b1 b4 hsum
    set take4 := min b4.length (2 ^ budget)
    set take1 := 2 ^ (budget + 2) - 4 * take4
    simp only [bobBlockTree, Protocol.run_bob]
    cases hany : ((b1.take take1).any fun b => b.inCol y) ||
        ((b4.take take4).any fun b => b.inCol y)
    · obtain ⟨b, hb, hby⟩ := hex
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at hany
      exact run_bobBlockTree f (budget + 3) (b1.drop take1) (b4.drop take4) x y (by omega) hright
        (fun b' hb' => hok b' (List.mem_append.2
          ((List.mem_append.1 hb').imp List.mem_of_mem_drop List.mem_of_mem_drop)))
        ⟨b, List.mem_append.2 ((List.mem_append.1 hb).imp
          (fun h => (List.mem_append.1 (by rwa [List.take_append_drop])).resolve_left
            fun h' => hany.1 b h' hby)
          (fun h => (List.mem_append.1 (by rwa [List.take_append_drop])).resolve_left
            fun h' => hany.2 b h' hby)),
          hby⟩
    · exact run_bobBlockTree f (budget + 3) (b1.take take1) (b4.take take4) x y (by omega) hleft
        (fun b' hb' => hok b' (List.mem_append.2
          ((List.mem_append.1 hb').imp List.mem_of_mem_take List.mem_of_mem_take)))
        ((Bool.or_eq_true_iff.1 hany).elim
          (fun h => (List.any_eq_true.1 h).imp fun _ h' => ⟨List.mem_append_left _ h'.1, h'.2⟩)
          (fun h => (List.any_eq_true.1 h).imp fun _ h' => ⟨List.mem_append_right _ h'.1, h'.2⟩))

/-! ### Alice-side binary tree for `2 ^ t` single-row subproblems -/

/-- Alice identifies her row among `rows` (of length `2 ^ t`), and Bob announces the matrix entry
for that row. -/
private def aliceRowTree {X Y : Type*} [DecidableEq X] (f : X → Y → Bool) :
    (t : ℕ) → List X → Protocol X Y Bool
  | 0, rows =>
    match rows with
    | x0 :: _ => .bob (fun y => f x0 y) (.output false) (.output true)
    | [] => .output false
  | t + 1, rows =>
    let left := rows.take (2 ^ t)
    let right := rows.drop (2 ^ t)
    .alice (fun x => decide (x ∈ left))
      (aliceRowTree f t right)
      (aliceRowTree f t left)

private theorem depth_aliceRowTree_le {X Y : Type*} [DecidableEq X] (f : X → Y → Bool) :
    ∀ (t : ℕ) (rows : List X), (aliceRowTree f t rows).depth ≤ t + 1
  | 0, rows => by cases rows <;> simp [aliceRowTree]
  | t + 1, rows => by
    have := depth_aliceRowTree_le f t (rows.take (2 ^ t))
    have := depth_aliceRowTree_le f t (rows.drop (2 ^ t))
    simp only [aliceRowTree, Protocol.depth_alice]
    omega

private theorem run_aliceRowTree {X Y : Type*} [DecidableEq X] (f : X → Y → Bool) :
    ∀ (t : ℕ) (rows : List X) (x : X) (y : Y),
      rows.length = 2 ^ t → x ∈ rows →
      (aliceRowTree f t rows).run x y = f x y
  | 0, rows, x, y, hlen, hx => by
    match rows, hlen with
    | [x0], _ =>
      obtain rfl : x = x0 := by simpa using hx
      simp only [aliceRowTree, Protocol.run_bob, Protocol.run_output]
      cases f x y <;> rfl
  | t + 1, rows, x, y, hlen, hx => by
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ', two_mul]
    simp only [aliceRowTree, Protocol.run_alice]
    by_cases hmem : x ∈ rows.take (2 ^ t)
    · simp only [decide_eq_true hmem, Bool.cond_true]
      exact run_aliceRowTree f t _ x y (List.length_take_of_le (by omega)) hmem
    · simp only [decide_eq_false hmem, Bool.cond_false]
      rw [← List.take_append_drop (2 ^ t) rows, List.mem_append] at hx
      exact run_aliceRowTree f t _ x y (by rw [List.length_drop]; omega) (hx.resolve_left hmem)

/-! ### The block-diagonal matrix `diag(f_G, T_r, I_s)` -/

/-- Target communication depth `d = ⌈log₂ (n + 4 m + 1)⌉ + 2` for a graph with `n` vertices and
`m` edges. -/
@[expose] def reducedDepth (n m : ℕ) : ℕ :=
  Nat.clog 2 (n + 4 * m + 1) + 2

/-- Half-capacity `2 ^ (d - 2) = 2 ^ ⌈log₂ (n + 4 m + 1)⌉`. -/
@[expose] def reducedHalf (n m : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (n + 4 * m + 1)

/-- Parameter `r = 2 ^ (d - 2) - k` of the `T_r` padding block. -/
@[expose] def reducedR (n m k : ℕ) : ℕ :=
  reducedHalf n m - k

/-- Parameter `s = 2 ^ (d - 2) - (n + 4 m + 1)` of the `I_s` padding block. -/
@[expose] def reducedS (n m : ℕ) : ℕ :=
  reducedHalf n m - (n + 4 * m + 1)

/-- Number of rows of the reduced communication matrix. -/
@[expose] def reducedRows (n m k : ℕ) : ℕ :=
  2 * n + 4 * m + (reducedR n m k + 1) + reducedS n m

/-- Number of columns of the reduced communication matrix. -/
@[expose] def reducedCols (n m k : ℕ) : ℕ :=
  n + 5 * m + (reducedR n m k + 1) + reducedS n m

/-- The Boolean entry `(x, y)` of the block-diagonal matrix `diag(f_G, T_r, I_s)` for vertex count
`n`, edge list `E`, and cover target `k`. -/
@[expose] def reducedEntry (n : ℕ) (E : List (ℕ × ℕ)) (k x y : ℕ) : Bool :=
  let m := E.length
  let r := reducedR n m k
  let s := reducedS n m
  let trR := 2 * n + 4 * m
  let trC := n + 5 * m
  if x < trR ∧ y < trC then
    if x < 2 * n then
      let v := x / 2
      if y < n then decide (y = v)
      else if x % 2 = 1 then false
      else
        let ei := (y - n) / 5
        let cj := (y - n) % 5
        let e := E.getD ei (0, 0)
        if v = e.1 then edgeUEntry ⟨cj, Nat.mod_lt _ (by omega)⟩
        else if v = e.2 then edgeVEntry ⟨cj, Nat.mod_lt _ (by omega)⟩
        else false
    else if y < n then false
    else
      let ex := (x - 2 * n) / 4
      let rx := (x - 2 * n) % 4
      let ey := (y - n) / 5
      let cy := (y - n) % 5
      if ex = ey then edgeCoreEntry ⟨rx, Nat.mod_lt _ (by omega)⟩ ⟨cy, Nat.mod_lt _ (by omega)⟩
      else false
  else if trR ≤ x ∧ x < trR + r + 1 ∧ trC ≤ y ∧ y < trC + r + 1 then
    let dx := x - trR
    let dy := y - trC
    decide (dx = r ∨ dx = dy)
  else if trR + r + 1 ≤ x ∧ x < trR + r + 1 + s ∧ trC + r + 1 ≤ y ∧ y < trC + r + 1 + s then
    decide (x - (trR + r + 1) = y - (trC + r + 1))
  else false

/-- The reduced communication matrix as a function `Fin R → Fin C → Bool`. -/
@[expose] def reducedMatrix (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    Fin (reducedRows n E.length k) → Fin (reducedCols n E.length k) → Bool :=
  fun x y => reducedEntry n E k x.val y.val

/-- Validity of a normalized simple undirected edge list on `Fin n`: every listed edge `(u, v)`
has `u < v < n` and no edge is repeated. -/
@[expose] def ValidEdgeList (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n

private theorem le_reducedHalf (n m : ℕ) : n + 4 * m + 1 ≤ reducedHalf n m :=
  Nat.le_pow_clog Nat.one_lt_two _

private theorem reducedS_add (n m : ℕ) :
    n + 4 * m + 1 + reducedS n m = reducedHalf n m := by
  have := le_reducedHalf n m
  unfold reducedS
  omega

private theorem reducedR_add (n m k : ℕ) (hk : k ≤ n) :
    k + reducedR n m k = reducedHalf n m := by
  have := le_reducedHalf n m
  unfold reducedR
  omega

private theorem reducedHalf_two_mul (n m : ℕ) :
    2 * reducedHalf n m = 2 ^ (reducedDepth n m - 1) := by
  rw [reducedHalf, reducedDepth, show Nat.clog 2 (n + 4 * m + 1) + 2 - 1 =
    Nat.clog 2 (n + 4 * m + 1) + 1 by omega, pow_succ']

/-! ### Clean entry-evaluation lemmas for `reducedEntry` -/

private theorem reducedEntry_vcol {n : ℕ} {E : List (ℕ × ℕ)} {k x v : ℕ} (hv : v < n) :
    reducedEntry n E k x v = decide (x = 2 * v ∨ x = 2 * v + 1) := by
  dsimp only [reducedEntry]
  split_ifs <;>
    first | exact decide_eq_decide.2 (by omega) | exact (decide_eq_false (by omega)).symm

private theorem reducedEntry_trcol {n : ℕ} {E : List (ℕ × ℕ)} {k x y : ℕ}
    (hylo : n + 5 * E.length ≤ y) (hyhi : y < n + 5 * E.length + reducedR n E.length k + 1) :
    reducedEntry n E k x y =
      if 2 * n + 4 * E.length ≤ x ∧ x < 2 * n + 4 * E.length + reducedR n E.length k + 1 then
        decide (x - (2 * n + 4 * E.length) = reducedR n E.length k ∨
          x - (2 * n + 4 * E.length) = y - (n + 5 * E.length))
      else false := by
  dsimp only [reducedEntry]
  split_ifs <;> first | rfl | omega

private theorem reducedEntry_iscol {n : ℕ} {E : List (ℕ × ℕ)} {k x q : ℕ}
    (hq : q < reducedS n E.length) :
    reducedEntry n E k x (n + 5 * E.length + reducedR n E.length k + 1 + q) =
      decide (x = 2 * n + 4 * E.length + reducedR n E.length k + 1 + q) := by
  dsimp only [reducedEntry]
  split_ifs <;>
    first | exact decide_eq_decide.2 (by omega) | exact (decide_eq_false (by omega)).symm | omega

private theorem reducedEntry_edgecol {n : ℕ} {E : List (ℕ × ℕ)} {k x ei cj : ℕ}
    (hei : ei < E.length) (hcj : cj < 5) :
    reducedEntry n E k x (n + 5 * ei + cj) =
      if x < 2 * n then
        if x % 2 = 1 then false
        else
          let e := E.getD ei (0, 0)
          if x / 2 = e.1 then edgeUEntry ⟨cj, hcj⟩
          else if x / 2 = e.2 then edgeVEntry ⟨cj, hcj⟩
          else false
      else if x < 2 * n + 4 * E.length then
        if (x - 2 * n) / 4 = ei then
          edgeCoreEntry ⟨(x - 2 * n) % 4, Nat.mod_lt _ (by omega)⟩ ⟨cj, hcj⟩
        else false
      else false := by
  dsimp only [reducedEntry]
  have hdiv : (n + 5 * ei + cj - n) / 5 = ei := by omega
  have hfin : (⟨(n + 5 * ei + cj - n) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = ⟨cj, hcj⟩ :=
    Fin.ext (by dsimp only; omega)
  simp only [hdiv, hfin, show n + 5 * ei + cj < n + 5 * E.length by omega,
    show ¬(n + 5 * ei + cj < n) by omega, and_true, ite_false]
  split_ifs <;> first | rfl | omega

/-! ### Completeness: vertex cover of size `≤ k` implies communication complexity `≤ d` -/

/-- Unified evaluation of `edgeProtocolU` (when `useU = true`, row `2 * e.2` excluded) or
`edgeProtocolV` (when `useU = false`, row `2 * e.1` excluded) on an edge column `n + 5 * ei + cj`
of `reducedMatrix`. -/
private theorem run_edgeBlock_eq_reducedMatrix {n k ei : ℕ} {E : List (ℕ × ℕ)}
    (hei : ei < E.length)
    (he_lt : (E.getD ei (0, 0)).1 < (E.getD ei (0, 0)).2)
    (he_n : (E.getD ei (0, 0)).2 < n)
    {x : Fin (reducedRows n E.length k)} {y : Fin (reducedCols n E.length k)}
    (hylo : n + 5 * ei ≤ y.val) (hyhi : y.val < n + 5 * ei + 5)
    (useU : Bool)
    (hxExcl : x.val ≠ 2 * (if useU then (E.getD ei (0, 0)).2 else (E.getD ei (0, 0)).1)) :
    let e := E.getD ei (0, 0)
    let baseR := 2 * n + 4 * ei
    let baseC := n + 5 * ei
    let isE0 : Fin (reducedRows n E.length k) → Bool := fun r => decide (r.val = baseR)
    let isE1 : Fin (reducedRows n E.length k) → Bool := fun r => decide (r.val = baseR + 1)
    let isE2 : Fin (reducedRows n E.length k) → Bool := fun r => decide (r.val = baseR + 2)
    let isE3 : Fin (reducedRows n E.length k) → Bool := fun r => decide (r.val = baseR + 3)
    let colIdx : Fin (reducedCols n E.length k) → Fin 5 :=
      fun c => ⟨(c.val - baseC) % 5, Nat.mod_lt _ (by omega)⟩
    let proto :=
      if useU then
        edgeProtocolU isE0 isE1 isE2 isE3 (fun r => decide (r.val = 2 * e.1)) colIdx
      else
        edgeProtocolV isE0 isE1 isE2 isE3 (fun r => decide (r.val = 2 * e.2)) colIdx
    proto.run x y = reducedMatrix n E k x y := by
  intro e baseR baseC isE0 isE1 isE2 isE3 colIdx proto
  let cj := y.val - baseC
  have hcj : cj < 5 := by omega
  have hcol : colIdx y = ⟨cj, hcj⟩ := Fin.ext (Nat.mod_eq_of_lt hcj)
  rw [reducedMatrix, show y.val = n + 5 * ei + cj by omega, reducedEntry_edgecol hei hcj]
  cases useU <;> simp only [proto, Bool.false_eq_true, ite_false, ite_true] at hxExcl ⊢
  · rw [run_edgeProtocolV (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
        simp only [isE0, isE1, isE2, isE3, baseR, e, decide_eq_true_eq,
          decide_eq_false_iff_not] at h ⊢ <;> omega), hcol]
    simp only [isE0, isE1, isE2, isE3, baseR, e, decide_eq_true_eq]
    split_ifs <;>
      first | rfl | omega |
        exact congrArg (edgeCoreEntry · ⟨cj, hcj⟩) (Fin.ext (by dsimp only; omega))
  · rw [run_edgeProtocolU (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
        simp only [isE0, isE1, isE2, isE3, baseR, e, decide_eq_true_eq,
          decide_eq_false_iff_not] at h ⊢ <;> omega), hcol]
    simp only [isE0, isE1, isE2, isE3, baseR, e, decide_eq_true_eq]
    split_ifs <;>
      first | rfl | omega |
        exact congrArg (edgeCoreEntry · ⟨cj, hcj⟩) (Fin.ext (by dsimp only; omega))

/-- Bob-side weight-`1` column blocks (`vBlocks ++ [trBlock] ++ isBlocks`) and weight-`4` edge
blocks (`b4`) induced by a `k`-element vertex cover `S`. -/
private def coverBobBlocks {n k : ℕ} (E : List (ℕ × ℕ)) (S : Finset ℕ) [DecidablePred (· ∈ S)] :
    List (BobBlock (Fin (reducedRows n E.length k)) (Fin (reducedCols n E.length k))) ×
    List (BobBlock (Fin (reducedRows n E.length k)) (Fin (reducedCols n E.length k))) :=
  let m := E.length
  let r := reducedR n m k
  let s := reducedS n m
  let trR := 2 * n + 4 * m
  let trC := n + 5 * m
  let vBlocks := (List.range n).map fun v =>
    ⟨fun y => decide (y.val = v),
     .alice (fun x => decide (x.val = 2 * v ∨ x.val = 2 * v + 1)) (.output false) (.output true)⟩
  let trBlock :=
    ⟨fun y => decide (trC ≤ y.val ∧ y.val < trC + r + 1),
     .alice (fun x => decide (x.val = trR + r)) (.output false) (.output true)⟩
  let isBlocks := (List.range s).map fun q =>
    ⟨fun y => decide (y.val = trC + r + 1 + q),
     .alice (fun x => decide (x.val = trR + r + 1 + q)) (.output false) (.output true)⟩
  let b4 := (List.range m).map fun ei =>
    let e := E.getD ei (0, 0)
    let baseR := 2 * n + 4 * ei
    let baseC := n + 5 * ei
    let colIdx : Fin (reducedCols n m k) → Fin 5 :=
      fun y => ⟨(y.val - baseC) % 5, Nat.mod_lt _ (by omega)⟩
    let proto :=
      if decide (e.2 ∈ S) then
        edgeProtocolU (fun x => decide (x.val = baseR)) (fun x => decide (x.val = baseR + 1))
          (fun x => decide (x.val = baseR + 2)) (fun x => decide (x.val = baseR + 3))
          (fun x => decide (x.val = 2 * e.1)) colIdx
      else
        edgeProtocolV (fun x => decide (x.val = baseR)) (fun x => decide (x.val = baseR + 1))
          (fun x => decide (x.val = baseR + 2)) (fun x => decide (x.val = baseR + 3))
          (fun x => decide (x.val = 2 * e.2)) colIdx
    ⟨fun y => decide (baseC ≤ y.val ∧ y.val < baseC + 5), proto⟩
  (vBlocks ++ [trBlock] ++ isBlocks, b4)

/-- Correctness of `coverBobBlocks` on every row `x` outside Alice's `S ∪ T_r`-top branch. -/
private theorem run_coverBobBlocks {n k : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdgeList n E)
    {S : Finset ℕ} [DecidablePred (· ∈ S)] (hScov : ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S)
    {x : Fin (reducedRows n E.length k)} {y : Fin (reducedCols n E.length k)}
    (hxNotS : ∀ v ∈ S, x.val ≠ 2 * v)
    (hxNotTr : ¬(2 * n + 4 * E.length ≤ x.val ∧
      x.val < 2 * n + 4 * E.length + reducedR n E.length k)) :
    let blks := coverBobBlocks (n := n) (k := k) E S
    (∀ b ∈ blks.1 ++ blks.2, b.inCol y = true → b.proto.run x y = reducedMatrix n E k x y) ∧
    (∃ b ∈ blks.1 ++ blks.2, b.inCol y = true) := by
  dsimp only [coverBobBlocks]
  set r := reducedR n E.length k with hr_def
  set s := reducedS n E.length
  set trR := 2 * n + 4 * E.length with htrR_def
  set trC := n + 5 * E.length with htrC_def
  refine ⟨fun b hb hby => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    rcases hb with ((⟨v, hv, rfl⟩ | rfl) | ⟨q, hq, rfl⟩) | ⟨ei, hei, rfl⟩
    · simp only [Protocol.run_alice, Protocol.run_output, reducedMatrix, of_decide_eq_true hby,
        reducedEntry_vcol hv]
      cases decide (x.val = 2 * v ∨ x.val = 2 * v + 1) <;> rfl
    · obtain ⟨hylo, hyhi⟩ := of_decide_eq_true hby
      simp only [Protocol.run_alice, Protocol.run_output, reducedMatrix,
        reducedEntry_trcol hylo hyhi, ← htrR_def, ← htrC_def, ← hr_def]
      by_cases hx : x.val = trR + r
      · simp [hx]
      · rw [decide_eq_false hx, Bool.cond_false,
          ite_eq_right fun h => absurd ⟨h.1, by omega⟩ hxNotTr]
    · have hy : y.val = trC + r + 1 + q := of_decide_eq_true hby
      simp only [Protocol.run_alice, Protocol.run_output, reducedMatrix, hy, trC, r, trR,
        reducedEntry_iscol hq]
      cases decide (x.val = 2 * n + 4 * E.length + reducedR n E.length k + 1 + q) <;> rfl
    · obtain ⟨hylo, hyhi⟩ := of_decide_eq_true hby
      have he_mem : E.getD ei (0, 0) ∈ E := List.getD_eq_getElem _ _ hei ▸ List.getElem_mem hei
      obtain ⟨he_lt, he_n⟩ := hE.2 _ he_mem
      refine run_edgeBlock_eq_reducedMatrix hei he_lt he_n hylo hyhi _ ?_
      split_ifs with h2
      · exact hxNotS _ (of_decide_eq_true h2)
      · exact hxNotS _ ((hScov _ he_mem).resolve_right
          (of_decide_eq_false (Bool.eq_false_iff.2 h2)))
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false]
    have hy : y.val < trC + (r + 1) + s := y.isLt
    by_cases h1 : y.val < n
    · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨y.val, h1, rfl⟩)), decide_eq_true rfl⟩
    · by_cases h2 : y.val < trC
      · exact ⟨_, Or.inr ⟨(y.val - n) / 5, by omega, rfl⟩, decide_eq_true ⟨by omega, by omega⟩⟩
      · by_cases h3 : y.val < trC + r + 1
        · exact ⟨_, Or.inl (Or.inl (Or.inr rfl)), decide_eq_true ⟨by omega, h3⟩⟩
        · exact ⟨_, Or.inl (Or.inr ⟨y.val - (trC + r + 1), by omega, rfl⟩),
            decide_eq_true (by omega)⟩

/-- **Completeness of the reduction.** If `(n, E)` with `k ≤ n` has a vertex cover of size at most
`k`, then `reducedMatrix n E k` has deterministic communication complexity at most
`reducedDepth n E.length`. -/
theorem ecomplexityFun_reducedMatrix_le_of_cover
    {n k : ℕ} {E : List (ℕ × ℕ)} (hk : k ≤ n) (hE : ValidEdgeList n E)
    {C : Finset ℕ} (hCn : ∀ v ∈ C, v < n) (hCcard : C.card ≤ k)
    (hCcov : ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C) :
    Protocol.ecomplexityFun (reducedMatrix n E k) ≤ reducedDepth n E.length := by
  classical
  obtain ⟨S, hCS, hSn, hScard⟩ := Finset.exists_subsuperset_card_eq
    (s := C) (t := Finset.range n)
    (fun v hv => Finset.mem_range.2 (hCn v hv)) hCcard (by simpa using hk)
  have hScov : ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S := fun e he => (hCcov e he).imp (hCS ·) (hCS ·)
  set m := E.length
  set t := Nat.clog 2 (n + 4 * m + 1)
  set r := reducedR n m k
  set trR := 2 * n + 4 * m
  have hr_add : k + r = 2 ^ t := reducedR_add n m k hk
  have hs_add : n + 4 * m + 1 + reducedS n m = 2 ^ t := reducedS_add n m
  let aliceRows : List (Fin (reducedRows n m k)) :=
    S.toList.pmap (fun v hv => ⟨2 * v, by dsimp [reducedRows]; omega⟩)
      (fun v hv => Finset.mem_range.1 (hSn (Finset.mem_toList.1 hv))) ++
    (List.range r).pmap (fun i hi => ⟨trR + i, by dsimp [reducedRows, trR]; omega⟩)
      (fun _ hi => List.mem_range.1 hi)
  have hmem_aliceRows : ∀ x : Fin (reducedRows n m k), x ∈ aliceRows ↔
      (∃ v ∈ S, x.val = 2 * v) ∨ (trR ≤ x.val ∧ x.val < trR + r) := by
    intro x
    simp only [aliceRows, List.mem_append, List.mem_pmap, Finset.mem_toList, List.mem_range,
      Fin.ext_iff]
    exact ⟨fun h => h.imp (fun ⟨v, hv, e⟩ => ⟨v, hv, e.symm⟩) (fun ⟨i, hi, e⟩ => by omega),
      fun h => h.imp (fun ⟨v, hv, e⟩ => ⟨v, hv, e.symm⟩)
        (fun htr => ⟨x.val - trR, by omega, by omega⟩)⟩
  let blks := coverBobBlocks (n := n) (k := k) E S
  have hsum : blks.1.length + 4 * blks.2.length = 2 ^ (t + 1 - 1) := by
    simp only [blks, coverBobBlocks, List.length_append, List.length_map, List.length_range,
      List.length_cons, List.length_nil, Nat.add_sub_cancel]
    dsimp only [m] at hs_add
    omega
  refine Protocol.ecomplexityFun_le_iff.2 ⟨.alice (fun x => decide (x ∈ aliceRows))
      (bobBlockTree (t + 1) blks.1 blks.2)
      (aliceRowTree (reducedMatrix n E k) t aliceRows), ?_, ?_⟩
  · funext x y
    simp only [Protocol.run_alice]
    by_cases hxA : x ∈ aliceRows
    · simp only [decide_eq_true hxA, Bool.cond_true]
      exact run_aliceRowTree (reducedMatrix n E k) t aliceRows x y
        (by simp [aliceRows, hScard, hr_add]) hxA
    · simp only [decide_eq_false hxA, Bool.cond_false]
      obtain ⟨hok, hex⟩ := run_coverBobBlocks hE hScov
        (fun v hv h => hxA ((hmem_aliceRows x).2 (Or.inl ⟨v, hv, h⟩)))
        (fun h => hxA ((hmem_aliceRows x).2 (Or.inr h))) (y := y)
      exact run_bobBlockTree (reducedMatrix n E k) (t + 1) blks.1 blks.2 x y (by omega) hsum hok hex
  · have hdA := depth_aliceRowTree_le (reducedMatrix n E k) t aliceRows
    have hdB := depth_bobBlockTree_le (t + 1) blks.1 blks.2 (by omega) hsum
      (fun b hb => by
        simp only [blks, coverBobBlocks, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hb
        rcases hb with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> simp)
      (fun b hb => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
        dsimp only
        split_ifs <;> simp)
    simp only [Protocol.depth_alice, reducedDepth]
    dsimp only [t, m] at hdA hdB ⊢
    omega

/-! ### Soundness: communication complexity `≤ d` implies vertex cover of size `≤ k` -/

/-- A monochromatic `1`-cover of `reducedMatrix n E k` indexed by a finite set `P ⊆ Fin N`. -/
private structure ReducedCover (n k N : ℕ) (E : List (ℕ × ℕ)) where
  P : Finset (Fin N)
  A : Fin N → Set (Fin (reducedRows n E.length k))
  B : Fin N → Set (Fin (reducedCols n E.length k))
  hmono : ∀ t ∈ P, ∀ x ∈ A t, ∀ y ∈ B t, reducedMatrix n E k x y = true
  hcov : ∀ x y, reducedMatrix n E k x y = true → ∃ t ∈ P, x ∈ A t ∧ y ∈ B t

/-- General fooling-set cardinality lower bound for a subcollection `Q ⊆ P` of monochromatic
`1`-rectangles. -/
private theorem card_ge_of_fooling_set {X Y : Type*} {f : X → Y → Bool} {N L : ℕ}
    {Q : Finset (Fin N)} {A : Fin N → Set X} {B : Fin N → Set Y}
    (hmono : ∀ t ∈ Q, ∀ x ∈ A t, ∀ y ∈ B t, f x y = true)
    (rx : Fin L → X) (cy : Fin L → Y)
    (hcov : ∀ i : Fin L, ∃ t ∈ Q, rx i ∈ A t ∧ cy i ∈ B t)
    (hfool : ∀ i j : Fin L, i ≠ j → f (rx i) (cy j) = false ∨ f (rx j) (cy i) = false) :
    L ≤ Q.card := by
  classical
  choose g hg_mem hg_x hg_y using hcov
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    rcases hfool i j hne with h1 | h2
    · exact Bool.false_ne_true (h1.symm.trans (hmono _ (hg_mem i) _ (hg_x i) _ (hij ▸ hg_y j)))
    · exact Bool.false_ne_true (h2.symm.trans (hmono _ (hg_mem j) _ (hg_x j) _ (hij.symm ▸ hg_y i)))
  have hcard := Finset.card_le_card
    ((Finset.image_subset_iff (s := (Finset.univ : Finset (Fin L)))).2 fun i _ => hg_mem i)
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard

namespace ReducedCover

variable {n k N : ℕ} {E : List (ℕ × ℕ)}

private def inFG (rc : ReducedCover n k N E) (t : Fin N) : Prop :=
  ∃ x ∈ rc.A t, ∃ y ∈ rc.B t, x.val < 2 * n + 4 * E.length ∧ y.val < n + 5 * E.length

private def inTr (rc : ReducedCover n k N E) (t : Fin N) : Prop :=
  ∃ x ∈ rc.A t, ∃ _y ∈ rc.B t,
    2 * n + 4 * E.length ≤ x.val ∧ x.val < 2 * n + 4 * E.length + reducedR n E.length k + 1

private def inIs (rc : ReducedCover n k N E) (t : Fin N) : Prop :=
  ∃ x ∈ rc.A t, ∃ _y ∈ rc.B t, 2 * n + 4 * E.length + reducedR n E.length k + 1 ≤ x.val

private def isV1 (rc : ReducedCover n k N E) (t : Fin N) : Prop :=
  ∃ v : Fin n,
    (⟨2 * v.val + 1, by dsimp [reducedRows]; omega⟩ : Fin (reducedRows n E.length k)) ∈ rc.A t ∧
    (⟨v.val, by dsimp [reducedCols]; omega⟩ : Fin (reducedCols n E.length k)) ∈ rc.B t

private def isEdgeOnly (rc : ReducedCover n k N E) (ei : Fin E.length) (t : Fin N) : Prop :=
  (∃ y ∈ rc.B t, n + 5 * ei.val ≤ y.val ∧ y.val < n + 5 * ei.val + 5) ∧
  (∀ y ∈ rc.B t, n + 5 * ei.val ≤ y.val ∧ y.val < n + 5 * ei.val + 5) ∧
  (∃ x ∈ rc.A t, x.val < 2 * n + 4 * E.length)

private def isExtra (rc : ReducedCover n k N E) (t : Fin N) : Prop :=
  rc.inFG t ∧ ¬rc.isV1 t ∧ ∀ ei : Fin E.length, ¬rc.isEdgeOnly ei t

private theorem same_block (rc : ReducedCover n k N E) {t : Fin N}
    {x : Fin (reducedRows n E.length k)} {y : Fin (reducedCols n E.length k)}
    (ht : t ∈ rc.P) (hx : x ∈ rc.A t) (hy : y ∈ rc.B t) :
    (x.val < 2 * n + 4 * E.length ↔ y.val < n + 5 * E.length) ∧
    ((2 * n + 4 * E.length ≤ x.val ∧ x.val < 2 * n + 4 * E.length + reducedR n E.length k + 1) ↔
      (n + 5 * E.length ≤ y.val ∧ y.val < n + 5 * E.length + reducedR n E.length k + 1)) ∧
    (2 * n + 4 * E.length + reducedR n E.length k + 1 ≤ x.val ↔
      n + 5 * E.length + reducedR n E.length k + 1 ≤ y.val) := by
  have h1 := rc.hmono t ht x hx y hy
  have hxR : x.val < 2 * n + 4 * E.length + (reducedR n E.length k + 1) + reducedS n E.length :=
    x.isLt
  have hyC : y.val < n + 5 * E.length + (reducedR n E.length k + 1) + reducedS n E.length := y.isLt
  dsimp only [reducedMatrix, reducedEntry] at h1
  split_ifs at h1 <;> exact ⟨by omega, by omega, by omega⟩

private theorem reducedMatrix_fG {x : Fin (reducedRows n E.length k)}
    {y : Fin (reducedCols n E.length k)}
    (hx : x.val < 2 * n + 4 * E.length) (hy : y.val < n + 5 * E.length) :
    reducedMatrix n E k x y =
      if x.val < 2 * n then
        if y.val < n then decide (y.val = x.val / 2)
        else if x.val % 2 = 1 then false
        else
          let e := E.getD ((y.val - n) / 5) (0, 0)
          if x.val / 2 = e.1 then edgeUEntry ⟨(y.val - n) % 5, Nat.mod_lt _ (by omega)⟩
          else if x.val / 2 = e.2 then edgeVEntry ⟨(y.val - n) % 5, Nat.mod_lt _ (by omega)⟩
          else false
      else if y.val < n then false
      else if (x.val - 2 * n) / 4 = (y.val - n) / 5 then
        edgeCoreEntry ⟨(x.val - 2 * n) % 4, Nat.mod_lt _ (by omega)⟩
          ⟨(y.val - n) % 5, Nat.mod_lt _ (by omega)⟩
      else false := by
  simp [reducedMatrix, reducedEntry, hx, hy]

private theorem card_Ptr_ge (rc : ReducedCover n k N E) [DecidablePred rc.inTr] :
    reducedR n E.length k + 1 ≤ (rc.P.filter rc.inTr).card := by
  let rx : Fin (reducedR n E.length k + 1) → Fin (reducedRows n E.length k) := fun i =>
    ⟨2 * n + 4 * E.length + i.val, by dsimp [reducedRows]; omega⟩
  let cy : Fin (reducedR n E.length k + 1) → Fin (reducedCols n E.length k) := fun i =>
    ⟨n + 5 * E.length + i.val, by dsimp [reducedCols]; omega⟩
  have hval (a b : Fin (reducedR n E.length k + 1)) :
      reducedMatrix n E k (rx a) (cy b) =
        decide (a.val = reducedR n E.length k ∨ a.val = b.val) := by
    dsimp only [reducedMatrix, rx, cy]
    rw [reducedEntry_trcol (by omega) (by omega),
      ite_eq_left_iff.2 fun h => (h ⟨by omega, by omega⟩).elim]
    exact decide_eq_decide.2 (by omega)
  refine card_ge_of_fooling_set (fun t ht => rc.hmono t (Finset.mem_filter.1 ht).1) rx cy
    (fun i => by
      obtain ⟨t, htP, hxt, hyt⟩ := rc.hcov _ _ ((hval i i).trans (decide_eq_true (Or.inr rfl)))
      exact ⟨t, Finset.mem_filter.2 ⟨htP, rx i, hxt, cy i, hyt, by dsimp [rx]; omega,
        by dsimp [rx]; omega⟩, hxt, hyt⟩)
    (fun i j hne => by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact Or.inl ((hval i j).trans (decide_eq_false (by omega)))
      · exact Or.inr ((hval j i).trans (decide_eq_false (by omega))))

private theorem card_Pis_ge (rc : ReducedCover n k N E) [DecidablePred rc.inIs] :
    reducedS n E.length ≤ (rc.P.filter rc.inIs).card := by
  let rx : Fin (reducedS n E.length) → Fin (reducedRows n E.length k) := fun q =>
    ⟨2 * n + 4 * E.length + reducedR n E.length k + 1 + q.val,
      by have := q.isLt; dsimp [reducedRows]; omega⟩
  let cy : Fin (reducedS n E.length) → Fin (reducedCols n E.length k) := fun q =>
    ⟨n + 5 * E.length + reducedR n E.length k + 1 + q.val,
      by have := q.isLt; dsimp [reducedCols]; omega⟩
  refine card_ge_of_fooling_set (fun t ht => rc.hmono t (Finset.mem_filter.1 ht).1) rx cy
    (fun q => by
      obtain ⟨t, htP, hxt, hyt⟩ := rc.hcov (rx q) (cy q)
        (by simp [reducedMatrix, rx, cy, reducedEntry_iscol q.isLt])
      exact ⟨t, Finset.mem_filter.2 ⟨htP, rx q, hxt, cy q, hyt, by dsimp [rx]; omega⟩, hxt, hyt⟩)
    (fun i j hne => Or.inl (by
      simp only [reducedMatrix, rx, cy, reducedEntry_iscol j.isLt]
      exact decide_eq_false (by have := Fin.val_ne_of_ne hne; omega)))

private theorem card_Pv_ge (rc : ReducedCover n k N E) [DecidablePred rc.isV1] :
    n ≤ (rc.P.filter rc.isV1).card := by
  let rx : Fin n → Fin (reducedRows n E.length k) := fun v =>
    ⟨2 * v.val + 1, by dsimp [reducedRows]; omega⟩
  let cy : Fin n → Fin (reducedCols n E.length k) := fun v =>
    ⟨v.val, by dsimp [reducedCols]; omega⟩
  refine card_ge_of_fooling_set (fun t ht => rc.hmono t (Finset.mem_filter.1 ht).1) rx cy
    (fun v => by
      obtain ⟨t, htP, hxt, hyt⟩ := rc.hcov (rx v) (cy v)
        (by simp [reducedMatrix, rx, cy, reducedEntry_vcol v.isLt])
      exact ⟨t, Finset.mem_filter.2 ⟨htP, v, hxt, hyt⟩, hxt, hyt⟩)
    (fun u v hne => Or.inl (by
      simp only [reducedMatrix, rx, cy, reducedEntry_vcol v.isLt]
      exact decide_eq_false (by have := Fin.val_ne_of_ne hne; omega)))

/-- Every `isExtra` rectangle in `f_G` has all its rows equal to `(v, 0)` for a single vertex
`v < n`. -/
private theorem extra_unique_vertex (rc : ReducedCover n k N E) (hE : ValidEdgeList n E)
    {t : Fin N} (htP : t ∈ rc.P) (hex : rc.isExtra t) :
    ∃ v < n, ∀ x ∈ rc.A t, x.val = 2 * v := by
  obtain ⟨⟨x0, hx0, y0, hy0, hx0lt, hy0lt⟩, hnotV1, hnotEdge⟩ := hex
  have hylt : ∀ y ∈ rc.B t, y.val < n + 5 * E.length := fun y hy =>
    (rc.same_block htP hx0 hy).1.1 hx0lt
  have hrow_v0 : ∀ x ∈ rc.A t, x.val < 2 * n ∧ x.val % 2 = 0 := fun x hx => by
    have hxlt : x.val < 2 * n + 4 * E.length := (rc.same_block htP hx hy0).1.2 hy0lt
    by_cases h2n : x.val < 2 * n
    · refine ⟨h2n, ?_⟩
      by_contra hodd
      have h1 := rc.hmono t htP x hx y0 hy0
      rw [reducedMatrix_fG hxlt hy0lt] at h1
      simp only [h2n, ite_true, show x.val % 2 = 1 by omega] at h1
      split_ifs at h1 with hy0n
      exact hnotV1 ⟨⟨x.val / 2, by omega⟩,
        by convert hx using 1; exact Fin.ext (by dsimp only; omega),
        by convert hy0 using 1; exact Fin.ext (of_decide_eq_true h1).symm⟩
    · let ei := (x.val - 2 * n) / 4
      have hall : ∀ y ∈ rc.B t, n + 5 * ei ≤ y.val ∧ y.val < n + 5 * ei + 5 := fun y hy => by
        have h1 := rc.hmono t htP x hx y hy
        rw [reducedMatrix_fG hxlt (hylt y hy)] at h1
        simp only [h2n, ite_false] at h1
        split_ifs at h1
        dsimp only [ei]
        omega
      exact (hnotEdge ⟨ei, by omega⟩ ⟨⟨y0, hy0, hall y0 hy0⟩, hall, ⟨x0, hx0, hx0lt⟩⟩).elim
  obtain ⟨hx0_2n, hx0_even⟩ := hrow_v0 x0 hx0
  refine ⟨x0.val / 2, by omega, fun x hx => ?_⟩
  obtain ⟨hx_2n, hx_even⟩ := hrow_v0 x hx
  by_contra hne
  have hy_edge : ∀ y ∈ rc.B t,
      let ei := (y.val - n) / 5
      ¬(y.val < n) ∧ ei < E.length ∧
      ((E.getD ei (0, 0)).1 = x0.val / 2 ∧ (E.getD ei (0, 0)).2 = x.val / 2 ∨
       (E.getD ei (0, 0)).1 = x.val / 2 ∧ (E.getD ei (0, 0)).2 = x0.val / 2) := fun y hy => by
    have hylty := hylt y hy
    have h10 := rc.hmono t htP x0 hx0 y hy
    have h1x := rc.hmono t htP x hx y hy
    rw [reducedMatrix_fG hx0lt hylty] at h10
    rw [reducedMatrix_fG (by omega) hylty] at h1x
    simp only [hx0_2n, hx_2n, show ¬(x0.val % 2 = 1) by omega, show ¬(x.val % 2 = 1) by omega,
      ite_true, ite_false] at h10 h1x
    split_ifs at h10 h1x
    all_goals first
      | (simp only [decide_eq_true_eq] at h10 h1x; omega)
      | exact ⟨by assumption, by omega, Or.inl ⟨by omega, by omega⟩⟩
      | exact ⟨by assumption, by omega, Or.inr ⟨by omega, by omega⟩⟩
  obtain ⟨_, hei0_lt, hpair0⟩ := hy_edge y0 hy0
  set ei0 := (y0.val - n) / 5
  rw [List.getD_eq_getElem _ _ hei0_lt] at hpair0
  have hall_ei0 : ∀ y ∈ rc.B t, n + 5 * ei0 ≤ y.val ∧ y.val < n + 5 * ei0 + 5 := fun y hy => by
    obtain ⟨_, hei_lt, hpair⟩ := hy_edge y hy
    set ei := (y.val - n) / 5
    rw [List.getD_eq_getElem _ _ hei_lt] at hpair
    have := (hE.2 _ (List.getElem_mem hei0_lt)).1
    have := (hE.2 _ (List.getElem_mem hei_lt)).1
    have : ei = ei0 := (List.Nodup.getElem_inj_iff hE.1).1 (by
      rcases hpair0 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hpair with ⟨_, _⟩ | ⟨_, _⟩ <;>
        first | omega | exact Prod.ext (by omega) (by omega))
    omega
  exact hnotEdge ⟨ei0, hei0_lt⟩ ⟨⟨y0, hy0, hall_ei0 y0 hy0⟩, hall_ei0, ⟨x0, hx0, hx0lt⟩⟩

/-- Matching of the embedded `6 × 5` edge gadget for edge `ei` inside `reducedMatrix`. -/
private theorem reducedMatrix_edgeFull (hE : ValidEdgeList n E) (ei : Fin E.length) :
    let e := E.getD ei.val (0, 0)
    have he : e ∈ E := by
      dsimp only [e]
      rw [List.getD_eq_getElem _ _ ei.isLt]
      exact List.getElem_mem ei.isLt
    let rx : Fin 6 → Fin (reducedRows n E.length k) := fun i =>
      if h : i.val < 4 then
        ⟨2 * n + 4 * ei.val + i.val, by have := ei.isLt; dsimp [reducedRows]; omega⟩
      else if i.val = 4 then
        ⟨2 * e.1, by have := (hE.2 e he).1; have := (hE.2 e he).2; dsimp [reducedRows]; omega⟩
      else
        ⟨2 * e.2, by have := (hE.2 e he).2; dsimp [reducedRows]; omega⟩
    let cy : Fin 5 → Fin (reducedCols n E.length k) := fun j =>
      ⟨n + 5 * ei.val + j.val, by have := ei.isLt; have := j.isLt; dsimp [reducedCols]; omega⟩
    ∀ i j, reducedMatrix n E k (rx i) (cy j) = edgeFullEntry i j := by
  intro e he rx cy i j
  obtain ⟨he_lt, he_n⟩ := hE.2 e he
  dsimp only [e] at he_lt he_n
  rw [List.getD_eq_getElem _ _ ei.isLt] at he_lt he_n
  simp only [reducedMatrix, cy, reducedEntry_edgecol ei.isLt j.isLt, edgeFullEntry, rx, e]
  by_cases hi4 : i.val < 4
  · simp only [hi4, ↓reduceDIte, show ¬(2 * n + 4 * ei.val + i.val < 2 * n) by omega,
      show 2 * n + 4 * ei.val + i.val < 2 * n + 4 * E.length by omega,
      show (2 * n + 4 * ei.val + i.val - 2 * n) / 4 = ei.val by omega, ↓reduceIte]
    exact congrArg (edgeCoreEntry · j) (Fin.ext (by dsimp only; omega))
  · by_cases hi4eq : i.val = 4
    · simp [hi4eq, show E[ei.val].1 < n by omega]
    · simp [hi4, hi4eq, he_n, show E[ei.val].2 ≠ E[ei.val].1 by omega]

/-- The 5 columns of edge `ei` inside `reducedMatrix n E k`. -/
private def edgeCols (n k : ℕ) (E : List (ℕ × ℕ)) (ei : Fin E.length) :
    Fin 5 → Fin (reducedCols n E.length k) := fun j =>
  ⟨n + 5 * ei.val + j.val, by have := ei.isLt; have := j.isLt; dsimp [reducedCols]; omega⟩

private theorem four_le_card_Pe (rc : ReducedCover n k N E) (hE : ValidEdgeList n E)
    (ei : Fin E.length) [DecidablePred (rc.isEdgeOnly ei)] :
    4 ≤ (rc.P.filter (rc.isEdgeOnly ei)).card := by
  let rx : Fin 4 → Fin (reducedRows n E.length k) := fun i =>
    ⟨2 * n + 4 * ei.val + i.val, by dsimp [reducedRows]; omega⟩
  have hmatch : ∀ i j, reducedMatrix n E k (rx i) (edgeCols n k E ei j) = edgeCoreEntry i j :=
    fun i j => by
      simpa [rx, edgeCols, edgeFullEntry, i.isLt] using
        reducedMatrix_edgeFull (k := k) hE ei ⟨i.val, by omega⟩ j
  refine four_le_card_of_cover_edgeCore hmatch (fun t ht => rc.hmono t (Finset.mem_filter.1 ht).1)
    fun i j hij => ?_
  obtain ⟨t, htP, hxt, hyt⟩ := rc.hcov _ _ ((hmatch i j).trans hij)
  have hxr_lt : (rx i).val < 2 * n + 4 * E.length := by dsimp [rx]; omega
  have hall : ∀ y ∈ rc.B t, n + 5 * ei.val ≤ y.val ∧ y.val < n + 5 * ei.val + 5 := fun y hy => by
    have h1y := rc.hmono t htP (rx i) hxt y hy
    rw [reducedMatrix_fG hxr_lt ((rc.same_block htP hxt hy).1.1 hxr_lt)] at h1y
    dsimp only [rx] at h1y
    split_ifs at h1y <;> omega
  exact ⟨t, Finset.mem_filter.2 ⟨htP, ⟨_, hyt, hall _ hyt⟩, hall, ⟨_, hxt, hxr_lt⟩⟩, hxt, hyt⟩

private theorem five_le_card_Pe_of_uncovered (rc : ReducedCover n k N E) (hE : ValidEdgeList n E)
    {C0 : Finset ℕ} (hC0_lt : ∀ v ∈ C0, v < n)
    (hExtra : ∀ t ∈ rc.P, rc.isExtra t → ∃ v ∈ C0, ∀ x ∈ rc.A t, x.val = 2 * v)
    (ei : Fin E.length) [DecidablePred (rc.isEdgeOnly ei)]
    (hu : (E.getD ei.val (0, 0)).1 ∉ C0) (hv : (E.getD ei.val (0, 0)).2 ∉ C0) :
    5 ≤ (rc.P.filter (rc.isEdgeOnly ei)).card := by
  obtain ⟨he_lt, he_n⟩ := hE.2 (E.getD ei.val (0, 0))
    ((List.getD_eq_getElem E (0, 0) ei.isLt).symm ▸ List.getElem_mem ei.isLt)
  refine five_le_card_of_cover_edgeFull (reducedMatrix_edgeFull (k := k) hE ei)
    (fun t ht => rc.hmono t (Finset.mem_filter.1 ht).1) fun i j hij => ?_
  obtain ⟨t, htP, hxt, hyt⟩ := rc.hcov _ _ ((reducedMatrix_edgeFull (k := k) hE ei i j).trans hij)
  dsimp only at hxt hyt
  refine ⟨t, Finset.mem_filter.2 ⟨htP, ?_⟩, hxt, hyt⟩
  have hnotV1 : ¬rc.isV1 t := by
    rintro ⟨v, hxv1, _⟩
    have h1v := rc.hmono t htP _ hxv1 (edgeCols n k E ei j) hyt
    simp only [reducedMatrix, edgeCols, reducedEntry_edgecol ei.isLt j.isLt,
      show 2 * v.val + 1 < 2 * n by omega, show (2 * v.val + 1) % 2 = 1 by omega, ite_true] at h1v
    exact Bool.false_ne_true h1v
  obtain ⟨ei', hei'⟩ : ∃ ei' : Fin E.length, rc.isEdgeOnly ei' t := by
    by_contra hnone
    push Not at hnone
    have hx_trR : (if h : i.val < 4 then
        (⟨2 * n + 4 * ei.val + i.val, by dsimp [reducedRows]; omega⟩ :
          Fin (reducedRows n E.length k))
        else if i.val = 4 then ⟨2 * (E.getD ei.val (0, 0)).1, by dsimp [reducedRows]; omega⟩
        else ⟨2 * (E.getD ei.val (0, 0)).2, by dsimp [reducedRows]; omega⟩).val <
          2 * n + 4 * E.length := by
      split_ifs <;> dsimp only <;> omega
    obtain ⟨v, hvC0, hv_eq⟩ :=
      hExtra t htP ⟨⟨_, hxt, _, hyt, hx_trR, by dsimp [edgeCols]; omega⟩, hnotV1, hnone⟩
    have hxeq := hv_eq _ hxt
    have := hC0_lt v hvC0
    split_ifs at hxeq <;> dsimp only at hxeq
    · omega
    · exact hu ((show (E.getD ei.val (0, 0)).1 = v by omega) ▸ hvC0)
    · exact hv ((show (E.getD ei.val (0, 0)).2 = v by omega) ▸ hvC0)
  have hy_in := hei'.2.1 (edgeCols n k E ei j) hyt
  exact (Fin.ext (by dsimp [edgeCols] at hy_in; omega) : ei' = ei) ▸ hei'

/-- Pairwise-disjoint bucket cardinality bound across `Ptr`, `Pis`, `Pv`, `PX`, and `Pe`. -/
private theorem card_buckets_le (rc : ReducedCover n k N E)
    [DecidablePred rc.inTr] [DecidablePred rc.inIs] [DecidablePred rc.isV1]
    [DecidablePred rc.isExtra] [∀ ei, DecidablePred (rc.isEdgeOnly ei)] :
    (rc.P.filter rc.inTr).card + (rc.P.filter rc.inIs).card + (rc.P.filter rc.isV1).card +
      (rc.P.filter rc.isExtra).card + ∑ ei : Fin E.length, (rc.P.filter (rc.isEdgeOnly ei)).card ≤
      rc.P.card := by
  classical
  let Ptr := rc.P.filter rc.inTr
  let Pis := rc.P.filter rc.inIs
  let Pv := rc.P.filter rc.isV1
  let PX := rc.P.filter rc.isExtra
  let Pe (ei : Fin E.length) := rc.P.filter (rc.isEdgeOnly ei)
  let PeAll := Finset.univ.biUnion Pe
  have hPeAll_card : PeAll.card = ∑ ei : Fin E.length, (Pe ei).card :=
    Finset.card_biUnion fun ei _ ej _ hne => Finset.disjoint_left.2 fun t hti htj => by
      obtain ⟨⟨y, hy, _, _⟩, _, _⟩ := (Finset.mem_filter.1 hti).2
      have := (Finset.mem_filter.1 htj).2.2.1 y hy
      exact hne (Fin.ext (by omega))
  have hFG_mem : ∀ t ∈ Pv ∪ PX ∪ PeAll, rc.inFG t := fun t ht => by
    rcases Finset.mem_union.1 ht with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨_, v, hxv, hyv⟩ := Finset.mem_filter.1 h
        exact ⟨_, hxv, _, hyv, by dsimp only; omega, by dsimp only; omega⟩
      · exact (Finset.mem_filter.1 h).2.1
    · obtain ⟨ei, _, htei⟩ := Finset.mem_biUnion.1 h
      obtain ⟨_, ⟨y, hy, _, _⟩, _, ⟨x, hx, hxlt⟩⟩ := Finset.mem_filter.1 htei
      exact ⟨x, hx, y, hy, hxlt, by have := ei.isLt; omega⟩
  have h_tr : ∀ t ∈ Ptr, ∀ x ∈ rc.A t,
      2 * n + 4 * E.length ≤ x.val ∧ x.val < 2 * n + 4 * E.length + reducedR n E.length k + 1 :=
    fun t ht x hx => by
      obtain ⟨htP, x1, hx1, y1, hy1, h1⟩ := Finset.mem_filter.1 ht
      exact (rc.same_block htP hx hy1).2.1.2 ((rc.same_block htP hx1 hy1).2.1.1 h1)
  have h_tr_is : Disjoint Ptr Pis := Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨_, x2, hx2, _, _, h2lo⟩ := Finset.mem_filter.1 h2
    exact Nat.not_le.2 (h_tr t h1 x2 hx2).2 h2lo
  have h_tr_FG : Disjoint Ptr (Pv ∪ PX ∪ PeAll) := Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨x2, hx2, _, _, hx2lt, _⟩ := hFG_mem t h2
    exact Nat.not_le.2 hx2lt (h_tr t h1 x2 hx2).1
  have h_is_FG : Disjoint Pis (Pv ∪ PX ∪ PeAll) := Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨htP, x1, hx1, y1, hy1, h1lo⟩ := Finset.mem_filter.1 h1
    obtain ⟨x2, hx2, _, _, hx2lt, _⟩ := hFG_mem t h2
    have := (rc.same_block htP hx2 hy1).2.2.2 ((rc.same_block htP hx1 hy1).2.2.1 h1lo)
    omega
  have h_v_X : Disjoint Pv PX := Finset.disjoint_left.2 fun _ h1 h2 =>
    (Finset.mem_filter.1 h2).2.2.1 (Finset.mem_filter.1 h1).2
  have h_v_e : Disjoint Pv PeAll := Finset.disjoint_left.2 fun _ h1 h2 => by
    obtain ⟨_, v, _, hyv⟩ := Finset.mem_filter.1 h1
    obtain ⟨ei, _, htei⟩ := Finset.mem_biUnion.1 h2
    have hy_in := (Finset.mem_filter.1 htei).2.2.1 _ hyv
    have := v.isLt
    dsimp only at hy_in
    omega
  have h_X_e : Disjoint PX PeAll := Finset.disjoint_left.2 fun _ h1 h2 => by
    obtain ⟨ei, _, htei⟩ := Finset.mem_biUnion.1 h2
    exact (Finset.mem_filter.1 h1).2.2.2 ei (Finset.mem_filter.1 htei).2
  have hsub : (Ptr ∪ Pis) ∪ (Pv ∪ PX ∪ PeAll) ⊆ rc.P := by
    simp [Ptr, Pis, Pv, PX, PeAll, Pe, Finset.union_subset_iff, Finset.filter_subset]
  have hFG : (Pv ∪ PX ∪ PeAll).card = Pv.card + PX.card + PeAll.card := by
    finset_card [Pv, PX, PeAll]
  change Ptr.card + Pis.card + Pv.card + PX.card + ∑ ei, (Pe ei).card ≤ rc.P.card
  finset_card [Ptr, Pis, Pv ∪ PX ∪ PeAll, rc.P]

end ReducedCover

/-- **Soundness of the reduction.** If `reducedMatrix n E k` (with `k ≤ n` and a valid simple edge
list `E`) has deterministic communication complexity at most `reducedDepth n E.length`, then
`(n, E)` has a vertex cover of size at most `k`. -/
theorem exists_cover_of_ecomplexityFun_reducedMatrix_le
    {n k : ℕ} {E : List (ℕ × ℕ)} (hk : k ≤ n) (hE : ValidEdgeList n E)
    (hcc : Protocol.ecomplexityFun (reducedMatrix n E k) ≤ reducedDepth n E.length) :
    ∃ C : Finset ℕ, (∀ v ∈ C, v < n) ∧ C.card ≤ k ∧ ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp, by simp, fun e he => by have := (hE.2 e he).2; omega⟩
  set m := E.length
  set d := reducedDepth n m
  set r := reducedR n m k
  set s := reducedS n m
  have hr_add : k + r = reducedHalf n m := reducedR_add n m k hk
  have hs_add : n + 4 * m + 1 + s = reducedHalf n m := reducedS_add n m
  have hhalf : 2 * reducedHalf n m = 2 ^ (d - 1) := reducedHalf_two_mul n m
  have hfalse : ∃ x y, reducedMatrix n E k x y = false :=
    ⟨⟨0, by dsimp [reducedRows]; omega⟩, ⟨n + 5 * m + r, by dsimp [reducedCols, r, m]; omega⟩, by
      dsimp only [reducedMatrix, r, m]
      rw [reducedEntry_trcol (by omega) (by omega)]
      exact ite_eq_right fun h => by omega⟩
  obtain ⟨N, P, A, B, hPcard, hmono, hcov⟩ := exists_trueCover_le_two_pow_pred hfalse hcc
  let rc : ReducedCover n k N E := ⟨P, A, B, hmono, hcov⟩
  let PX := rc.P.filter rc.isExtra
  let vOf (t : Fin N) : ℕ :=
    if h : t ∈ rc.P ∧ rc.isExtra t then (rc.extra_unique_vertex hE h.1 h.2).choose else 0
  let C0 : Finset ℕ := PX.image vOf
  have hC0_lt : ∀ v ∈ C0, v < n := fun v hv => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨htP, htex⟩ := Finset.mem_filter.1 ht
    simpa [vOf, htP, htex] using (rc.extra_unique_vertex hE htP htex).choose_spec.1
  have hExtraC0 : ∀ t ∈ rc.P, rc.isExtra t → ∃ v ∈ C0, ∀ x ∈ rc.A t, x.val = 2 * v :=
    fun t htP htex =>
      ⟨vOf t, Finset.mem_image_of_mem vOf (Finset.mem_filter.2 ⟨htP, htex⟩), by
        simpa [vOf, htP, htex] using (rc.extra_unique_vertex hE htP htex).choose_spec.2⟩
  let U : Finset (Fin m) := Finset.univ.filter fun ei =>
    (E.getD ei.val (0, 0)).1 ∉ C0 ∧ (E.getD ei.val (0, 0)).2 ∉ C0
  have hPe_sum : 4 * m + U.card ≤ ∑ ei : Fin m, (rc.P.filter (rc.isEdgeOnly ei)).card := by
    calc 4 * m + U.card = ∑ ei : Fin m, (4 + if ei ∈ U then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul, mul_one, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun ei _ => by
          split_ifs with hU
          · exact rc.five_le_card_Pe_of_uncovered hE hC0_lt hExtraC0 ei
              (Finset.mem_filter.1 hU).2.1 (Finset.mem_filter.1 hU).2.2
          · exact rc.four_le_card_Pe hE ei
  have hsum_le : (rc.P.filter rc.inTr).card + (rc.P.filter rc.inIs).card +
      (rc.P.filter rc.isV1).card + PX.card +
      ∑ ei : Fin m, (rc.P.filter (rc.isEdgeOnly ei)).card ≤ 2 ^ (d - 1) :=
    rc.card_buckets_le.trans hPcard
  have hPtr : r + 1 ≤ (rc.P.filter rc.inTr).card := rc.card_Ptr_ge
  have hPis : s ≤ (rc.P.filter rc.inIs).card := rc.card_Pis_ge
  have hPv := rc.card_Pv_ge
  refine ⟨C0 ∪ U.image fun ei => (E.getD ei.val (0, 0)).1, fun v hv =>
    (Finset.mem_union.1 hv).elim (hC0_lt v) fun hvU => by
      obtain ⟨ei, _, rfl⟩ := Finset.mem_image.1 hvU
      have := hE.2 _ ((List.getD_eq_getElem E (0, 0) ei.isLt).symm ▸ List.getElem_mem ei.isLt)
      omega,
    by finset_card [C0, U.image fun ei => (E.getD ei.val (0, 0)).1],
    fun e he => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
      by_cases h1 : E[idx].1 ∈ C0
      · exact Or.inl (Finset.mem_union_left _ h1)
      · by_cases h2 : E[idx].2 ∈ C0
        · exact Or.inr (Finset.mem_union_left _ h2)
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.2
            ⟨⟨idx, hidx⟩, by simp [U, List.getElem?_eq_getElem hidx, h1, h2],
              by simp [List.getElem?_eq_getElem hidx]⟩))⟩

/-- **Main combinatorial equivalence.** For `k ≤ n` and a valid simple edge list `E`,
`reducedMatrix n E k` has deterministic communication complexity at most `reducedDepth n E.length`
if and only if `(n, E)` admits a vertex cover of size at most `k`. -/
theorem ecomplexityFun_reducedMatrix_le_iff
    {n k : ℕ} {E : List (ℕ × ℕ)} (hk : k ≤ n) (hE : ValidEdgeList n E) :
    Protocol.ecomplexityFun (reducedMatrix n E k) ≤ reducedDepth n E.length ↔
      ∃ C : Finset ℕ, (∀ v ∈ C, v < n) ∧ C.card ≤ k ∧ ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C :=
  ⟨exists_cover_of_ecomplexityFun_reducedMatrix_le hk hE,
   fun ⟨_, hCn, hCcard, hCcov⟩ =>
     ecomplexityFun_reducedMatrix_le_of_cover hk hE hCn hCcard hCcov⟩

end Cslib.Complexity.MinCC
