/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Fintype.Sigma
import CslibFrontier.Foundations.Data.Finset.ExpectPi

/-!
# Multilevel Talagrand Functions (`arXiv:2511.04558`)

This module formalizes the `(2 * ℓ)`-level multiplexer trees, multiplexer maps `Γ_M`, multilevel
Talagrand Boolean functions `f_{M, H}`, and the YES and NO distributions `D_yes` and `D_no`
introduced by Chen, Chen, Cui, Pires, and Stockwell [ChenChenCuiPiresStockwell2025, Section 3] to
prove the `Ω(n ^ (1 / 2 - c))` lower bound for adaptive two-sided monotonicity testing.

## Indexing convention

A `(2 * ℓ)`-level complete `N`-ary tree (with `N = 2 ^ r`) has levels `0, 1, ..., 2 * ℓ`. A node
at level `k` is a tuple `u : Fin k → Fin N`, and an edge from level `j` to `j + 1`
(`j : Fin (2 * ℓ)`) is identified by its child endpoint `⟨j, v⟩ : EdgeId N ℓ`. Level `j` in
0-based indexing corresponds to level `j + 1` in the paper:

* Even `j` (paper's odd levels `1, 3, ..., 2ℓ - 1`): `targetBit j = true`, and each edge label
  `M.label e : Fin r → Fin n` represents a positive size-`r` term `T_e(x) = ⋀_m x_{M.label e m}`
  activated when all `r` bits are `true`.
* Odd `j` (paper's even levels `2, 4, ..., 2ℓ`): `targetBit j = false`, and each edge label
  `M.label e : Fin r → Fin n` represents a positive size-`r` clause `C_e(x) = ⋁_m x_{M.label e m}`
  activated (falsified) when all `r` bits are `false`.

## Main definitions

* `Cslib.BitString.NearSqrtMono.NodeId`, `LeafId`, `EdgeId`, `LeafBits`: tree nodes, leaves,
  edges, and leaf bit assignments.
* `Cslib.BitString.NearSqrtMono.targetBit`: parity-determined activation bit (`true` for terms,
  `false` for clauses).
* `Cslib.BitString.NearSqrtMono.MultiplexerTree`: `(2 * ℓ)`-level `2 ^ r`-ary multiplexer tree.
* `Cslib.BitString.NearSqrtMono.edgeActivated`, `activatedChildren`: edge activation and activated
  outgoing children of a node.
* `Cslib.BitString.NearSqrtMono.MultiplexerOutcome`, `StopInfo`, `stopWalk`, `stopInfo`,
  `outcomeOfStop`, `multiplexerMap`: the shared stopping-record walk and projected multiplexer map
  `Γ_M : BitString n → MultiplexerOutcome (2 ^ r) ℓ`.
* `Cslib.BitString.NearSqrtMono.multilevelTalagrand`, `yesInstance`, `noInstance`: truncated
  `(2 * ℓ)`-level Talagrand functions and their YES (constant leaf) and NO (shared-secret
  dictator/anti-dictator leaf) instances.

## Main results

* `Cslib.BitString.NearSqrtMono.multiplexerMap_eq_leaf_iff`: exact characterization of reaching a
  leaf `u` as unique activation at every level along the root-to-`u` path.
* `Cslib.BitString.NearSqrtMono.multiplexerMap_mono_oneStar`,
  `Cslib.BitString.NearSqrtMono.multiplexerMap_mono_leaf`: monotonicity of `Γ_M` under `x ≤ y`
  ([Chen et al., Section 3.1, Lemma 8][ChenChenCuiPiresStockwell2025]).
* `Cslib.BitString.NearSqrtMono.monotone_multilevelTalagrand_of_monotone`,
  `Cslib.BitString.NearSqrtMono.monotone_yesInstance`: every function in the support of `D_yes` is
  monotone ([Chen et al., Section 3.3, Lemma 9][ChenChenCuiPiresStockwell2025]).
* `Cslib.BitString.NearSqrtMono.expect_prod_multiplexerTree`: product factorization of uniform
  expectations across all edges of a multiplexer tree.

## References

* [M. Chen, X. Chen, H. Cui, W. Pires, and J. Stockwell, *Boolean Function Monotonicity Testing
  Requires (Almost) `n ^ (1 / 2)` Queries*][ChenChenCuiPiresStockwell2025]
-/

public section

namespace Cslib.BitString.NearSqrtMono

open Finset Function
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

/-! ### Tree coordinates and edge activation parity -/

/-- A node at level `k` of a complete `N`-ary tree, represented by its root-to-node child
indices. -/
abbrev NodeId (N k : ℕ) : Type := Fin k → Fin N

/-- A leaf at level `2 * ℓ` of a complete `N`-ary tree. -/
abbrev LeafId (N ℓ : ℕ) : Type := NodeId N (2 * ℓ)

/-- A directed edge of a `(2 * ℓ)`-level complete `N`-ary tree, identified by its 0-based edge
level `j : Fin (2 * ℓ)` (from level `j` to `j + 1`) and child node `Fin (j.val + 1) → Fin N`. -/
abbrev EdgeId (N ℓ : ℕ) : Type := Σ j : Fin (2 * ℓ), NodeId N (j.val + 1)

/-- A Boolean bit assignment on all leaves of a `(2 * ℓ)`-level complete `N`-ary tree. -/
abbrev LeafBits (N ℓ : ℕ) : Type := LeafId N ℓ → Bool

/-- Activation target bit at 0-based edge level `j`: `true` on even `j` (positive terms at paper
odd levels `j + 1`) and `false` on odd `j` (positive clauses at paper even levels `j + 1`). -/
@[expose] def targetBit (j : ℕ) : Bool :=
  j % 2 == 0

/-- At level `0`, edges are positive terms (`targetBit 0 = true`). -/
@[simp, scoped grind =]
theorem targetBit_zero : targetBit 0 = true := rfl

/-- At even 0-based level `2 * k`, edges are positive terms (`targetBit (2 * k) = true`). -/
@[simp, scoped grind =]
theorem targetBit_two_mul (k : ℕ) : targetBit (2 * k) = true := by
  simp [targetBit]

/-- At odd 0-based level `2 * k + 1`, edges are positive clauses
(`targetBit (2 * k + 1) = false`). -/
@[simp, scoped grind =]
theorem targetBit_two_mul_add_one (k : ℕ) : targetBit (2 * k + 1) = false := by
  simp [targetBit]

/-- Stepping one level flips the activation target bit between terms and clauses. -/
@[scoped grind =]
theorem targetBit_succ (j : ℕ) : targetBit (j + 1) = !targetBit j := by
  simp only [targetBit]
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> grind

/-! ### Multiplexer trees and uniform product expectations -/

/-- A `(2 * ℓ)`-level multiplexer tree of branching factor `2 ^ r` and term/clause width `r` over
`n`-bit inputs ([Chen et al., Section 3.1][ChenChenCuiPiresStockwell2025]). -/
@[ext]
structure MultiplexerTree (n r ℓ : ℕ) where
  /-- For each tree edge `e`, the ordered `r`-tuple of input coordinates forming its term (when
  `targetBit e.1.val = true`) or clause (when `targetBit e.1.val = false`). -/
  label : EdgeId (2 ^ r) ℓ → Fin r → Fin n
  deriving DecidableEq

/-- Equivalence between `MultiplexerTree n r ℓ` and raw edge-label assignments. -/
def multiplexerTreeEquiv (n r ℓ : ℕ) :
    MultiplexerTree n r ℓ ≃ (EdgeId (2 ^ r) ℓ → Fin r → Fin n) where
  toFun M := M.label
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `multiplexerTreeEquiv` projects the `label` field. -/
@[simp, scoped grind =]
theorem multiplexerTreeEquiv_apply {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) :
    multiplexerTreeEquiv n r ℓ M = M.label := by
  rfl

/-- Applying `(multiplexerTreeEquiv n r ℓ).symm` wraps a raw edge-label assignment. -/
@[simp, scoped grind =]
theorem multiplexerTreeEquiv_symm_apply {n r ℓ : ℕ} (f : EdgeId (2 ^ r) ℓ → Fin r → Fin n) :
    (multiplexerTreeEquiv n r ℓ).symm f = ⟨f⟩ := by
  rfl

instance instFintypeMultiplexerTree (n r ℓ : ℕ) : Fintype (MultiplexerTree n r ℓ) :=
  Fintype.ofEquiv _ (multiplexerTreeEquiv n r ℓ).symm

instance instNonemptyMultiplexerTree {n r ℓ : ℕ} [Nonempty (Fin n)] :
    Nonempty (MultiplexerTree n r ℓ) :=
  ⟨⟨fun _ _ => Classical.arbitrary (Fin n)⟩⟩

/-- Uniform expectation of a product of per-edge functions over `MultiplexerTree n r ℓ` factors
across all tree edges `e : EdgeId (2 ^ r) ℓ`. -/
theorem expect_prod_multiplexerTree {n r ℓ : ℕ}
    (f : EdgeId (2 ^ r) ℓ → (Fin r → Fin n) → ℝ) :
    (𝔼 M : MultiplexerTree n r ℓ, ∏ e : EdgeId (2 ^ r) ℓ, f e (M.label e)) =
      ∏ e : EdgeId (2 ^ r) ℓ, 𝔼 v : Fin r → Fin n, f e v := by
  rw [Fintype.expect_equiv (multiplexerTreeEquiv n r ℓ)
      (fun M => ∏ e : EdgeId (2 ^ r) ℓ, f e (M.label e))
      (fun L => ∏ e : EdgeId (2 ^ r) ℓ, f e (L e))
      (fun _ => rfl)]
  exact (prod_expect f).symm

/-! ### Edge activation and multiplexer map `Γ_M` -/

/-- Edge `e` of multiplexer tree `M` is **activated** by `x` when every coordinate in `M.label e`
takes value `targetBit e.1.val` on `x` (term satisfied on even `e.1`, clause falsified on odd
`e.1`; [Chen et al., Section 3.1, Definition 7][ChenChenCuiPiresStockwell2025]). -/
@[expose] def edgeActivated {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (e : EdgeId (2 ^ r) ℓ)
    (x : BitString n) : Prop :=
  ∀ m : Fin r, x (M.label e m) = targetBit e.1.val

instance instDecidableEdgeActivated {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (e : EdgeId (2 ^ r) ℓ) (x : BitString n) : Decidable (edgeActivated M e x) :=
  inferInstanceAs (Decidable (∀ m : Fin r, x (M.label e m) = targetBit e.1.val))

/-- At a term level (`targetBit e.1.val = true`), edge activation is monotone in `x`. -/
theorem edgeActivated_mono_of_targetBit_true {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    {e : EdgeId (2 ^ r) ℓ} (ht : targetBit e.1.val = true) {x y : BitString n} (hxy : x ≤ y)
    (hx : edgeActivated M e x) : edgeActivated M e y := fun m => by
  have hm : x (M.label e m) = true := (hx m).trans ht
  rw [ht]
  exact le_antisymm (Bool.le_true _) (hm ▸ hxy (M.label e m))

/-- At a clause level (`targetBit e.1.val = false`), edge activation is antitone in `x`. -/
theorem edgeActivated_anti_of_targetBit_false {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    {e : EdgeId (2 ^ r) ℓ} (hf : targetBit e.1.val = false) {x y : BitString n} (hxy : x ≤ y)
    (hy : edgeActivated M e y) : edgeActivated M e x := fun m => by
  have hm : y (M.label e m) = false := (hy m).trans hf
  rw [hf]
  exact le_antisymm (hm ▸ hxy (M.label e m)) (Bool.false_le _)

/-- The outgoing child indices `a : Fin (2 ^ r)` of level-`j` node `u` whose edge `(u, u ∘ a)` is
activated by `x`. -/
@[expose] def activatedChildren {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (j : Fin (2 * ℓ))
    (u : NodeId (2 ^ r) j.val) (x : BitString n) : Finset (Fin (2 ^ r)) :=
  univ.filter fun a => edgeActivated M ⟨j, Fin.snoc u a⟩ x

/-- Membership in `activatedChildren M j u x` is edge activation on child `a`. -/
@[simp, scoped grind =]
theorem mem_activatedChildren {n r ℓ : ℕ} {M : MultiplexerTree n r ℓ} {j : Fin (2 * ℓ)}
    {u : NodeId (2 ^ r) j.val} {x : BitString n} {a : Fin (2 ^ r)} :
    a ∈ activatedChildren M j u x ↔ edgeActivated M ⟨j, Fin.snoc u a⟩ x := by
  simp [activatedChildren]

/-- At a term level, raising `x` to `y ≥ x` can only enlarge `activatedChildren`. -/
theorem activatedChildren_mono_of_targetBit_true {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    {j : Fin (2 * ℓ)} (ht : targetBit j.val = true) (u : NodeId (2 ^ r) j.val)
    {x y : BitString n} (hxy : x ≤ y) :
    activatedChildren M j u x ⊆ activatedChildren M j u y := fun _ ha =>
  mem_activatedChildren.2
    (edgeActivated_mono_of_targetBit_true M ht hxy (mem_activatedChildren.1 ha))

/-- At a clause level, raising `x` to `y ≥ x` can only shrink `activatedChildren`. -/
theorem activatedChildren_anti_of_targetBit_false {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    {j : Fin (2 * ℓ)} (hf : targetBit j.val = false) (u : NodeId (2 ^ r) j.val)
    {x y : BitString n} (hxy : x ≤ y) :
    activatedChildren M j u y ⊆ activatedChildren M j u x := fun _ ha =>
  mem_activatedChildren.2
    (edgeActivated_anti_of_targetBit_false M hf hxy (mem_activatedChildren.1 ha))

/-- Output of the `(2 * ℓ)`-level multiplexer map `Γ_M`
([Chen et al., Section 3.1][ChenChenCuiPiresStockwell2025]): either a fixed Boolean outcome
`zeroStar` (`0*`) or `oneStar` (`1*`), or a reached leaf `u ∈ [2 ^ r] ^ (2 * ℓ)`. -/
inductive MultiplexerOutcome (N ℓ : ℕ) where
  /-- Fixed `false` outcome (`0*`). -/
  | zeroStar
  /-- Fixed `true` outcome (`1*`). -/
  | oneStar
  /-- Leaf `u` reached by a length-`(2 * ℓ)` unique activation path. -/
  | leaf (u : LeafId N ℓ)

instance instDecidableEqMultiplexerOutcome {N ℓ : ℕ} : DecidableEq (MultiplexerOutcome N ℓ)
  | .zeroStar, .zeroStar => isTrue rfl
  | .oneStar, .oneStar => isTrue rfl
  | .leaf u, .leaf v =>
    if h : u = v then isTrue (congrArg MultiplexerOutcome.leaf h)
    else isFalse fun heq => h (MultiplexerOutcome.leaf.inj heq)
  | .zeroStar, .oneStar | .zeroStar, .leaf _ | .oneStar, .zeroStar | .oneStar, .leaf _
  | .leaf _, .zeroStar | .leaf _, .oneStar => isFalse fun h => by cases h

/-- Stronger-oracle stopping information along a single query's unique activation path
([Chen et al., Section 3.4][ChenChenCuiPiresStockwell2025]). -/
inductive StopInfo (N ℓ : ℕ) where
  /-- Case 1: full unique activation path reaches leaf `u`. -/
  | leaf (u : LeafId N ℓ)
  /-- Case 2: unique activation stops at internal node `(j, u)` with `0` activated children. -/
  | zero (j : Fin (2 * ℓ)) (u : NodeId N j.val)
  /-- Case 3: unique activation stops at internal node `(j, u)` with `≥ 2` activated children,
  recording the two smallest activated child indices `a₁ < a₂`. -/
  | multi (j : Fin (2 * ℓ)) (u : NodeId N j.val) (a₁ a₂ : Fin N)

/-- Shared recursive multiplexer walk from level-`k` node `u` with `rem` levels remaining
(`k + rem = 2 * ℓ`): follow the unique activated outgoing edge while one exists, otherwise stop
with `.zero` (no activated children) or `.multi` (recording the two smallest activated children). -/
@[expose] def stopWalk {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    ∀ (rem k : ℕ), k + rem = 2 * ℓ → NodeId (2 ^ r) k → StopInfo (2 ^ r) ℓ
  | 0, k, hk, u => .leaf (u ∘ Fin.cast hk.symm)
  | rem + 1, k, hk, u =>
    let act := activatedChildren M ⟨k, by omega⟩ u x
    if h0 : #act = 0 then
      .zero ⟨k, by omega⟩ u
    else if h1 : #act = 1 then
      stopWalk M x rem (k + 1) (by omega)
        (Fin.snoc u (act.min' (Finset.card_pos.1 (by omega))))
    else
      let a₁ := act.min' (Finset.card_pos.1 (by omega))
      let h2 : (act.erase a₁).Nonempty := Finset.card_pos.1 (by
        rw [card_erase_of_mem (Finset.min'_mem _ _)]
        omega)
      .multi ⟨k, by omega⟩ u a₁ ((act.erase a₁).min' h2)

/-- At the leaf level (`rem = 0`), `stopWalk` immediately returns `.leaf u`. -/
@[simp, scoped grind =]
theorem stopWalk_zero {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n)
    (u : LeafId (2 ^ r) ℓ) :
    stopWalk M x 0 (2 * ℓ) (Nat.add_zero _) u = .leaf u :=
  rfl

/-- Stronger-oracle stopping information `stopInfo M x` of query `x` in tree `M`. -/
@[expose] def stopInfo {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    StopInfo (2 ^ r) ℓ :=
  stopWalk M x (2 * ℓ) 0 (Nat.zero_add _) Fin.elim0

/-- Project a stopping record `StopInfo` to its `MultiplexerOutcome`. -/
@[expose] def outcomeOfStop {N ℓ : ℕ} : StopInfo N ℓ → MultiplexerOutcome N ℓ
  | .leaf u => .leaf u
  | .zero j _ => if targetBit j.val then .zeroStar else .oneStar
  | .multi j _ _ _ => if targetBit j.val then .oneStar else .zeroStar

/-- The `(2 * ℓ)`-level multiplexer map `Γ_M : BitString n → MultiplexerOutcome (2 ^ r) ℓ`
([Chen et al., Section 3.1][ChenChenCuiPiresStockwell2025]), defined as the outcome projection of
the shared traversal `stopInfo M x`. -/
@[expose] def multiplexerMap {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    MultiplexerOutcome (2 ^ r) ℓ :=
  outcomeOfStop (stopInfo M x)

private theorem stopWalk_leaf_prefix {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (x : BitString n) :
    ∀ (rem k : ℕ) (hk : k + rem = 2 * ℓ) (v : NodeId (2 ^ r) k) (w : LeafId (2 ^ r) ℓ),
      outcomeOfStop (stopWalk M x rem k hk v) = .leaf w →
        ∀ i : Fin k, w ⟨i.val, by omega⟩ = v i
  | 0, k, hk, v, w, hw, i => by
    simp only [stopWalk, outcomeOfStop, MultiplexerOutcome.leaf.injEq] at hw
    rw [← hw]
    rfl
  | rem + 1, k, hk, v, w, hw, i => by
    simp only [stopWalk] at hw
    set act := activatedChildren M ⟨k, by omega⟩ v x
    by_cases h0 : #act = 0
    · rw [dite_eq_left h0] at hw
      simp only [outcomeOfStop] at hw
      cases htb : targetBit k <;> simp [htb] at hw
    · rw [dite_eq_right h0] at hw
      by_cases h1 : #act = 1
      · rw [dite_eq_left h1] at hw
        have hi := stopWalk_leaf_prefix M x rem (k + 1) (by omega) _ w hw i.castSucc
        simpa [Fin.snoc_castSucc] using hi
      · rw [dite_eq_right h1] at hw
        simp only [outcomeOfStop] at hw
        cases htb : targetBit k <;> simp [htb] at hw

private theorem stopWalk_eq_leaf_iff {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (x : BitString n) (u : LeafId (2 ^ r) ℓ) :
    ∀ (rem k : ℕ) (hk : k + rem = 2 * ℓ),
      outcomeOfStop (stopWalk M x rem k hk (Fin.take k (by omega) u)) = .leaf u ↔
        ∀ j : Fin (2 * ℓ), k ≤ j.val →
          activatedChildren M j (Fin.take j.val j.isLt.le u) x = {u j}
  | 0, k, hk => by
    have heq : k = 2 * ℓ := by omega
    subst heq
    simp only [Fin.take_eq_self, stopWalk_zero, outcomeOfStop, true_iff]
    intro j hj
    omega
  | rem + 1, k, hk => by
    have hlt : k < 2 * ℓ := by omega
    simp only [stopWalk]
    set act := activatedChildren M ⟨k, hlt⟩ (Fin.take k (by omega) u) x
    constructor
    · intro hwalk
      by_cases h0 : #act = 0
      · rw [dite_eq_left h0] at hwalk
        simp only [outcomeOfStop] at hwalk
        cases htb : targetBit k <;> simp [htb] at hwalk
      · rw [dite_eq_right h0] at hwalk
        by_cases h1 : #act = 1
        · rw [dite_eq_left h1] at hwalk
          set a := act.min' (Finset.card_pos.1 (by omega))
          have hact_eq : act = {a} := by
            obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
            have ha_mem : a ∈ act := Finset.min'_mem _ _
            have hab : a = b := Finset.mem_singleton.1 (hb ▸ ha_mem)
            rw [hb, hab]
          have hwalk_u : a = u ⟨k, hlt⟩ := by
            have hlast := stopWalk_leaf_prefix M x rem (k + 1) (by omega)
              (Fin.snoc (Fin.take k (by omega) u) a) u hwalk (Fin.last k)
            simpa [Fin.snoc_last] using hlast.symm
          rw [hwalk_u, ← Fin.take_succ_eq_snoc k hlt u] at hwalk
          have hrest := (stopWalk_eq_leaf_iff M x u rem (k + 1) (by omega)).1 hwalk
          intro j hj
          rcases eq_or_lt_of_le hj with hjk | hjk
          · have hjeq : j = ⟨k, hlt⟩ := Fin.ext hjk.symm
            subst hjeq
            simpa [hwalk_u] using hact_eq
          · exact hrest j hjk
        · rw [dite_eq_right h1] at hwalk
          simp only [outcomeOfStop] at hwalk
          cases htb : targetBit k <;> simp [htb] at hwalk
    · intro hall
      have hk_act : act = {u ⟨k, hlt⟩} := hall ⟨k, hlt⟩ le_rfl
      have hcard1 : #act = 1 := by rw [hk_act, card_singleton]
      rw [dite_eq_right (by omega : #act ≠ 0), dite_eq_left hcard1]
      have hmin : act.min' (Finset.card_pos.1 (by omega)) = u ⟨k, hlt⟩ :=
        Finset.mem_singleton.1 (hk_act ▸ Finset.min'_mem _ _)
      rw [hmin, ← Fin.take_succ_eq_snoc k hlt u]
      exact (stopWalk_eq_leaf_iff M x u rem (k + 1) (by omega)).2 fun j hj =>
        hall j (Nat.le_of_succ_le hj)

/-- `Γ_M(x)` reaches leaf `u` iff at every level `j`, the `j`-th child `u j` is the unique
activated outgoing edge from `Fin.take j.val _ u`. -/
theorem multiplexerMap_eq_leaf_iff {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n)
    (u : LeafId (2 ^ r) ℓ) :
    multiplexerMap M x = .leaf u ↔
      ∀ j : Fin (2 * ℓ), activatedChildren M j (Fin.take j.val j.isLt.le u) x = {u j} := by
  have h := stopWalk_eq_leaf_iff M x u (2 * ℓ) 0 (Nat.zero_add _)
  simpa [multiplexerMap, stopInfo, Fin.take_zero] using h

private theorem stopWalk_step_mono_false {N ℓ : ℕ}
    {ax ay : Finset (Fin N)} (hsub : ay ⊆ ax)
    {fx fy : Fin N → MultiplexerOutcome N ℓ}
    (hrec : ∀ a, (fx a = .oneStar → fy a = .oneStar) ∧
      ∀ w, fx a = .leaf w → fy a = .leaf w ∨ fy a = .oneStar) :
    let ox : MultiplexerOutcome N ℓ :=
      if _h0 : #ax = 0 then .oneStar
      else if _h1 : #ax = 1 then fx (ax.min' (Finset.card_pos.1 (by omega)))
      else .zeroStar
    let oy : MultiplexerOutcome N ℓ :=
      if _h0 : #ay = 0 then .oneStar
      else if _h1 : #ay = 1 then fy (ay.min' (Finset.card_pos.1 (by omega)))
      else .zeroStar
    (ox = .oneStar → oy = .oneStar) ∧
      ∀ w, ox = .leaf w → oy = .leaf w ∨ oy = .oneStar := by
  dsimp only
  have hcard : #ay ≤ #ax := Finset.card_le_card hsub
  by_cases hx0 : #ax = 0
  · have hy0 : #ay = 0 := by omega
    simp [hx0, hy0]
  · by_cases hx1 : #ax = 1
    · rw [dite_eq_right hx0, dite_eq_left hx1]
      by_cases hy0 : #ay = 0
      · simp [hy0]
      · have hy1 : #ay = 1 := by omega
        have heq : ay = ax := Finset.eq_of_subset_of_card_le hsub (by omega)
        subst heq
        rw [dite_eq_right hy0, dite_eq_left hy1]
        exact hrec _
    · rw [dite_eq_right hx0, dite_eq_right hx1]
      simp

private theorem stopWalk_step_mono_true {N ℓ : ℕ}
    {ax ay : Finset (Fin N)} (hsub : ax ⊆ ay)
    {fx fy : Fin N → MultiplexerOutcome N ℓ}
    (hrec : ∀ a, (fx a = .oneStar → fy a = .oneStar) ∧
      ∀ w, fx a = .leaf w → fy a = .leaf w ∨ fy a = .oneStar) :
    let ox : MultiplexerOutcome N ℓ :=
      if _h0 : #ax = 0 then .zeroStar
      else if _h1 : #ax = 1 then fx (ax.min' (Finset.card_pos.1 (by omega)))
      else .oneStar
    let oy : MultiplexerOutcome N ℓ :=
      if _h0 : #ay = 0 then .zeroStar
      else if _h1 : #ay = 1 then fy (ay.min' (Finset.card_pos.1 (by omega)))
      else .oneStar
    (ox = .oneStar → oy = .oneStar) ∧
      ∀ w, ox = .leaf w → oy = .leaf w ∨ oy = .oneStar := by
  dsimp only
  have hcard : #ax ≤ #ay := Finset.card_le_card hsub
  by_cases hx0 : #ax = 0
  · simp [hx0]
  · by_cases hx1 : #ax = 1
    · rw [dite_eq_right hx0, dite_eq_left hx1]
      have hy0 : #ay ≠ 0 := by omega
      rw [dite_eq_right hy0]
      by_cases hy1 : #ay = 1
      · have heq : ax = ay := Finset.eq_of_subset_of_card_le hsub (by omega)
        subst heq
        rw [dite_eq_left hy1]
        exact hrec _
      · rw [dite_eq_right hy1]
        simp
    · have hy0 : #ay ≠ 0 := by omega
      have hy1 : #ay ≠ 1 := by omega
      simp [hx0, hx1, hy0, hy1]

private theorem stopWalk_mono {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    {x y : BitString n} (hxy : x ≤ y) :
    ∀ (rem k : ℕ) (hk : k + rem = 2 * ℓ) (u : NodeId (2 ^ r) k),
      (outcomeOfStop (stopWalk M x rem k hk u) = .oneStar →
        outcomeOfStop (stopWalk M y rem k hk u) = .oneStar) ∧
      (∀ w, outcomeOfStop (stopWalk M x rem k hk u) = .leaf w →
        outcomeOfStop (stopWalk M y rem k hk u) = .leaf w ∨
          outcomeOfStop (stopWalk M y rem k hk u) = .oneStar)
  | 0, k, hk, u => by
    simp only [stopWalk, outcomeOfStop, reduceCtorEq, false_implies, true_and]
    intro w hw
    exact Or.inl hw
  | rem + 1, k, hk, u => by
    have hlt : k < 2 * ℓ := by omega
    have hrec : ∀ a : Fin (2 ^ r),
        (outcomeOfStop (stopWalk M x rem (k + 1) (by omega) (Fin.snoc u a)) = .oneStar →
          outcomeOfStop (stopWalk M y rem (k + 1) (by omega) (Fin.snoc u a)) = .oneStar) ∧
        ∀ w, outcomeOfStop (stopWalk M x rem (k + 1) (by omega) (Fin.snoc u a)) = .leaf w →
          outcomeOfStop (stopWalk M y rem (k + 1) (by omega) (Fin.snoc u a)) = .leaf w ∨
            outcomeOfStop (stopWalk M y rem (k + 1) (by omega) (Fin.snoc u a)) = .oneStar :=
      fun a => stopWalk_mono M hxy rem (k + 1) (by omega) (Fin.snoc u a)
    have hunfold : ∀ z : BitString n,
        outcomeOfStop (stopWalk M z (rem + 1) k hk u) =
          let act := activatedChildren M ⟨k, hlt⟩ u z
          if _h0 : #act = 0 then (if targetBit k then .zeroStar else .oneStar)
          else if _h1 : #act = 1 then
            outcomeOfStop (stopWalk M z rem (k + 1) (by omega)
              (Fin.snoc u (act.min' (Finset.card_pos.1 (by omega)))))
          else (if targetBit k then .oneStar else .zeroStar) := fun z => by
      simp only [stopWalk]
      set act := activatedChildren M ⟨k, hlt⟩ u z
      by_cases h0 : #act = 0
      · rw [dite_eq_left h0, dite_eq_left h0]; rfl
      · rw [dite_eq_right h0, dite_eq_right h0]
        by_cases h1 : #act = 1
        · rw [dite_eq_left h1, dite_eq_left h1]
        · rw [dite_eq_right h1, dite_eq_right h1]; rfl
    rw [hunfold x, hunfold y]
    cases htb : targetBit k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact stopWalk_step_mono_false
        (activatedChildren_anti_of_targetBit_false M (j := ⟨k, hlt⟩) htb u hxy) hrec
    · simp only [↓reduceIte]
      exact stopWalk_step_mono_true
        (activatedChildren_mono_of_targetBit_true M (j := ⟨k, hlt⟩) htb u hxy) hrec

/-- **Monotonicity of `Γ_M` on `1*`** ([Chen et al., Section 3.1, Lemma
8][ChenChenCuiPiresStockwell2025]): if `x ≤ y` and `Γ_M(x) = 1*`, then `Γ_M(y) = 1*`. -/
theorem multiplexerMap_mono_oneStar {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    {x y : BitString n} (hxy : x ≤ y) (hx : multiplexerMap M x = .oneStar) :
    multiplexerMap M y = .oneStar :=
  (stopWalk_mono M hxy (2 * ℓ) 0 (Nat.zero_add _) Fin.elim0).1 hx

/-- **Monotonicity of `Γ_M` on leaves** ([Chen et al., Section 3.1, Lemma
8][ChenChenCuiPiresStockwell2025]): if `x ≤ y` and `Γ_M(x) = u`, then either `Γ_M(y) = u` or
`Γ_M(y) = 1*`. -/
theorem multiplexerMap_mono_leaf {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    {x y : BitString n} (hxy : x ≤ y) {u : LeafId (2 ^ r) ℓ}
    (hx : multiplexerMap M x = .leaf u) :
    multiplexerMap M y = .leaf u ∨ multiplexerMap M y = .oneStar :=
  (stopWalk_mono M hxy (2 * ℓ) 0 (Nat.zero_add _) Fin.elim0).2 u hx

/-! ### Multilevel Talagrand functions and the YES / NO distributions -/

/-- A bit string `x : BitString n` lies in the **middle band** of radius `r` when
`n / 2 - r ≤ weight x ≤ n / 2 + r`. -/
@[expose] def inMiddleBand (n r : ℕ) (x : BitString n) : Prop :=
  n / 2 - r ≤ weight x ∧ weight x ≤ n / 2 + r

instance instDecidableInMiddleBand (n r : ℕ) (x : BitString n) :
    Decidable (inMiddleBand n r x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The `(2 * ℓ)`-level Talagrand Boolean function `f_{M, H}` truncated outside the middle band
`[n / 2 - r, n / 2 + r]` ([Chen et al., Section 3.2][ChenChenCuiPiresStockwell2025]). -/
@[expose] def multilevelTalagrand {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) (x : BitString n) : Bool :=
  if n / 2 + r < weight x then true
  else if weight x < n / 2 - r then false
  else
    match multiplexerMap M x with
    | .zeroStar => false
    | .oneStar => true
    | .leaf u => H u x

/-- Above the middle band, `multilevelTalagrand M H` always outputs `true`. -/
@[simp, scoped grind =]
theorem multilevelTalagrand_of_gt {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) {x : BitString n} (hx : n / 2 + r < weight x) :
    multilevelTalagrand M H x = true := by
  simp [multilevelTalagrand, hx]

/-- Below the middle band, `multilevelTalagrand M H` always outputs `false`. -/
@[simp, scoped grind =]
theorem multilevelTalagrand_of_lt {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) {x : BitString n} (hx : weight x < n / 2 - r) :
    multilevelTalagrand M H x = false := by
  have hng : ¬ n / 2 + r < weight x := by omega
  simp [multilevelTalagrand, hng, hx]

/-- Inside the middle band, `multilevelTalagrand M H` follows `multiplexerMap M x`. -/
@[scoped grind =]
theorem multilevelTalagrand_of_inMiddleBand {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) {x : BitString n} (hx : inMiddleBand n r x) :
    multilevelTalagrand M H x =
      match multiplexerMap M x with
      | .zeroStar => false
      | .oneStar => true
      | .leaf u => H u x := by
  have h1 : ¬ n / 2 + r < weight x := by have := hx.2; omega
  have h2 : ¬ weight x < n / 2 - r := by have := hx.1; omega
  simp [multilevelTalagrand, h1, h2]

/-- YES-distribution leaf functions: leaf `u` is the constant Boolean function `c u`
([Chen et al., Section 3.3][ChenChenCuiPiresStockwell2025]). -/
@[expose] def yesLeafFn {n r ℓ : ℕ} (c : LeafBits (2 ^ r) ℓ) :
    LeafId (2 ^ r) ℓ → BitString n → Bool :=
  fun u _ => c u

/-- NO-distribution leaf functions for shared secret coordinate `s : Fin n` and leaf orientations
`b : LeafBits (2 ^ r) ℓ`: leaf `u` is the dictator `x s` when `b u = false` and the anti-dictator
`!x s` when `b u = true` ([Chen et al., Section 3.3][ChenChenCuiPiresStockwell2025]). -/
@[expose] def noLeafFn {n r ℓ : ℕ} (s : Fin n) (b : LeafBits (2 ^ r) ℓ) :
    LeafId (2 ^ r) ℓ → BitString n → Bool :=
  fun u x => xor (x s) (b u)

/-- Evaluating `yesLeafFn c` at leaf `u` and input `x` returns `c u`. -/
@[simp, scoped grind =]
theorem yesLeafFn_apply {n r ℓ : ℕ} (c : LeafBits (2 ^ r) ℓ) (u : LeafId (2 ^ r) ℓ)
    (x : BitString n) : yesLeafFn c u x = c u :=
  rfl

/-- Evaluating `noLeafFn s b` at leaf `u` and input `x` returns `xor (x s) (b u)`. -/
@[simp, scoped grind =]
theorem noLeafFn_apply {n r ℓ : ℕ} (s : Fin n) (b : LeafBits (2 ^ r) ℓ) (u : LeafId (2 ^ r) ℓ)
    (x : BitString n) : noLeafFn s b u x = xor (x s) (b u) :=
  rfl

/-- A sample function `f_{M, H}` from the YES distribution `D_yes`
([Chen et al., Section 3.3][ChenChenCuiPiresStockwell2025]). -/
@[expose] def yesInstance {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (c : LeafBits (2 ^ r) ℓ) : BitString n → Bool :=
  multilevelTalagrand M (yesLeafFn c)

/-- A sample function `f_{M, H}` from the NO distribution `D_no`
([Chen et al., Section 3.3][ChenChenCuiPiresStockwell2025]). -/
@[expose] def noInstance {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (s : Fin n)
    (b : LeafBits (2 ^ r) ℓ) : BitString n → Bool :=
  multilevelTalagrand M (noLeafFn s b)

/-- Every `(2 * ℓ)`-level Talagrand function whose leaf functions are monotone is itself
monotone. -/
theorem monotone_multilevelTalagrand_of_monotone {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    {H : LeafId (2 ^ r) ℓ → BitString n → Bool} (hH : ∀ u, Monotone (H u)) :
    Monotone (multilevelTalagrand M H) := by
  intro x y hxy
  rw [Bool.le_iff_imp]
  intro hx
  have hw : weight x ≤ weight y := monotone_weight hxy
  by_cases hxhi : n / 2 + r < weight x
  · exact multilevelTalagrand_of_gt M H (lt_of_lt_of_le hxhi hw)
  · by_cases hxlo : weight x < n / 2 - r
    · rw [multilevelTalagrand_of_lt M H hxlo] at hx
      exact absurd hx (by decide)
    · have hxm : inMiddleBand n r x := ⟨by omega, by omega⟩
      rw [multilevelTalagrand_of_inMiddleBand M H hxm] at hx
      by_cases hyhi : n / 2 + r < weight y
      · exact multilevelTalagrand_of_gt M H hyhi
      · have hym : inMiddleBand n r y := ⟨by omega, by omega⟩
        rw [multilevelTalagrand_of_inMiddleBand M H hym]
        cases hgx : multiplexerMap M x with
        | zeroStar =>
          simp [hgx] at hx
        | oneStar =>
          rw [multiplexerMap_mono_oneStar M hxy hgx]
        | leaf u =>
          simp only [hgx] at hx
          rcases multiplexerMap_mono_leaf M hxy hgx with hgy | hgy
          · rw [hgy]
            exact Bool.le_iff_imp.1 (hH u hxy) hx
          · rw [hgy]

/-- **Every function in the support of `D_yes` is monotone**
([Chen et al., Section 3.3, Lemma 9][ChenChenCuiPiresStockwell2025]). -/
theorem monotone_yesInstance {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (c : LeafBits (2 ^ r) ℓ) : Monotone (yesInstance M c) :=
  monotone_multilevelTalagrand_of_monotone M fun _ => monotone_const

/-! ### Concrete executable sanity checks -/

private def sampleTree : MultiplexerTree 4 1 1 where
  label e _ :=
    if e.1.val = 0 then
      if e.2 (Fin.last e.1.val) = 0 then 0 else 2
    else
      if e.2 (Fin.last e.1.val) = 0 then 3 else 0

private example :
    multiplexerMap sampleTree ![false, false, false, false] = .zeroStar ∧
    multiplexerMap sampleTree ![true, false, true, false] = .oneStar ∧
    multiplexerMap sampleTree ![true, false, false, false] = .leaf ![0, 0] := by
  decide

private example :
    (![true, false, false, false] : BitString 4) ≤ ![true, true, false, false] ∧
    noInstance sampleTree 1 (fun _ => true) ![true, false, false, false] = true ∧
    noInstance sampleTree 1 (fun _ => true) ![true, true, false, false] = false := by
  refine ⟨fun i => ?_, by decide, by decide⟩
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> simp_all

-- Boundary check for `stopInfo` / `multiplexerMap` when `#act ≥ 3`:
-- activated children `{1, 3, 5}` record the two smallest (`a₁ = 1`, `a₂ = 3`) in `.multi`
-- and project to `.oneStar`.
private def multiSampleTree : MultiplexerTree 2 3 1 where
  label e _ :=
    if e.1.val = 0 ∧
        (e.2 ⟨0, Nat.zero_lt_succ _⟩ = (1 : Fin 8) ∨
          e.2 ⟨0, Nat.zero_lt_succ _⟩ = (3 : Fin 8) ∨
          e.2 ⟨0, Nat.zero_lt_succ _⟩ = (5 : Fin 8)) then
      (0 : Fin 2)
    else
      (1 : Fin 2)

private example :
    activatedChildren multiSampleTree ⟨0, by decide⟩ Fin.elim0 ![true, false] = {1, 3, 5} ∧
    stopInfo multiSampleTree ![true, false] = .multi ⟨0, by decide⟩ Fin.elim0 1 3 ∧
    multiplexerMap multiSampleTree ![true, false] = .oneStar := by
  have hact :
      activatedChildren multiSampleTree ⟨0, by decide⟩ Fin.elim0 ![true, false] = {1, 3, 5} := by
    decide
  have hstop : stopInfo multiSampleTree ![true, false] = .multi ⟨0, by decide⟩ Fin.elim0 1 3 := by
    change stopWalk multiSampleTree ![true, false] 2 0 (Nat.zero_add _) Fin.elim0 = _
    unfold stopWalk
    simp only [hact]
    rw [dite_eq_right (by decide), dite_eq_right (by decide)]
    rfl
  exact ⟨hact, hstop, by simp [multiplexerMap, hstop, outcomeOfStop]⟩

end Cslib.BitString.NearSqrtMono
