/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Computability.Circuit.Monotone.Spira
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Monotone Depth Lower Bounds for Clique and Clique–Coloring Separators

This module adapts the randomized Karchmer–Wigderson reduction method of Raz and Wigderson
[RazWigderson1992] from Set Disjointness to the clique–coloring separation problem, proving linear
monotone Karchmer–Wigderson communication, monotone formula depth, and monotone circuit depth lower
bounds — together with exponential `2 ^ Ω(min(k, n - k))` monotone formula leaf- and gate-size
lower bounds via Spira balancing [Spira1971], [Wegener1983] — for `Cslib.Circuits.clique n k`
across the full range `k ≤ n` and for arbitrary separators
`Cslib.Circuits.Clique.Separates k (k - 1) f` when `2 * k ≤ n + 2`.

## Proof overview

1. **Three-cycle public-coin reduction**
   (`ecomplexityFun_disjointness_le_mul_ecomplexity_of_separates`):
   Set `m = k - 2` with `2 * m + 2 ≤ n` and `4 ≤ n`. Fix distinguished vertices `u* = 0`, `a₀ = 1`,
   and `m` disjoint pairs `(a_j, c_j) = (2 j + 2, 2 j + 3)`. Given `x, y : BitString m`, Alice
   forms the `(m + 2)`-clique on `{u*, a₀} ∪ {if x j then a_j else c_j}`, and Bob forms the
   complete multipartite graph of the `(m + 1)`-coloring sending `u*, a₀` (and every `a_j` with
   `y j = true`, plus unused vertices) to color `0`, and sending `c_j` (and every `a_j` with
   `y j = false`) to color `j + 1`. After applying a uniformly random vertex permutation
   `σ : Equiv.Perm (Fin n)` from the public coin, the players run a monotone Karchmer–Wigderson
   protocol `p` for `f` and output `true` iff the returned edge is `{σ u*, σ a₀}`:
   * if `disjointness x y = true`, `{u*, a₀}` is the unique monochromatic pair inside Alice's
     clique, so the protocol outputs `true` with probability `1`;
   * if `x j = y j = true`, the 3-cycle `τ = (u*, a₀, a_j)` preserves both Alice's clique and
     Bob's coloring while partitioning `{σ u*, σ a₀}` into three disjoint coset translates, so
     the protocol outputs `true` with probability at most `1 / 3` (with zero extra communication).
   Repeating `r` independent runs gives one-sided error `3 ^ (-r)` and depth at most `r * p.depth`.
2. **Disjointness lower bound**
   (`le_mul_ecomplexity_of_separates`, `le_mul_ecomplexity_clique_add`):
   Taking `r = 4` (`3 ^ (-4) = 1 / 81 ≤ 1 / 64`) and combining with the Kalyanasundaram–Schnitger /
   Razborov public-coin Set Disjointness lower bound
   (`PublicCoin.le_mul_ecomplexityFun_disjointness_add_of_le`) yields
   `(k : ℕ∞) ≤ 2 ^ 11 * ecomplexity + (2 ^ 12 + 2)` whenever `2 * k ≤ n + 2`.
3. **Apex projection to all `k ≤ n` (`min_le_mul_ecomplexity_clique_add`):**
   Adding `t` universal apex vertices realizes `clique n k` as a monotone projection of
   `clique (n + t) (k + t)`. For `n + 2 < 2 * k` and `k ≤ n`, setting `n₀ = 2 (n - k) + 2` and
   `k₀ = n - k + 2` transfers the bound to give `Ω(min(k, n - k + 2))`.
4. **Monotone formula depth, circuit depth, and formula size:** Via Karchmer–Wigderson equivalence
   [KarchmerWigderson1990], circuit unfolding (`Monotone.eformulaDepth_le_circuit_depth`), and
   monotone Spira balancing [Spira1971], [Wegener1983]
   (`Monotone.two_pow_lt_leafSize_of_eformulaDepth`), these bounds transfer directly to
   `Monotone.eformulaDepth`, `Circuit.depth`, `Formula.leafSize`, and `Formula.size` (in particular
   `Ω(n)` monotone depth and `2 ^ Ω(n)` monotone formula size for half-size clique
   `clique n (n / 2)`).

## Main results

* `Cslib.Circuits.ecomplexityFun_disjointness_le_mul_ecomplexity_of_separates`: `r`-round one-sided
  public-coin reduction from `disjointness` on `k - 2` bits to the monotone KW game of any
  `Clique.Separates k (k - 1) f` (`2 * k ≤ n + 2`).
* `Cslib.Circuits.le_mul_ecomplexity_of_separates`, `Cslib.Circuits.le_mul_ecomplexity_clique_add`,
  `Cslib.Circuits.min_le_mul_ecomplexity_clique_add`: monotone KW lower bounds.
* `Cslib.Circuits.Monotone.le_mul_eformulaDepth_of_separates`,
  `Cslib.Circuits.Monotone.le_mul_depth_circuit_of_separates`: monotone formula and circuit depth
  lower bounds for any clique–coloring separator (`2 * k ≤ n + 2`).
* `Cslib.Circuits.Monotone.min_le_mul_eformulaDepth_clique_add`,
  `Cslib.Circuits.Monotone.min_le_mul_depth_circuit_clique_add`,
  `Cslib.Circuits.Monotone.le_mul_depth_circuit_clique_half_add`: monotone formula and circuit
  depth lower bounds for `clique n k` (`k ≤ n`) and `clique n (n / 2)`.
* `Cslib.Circuits.Monotone.two_pow_lt_leafSize_of_separates`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_clique`,
  `Cslib.Circuits.Monotone.two_pow_le_size_clique`: exponential monotone formula leaf- and
  gate-size lower bounds.

## References

* [M. Karchmer, A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [R. Raz, A. Wigderson, *Monotone circuits for matching require linear depth*][RazWigderson1992]
* [B. Kalyanasundaram, G. Schnitger, *The probabilistic communication complexity of set
  intersection*][KalyanasundaramSchnitger1992]
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [I. Wegener, *Relating monotone formula size and monotone depth of Boolean
  functions*][Wegener1983]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits

open Cslib.BitString.Graph Cslib.Circuits.Clique Cslib.Communication Cslib.Probability Finset

/-! ### Gadgets and 3-cycle symmetry for the clique–coloring reduction -/

section Gadget

variable {n m : ℕ}

/-- Distinguished vertex `u*` (index `0`). -/
private def rwU (hn : 4 ≤ n) : Fin n := ⟨0, by omega⟩

/-- Distinguished vertex `a₀` (index `1`). -/
private def rwA0 (hn : 4 ≤ n) : Fin n := ⟨1, by omega⟩

/-- Gadget vertex `a_j` (index `2 * j + 2`). -/
private def rwA (hmn : 2 * m + 2 ≤ n) (j : Fin m) : Fin n := ⟨2 * j.val + 2, by omega⟩

/-- Gadget vertex `c_j` (index `2 * j + 3`). -/
private def rwC (hmn : 2 * m + 2 ≤ n) (j : Fin m) : Fin n := ⟨2 * j.val + 3, by omega⟩

private theorem rwU_ne_rwA0 (hn : 4 ≤ n) : rwU hn ≠ rwA0 hn :=
  Fin.ne_of_val_ne (by dsimp [rwU, rwA0]; omega)

private theorem rwU_ne_rwA (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) (j : Fin m) :
    rwU hn ≠ rwA hmn j :=
  Fin.ne_of_val_ne (by dsimp [rwU, rwA]; omega)

private theorem rwA0_ne_rwA (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) (j : Fin m) :
    rwA0 hn ≠ rwA hmn j :=
  Fin.ne_of_val_ne (by dsimp [rwA0, rwA]; omega)

/-- Alice's `(m + 2)`-element clique set encoding `x : BitString m`. -/
private def rwAliceSet (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) (x : BitString m) : Finset (Fin n) :=
  insert (rwU hn) (insert (rwA0 hn)
    (univ.image fun j : Fin m => if x j then rwA hmn j else rwC hmn j))

private theorem card_rwAliceSet (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) (x : BitString m) :
    #(rwAliceSet hn hmn x) = m + 2 := by
  set img := univ.image fun j : Fin m => if x j then rwA hmn j else rwC hmn j
  have hinj : Function.Injective fun j : Fin m => if x j then rwA hmn j else rwC hmn j := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    split_ifs at hv <;> simp only [rwA, rwC] at hv <;> exact Fin.ext (by omega)
  have hnot : ∀ v : Fin n, v.val < 2 → v ∉ img := fun v hv hm => by
    obtain ⟨j, -, hj⟩ := mem_image.mp hm
    have hval := congrArg Fin.val hj
    split_ifs at hval <;> simp only [rwA, rwC] at hval <;> omega
  rw [rwAliceSet,
    card_insert_of_notMem (by
      simp only [mem_insert, not_or]
      exact ⟨rwU_ne_rwA0 hn, hnot _ (by simp [rwU])⟩),
    card_insert_of_notMem (hnot _ (by simp [rwA0])),
    card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Bob's `(m + 1)`-coloring encoding `y : BitString m`: `u*`, `a₀`, vertices `a_j` with
`y j = true`, and unused vertices get color `0`; `c_j` and vertices `a_j` with `y j = false` get
color `j + 1`. -/
private def rwBobColor (y : BitString m) (v : Fin n) : Fin (m + 1) :=
  if hv2 : v.val < 2 then ⟨0, by omega⟩
  else if hvm : v.val < 2 * m + 2 then
    let j : Fin m := ⟨(v.val - 2) / 2, by omega⟩
    if (v.val - 2) % 2 = 0 then
      if y j then ⟨0, by omega⟩ else ⟨j.val + 1, by omega⟩
    else ⟨j.val + 1, by omega⟩
  else ⟨0, by omega⟩

private theorem rwBobColor_u (hn : 4 ≤ n) (y : BitString m) :
    (rwBobColor y (rwU hn)).val = 0 := by
  simp [rwBobColor, rwU]

private theorem rwBobColor_a0 (hn : 4 ≤ n) (y : BitString m) :
    (rwBobColor y (rwA0 hn)).val = 0 := by
  simp [rwBobColor, rwA0]

private theorem rwBobColor_a (hmn : 2 * m + 2 ≤ n) (y : BitString m) (j : Fin m) :
    (rwBobColor y (rwA hmn j)).val = if y j then 0 else j.val + 1 := by
  have h₄ : (⟨(2 * j.val + 2 - 2) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
  simp only [rwBobColor, rwA, show ¬(2 * j.val + 2 < 2) by omega,
    show 2 * j.val + 2 < 2 * m + 2 by omega, show (2 * j.val + 2 - 2) % 2 = 0 by omega,
    ↓reduceDIte, ↓reduceIte, h₄]
  cases y j <;> simp

private theorem rwBobColor_c (hmn : 2 * m + 2 ≤ n) (y : BitString m) (j : Fin m) :
    (rwBobColor y (rwC hmn j)).val = j.val + 1 := by
  simp only [rwBobColor, rwC, show ¬(2 * j.val + 3 < 2) by omega,
    show 2 * j.val + 3 < 2 * m + 2 by omega, show ¬((2 * j.val + 3 - 2) % 2 = 0) by omega,
    ↓reduceDIte, ↓reduceIte]
  omega

/-- When `disjointness x y = true`, `{u*, a₀}` is the unique monochromatic pair inside
`rwAliceSet hn hmn x` under `rwBobColor y`. -/
private theorem rw_unique_mono_of_disjoint (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    {x y : BitString m} (hdisj : disjointness x y = true) {u v : Fin n} (huv : u ≠ v)
    (hu : u ∈ rwAliceSet hn hmn x) (hv : v ∈ rwAliceSet hn hmn x)
    (hcol : rwBobColor y u = rwBobColor y v) :
    ({u, v} : Finset (Fin n)) = {rwU hn, rwA0 hn} := by
  have hdisj' : ∀ j : Fin m, ¬(x j = true ∧ y j = true) := fun j ⟨hx, hy⟩ => by
    simp only [disjointness, decide_eq_true_eq] at hdisj
    simpa [hx, hy] using hdisj j
  have hcv : (rwBobColor y u).val = (rwBobColor y v).val := congrArg Fin.val hcol
  have helim : ∀ w ∈ rwAliceSet hn hmn x,
      w = rwU hn ∨ w = rwA0 hn ∨ ∃ j : Fin m, (rwBobColor y w).val = j.val + 1 ∧
        w = if x j then rwA hmn j else rwC hmn j := fun w hw => by
    simp only [rwAliceSet, mem_insert, mem_image, mem_univ, true_and] at hw
    rcases hw with rfl | rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨j, ?_, rfl⟩)
      cases hx : x j
      · simp [rwBobColor_c]
      · simp [rwBobColor_a, Bool.eq_false_iff.mpr fun hy => hdisj' j ⟨hx, hy⟩]
  have hu0 := rwBobColor_u hn y
  have ha0 := rwBobColor_a0 hn y
  rcases helim u hu with rfl | rfl | ⟨j₁, hj₁, rfl⟩ <;>
    rcases helim v hv with rfl | rfl | ⟨j₂, hj₂, rfl⟩
  all_goals first
    | rfl
    | exact pair_comm _ _
    | omega
    | exact (huv ((Fin.ext (by omega) : j₁ = j₂) ▸ rfl)).elim

/-- The 3-cycle `(u*, a₀, a_j)` sending `u* ↦ a₀ ↦ a_j ↦ u*` and fixing all other vertices. -/
private def rwCycle3 (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) (j : Fin m) : Equiv.Perm (Fin n) :=
  Equiv.swap (rwU hn) (rwA0 hn) * Equiv.swap (rwA0 hn) (rwA hmn j)

private theorem rwCycle3_u (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) (j : Fin m) :
    rwCycle3 hn hmn j (rwU hn) = rwA0 hn := by
  simp [rwCycle3, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (rwU_ne_rwA0 hn) (rwU_ne_rwA hn hmn j)]

private theorem rwCycle3_a0 (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) (j : Fin m) :
    rwCycle3 hn hmn j (rwA0 hn) = rwA hmn j := by
  simp [rwCycle3, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (rwU_ne_rwA hn hmn j).symm (rwA0_ne_rwA hn hmn j).symm]

private theorem rwCycle3_a (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) (j : Fin m) :
    rwCycle3 hn hmn j (rwA hmn j) = rwU hn := by
  simp [rwCycle3, Equiv.Perm.mul_apply]

private theorem rwCycle3_of_ne (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) (j : Fin m) {v : Fin n}
    (hu : v ≠ rwU hn) (ha0 : v ≠ rwA0 hn) (haj : v ≠ rwA hmn j) :
    rwCycle3 hn hmn j v = v := by
  simp [rwCycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha0 haj,
    Equiv.swap_apply_of_ne_of_ne hu ha0]

private theorem map_rwCycle3_rwAliceSet (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) {x : BitString m}
    {j : Fin m} (hx : x j = true) :
    (rwAliceSet hn hmn x).map (rwCycle3 hn hmn j).toEmbedding = rwAliceSet hn hmn x := by
  refine eq_of_subset_of_card_le (fun w hw => ?_) (by simp)
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
  change rwCycle3 hn hmn j v ∈ rwAliceSet hn hmn x
  rcases eq_or_ne v (rwU hn) with rfl | h₁
  · exact (rwCycle3_u hn hmn j).symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  rcases eq_or_ne v (rwA0 hn) with rfl | h₂
  · exact (rwCycle3_a0 hn hmn j).symm ▸
      mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j, mem_univ j, by simp [hx]⟩))
  rcases eq_or_ne v (rwA hmn j) with rfl | h₃
  · exact (rwCycle3_a hn hmn j).symm ▸ mem_insert_self _ _
  · rwa [rwCycle3_of_ne hn hmn j h₁ h₂ h₃]

private theorem rwBobColor_rwCycle3 (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n) {y : BitString m}
    {j : Fin m} (hy : y j = true) (v : Fin n) :
    rwBobColor y (rwCycle3 hn hmn j v) = rwBobColor y v := by
  rcases eq_or_ne v (rwU hn) with rfl | h₁
  · exact Fin.ext (by rw [rwCycle3_u, rwBobColor_a0, rwBobColor_u])
  rcases eq_or_ne v (rwA0 hn) with rfl | h₂
  · exact Fin.ext (by simp [rwCycle3_a0, rwBobColor_a, hy, rwBobColor_a0])
  rcases eq_or_ne v (rwA hmn j) with rfl | h₃
  · exact Fin.ext (by simp [rwCycle3_a, rwBobColor_u, rwBobColor_a, hy])
  · rw [rwCycle3_of_ne hn hmn j h₁ h₂ h₃]

/-! ### Randomized protocol with one-sided error `3 ^ (-r)` -/

private noncomputable def rwAliceGraph (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (x : BitString m) : BitString (edgeCount n) :=
  ofFinset ((rwAliceSet hn hmn x).map σ.toEmbedding)

private noncomputable def rwBobGraph (σ : Equiv.Perm (Fin n)) (y : BitString m) :
    BitString (edgeCount n) :=
  ofColoring (rwBobColor y ∘ σ.symm)

private noncomputable def rwPost (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin (edgeCount n)) : Bool :=
  decide (((edgeEquiv n).symm i).val.toFinset = {σ (rwU hn), σ (rwA0 hn)})

/-- One run of the 3-cycle reduction: relabel vertices by `σ`, run the monotone KW protocol `p`,
and accept iff the returned edge is `{σ u*, σ a₀}` (using zero extra communication bits). -/
private noncomputable def rwOneRun (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    (p : KWProtocol (Fin (edgeCount n))) (σ : Equiv.Perm (Fin n)) :
    Protocol (BitString m) (BitString m) Bool :=
  (p.comap (rwAliceGraph hn hmn σ) (rwBobGraph σ)).bind fun i => .output (rwPost hn σ i)

private theorem run_rwOneRun (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    (p : KWProtocol (Fin (edgeCount n))) (σ : Equiv.Perm (Fin n)) (x y : BitString m) :
    (rwOneRun hn hmn p σ).run x y =
      rwPost hn σ (p.run (rwAliceGraph hn hmn σ x) (rwBobGraph σ y)) := by
  simp [rwOneRun]

private theorem depth_rwOneRun_le (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    (p : KWProtocol (Fin (edgeCount n))) (σ : Equiv.Perm (Fin n)) :
    (rwOneRun hn hmn p σ).depth ≤ p.depth := by
  simpa [rwOneRun, Protocol.depth_comap] using
    Protocol.depth_bind_le (p := p.comap (rwAliceGraph hn hmn σ) (rwBobGraph σ))
      (q := fun i => .output (rwPost hn σ i)) (d := 0) fun _ => le_rfl

/-- On disjoint pairs `x, y`, every relabeling causes `rwOneRun` to answer `true`. -/
private theorem run_rwOneRun_of_disjoint (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    {f : BooleanFunction (edgeCount n)} (hf : Separates (m + 2) (m + 1) f)
    {p : KWProtocol (Fin (edgeCount n))}
    (hp : p.Solves ExceedsAt {z | f z = true} {z | f z = false})
    {x y : BitString m} (hxy : disjointness x y = true) (σ : Equiv.Perm (Fin n)) :
    (rwOneRun hn hmn p σ).run x y = true := by
  rw [run_rwOneRun, rwPost, decide_eq_true_eq]
  have hG : f (rwAliceGraph hn hmn σ x) = true :=
    hf.ofFinset_eq_true (by rw [card_map, card_rwAliceSet])
  have hH : f (rwBobGraph σ y) = false := hf.ofColoring_eq_false _
  obtain ⟨hA, hB⟩ := hp _ hG _ hH
  set idx := p.run (rwAliceGraph hn hmn σ x) (rwBobGraph σ y)
  set e := (edgeEquiv n).symm idx
  have hA' : e.val.toFinset ⊆ (rwAliceSet hn hmn x).map σ.toEmbedding := by
    simpa only [rwAliceGraph, ofFinset, decide_eq_true_eq] using hA
  obtain ⟨u', hu', v', hv', hcol, huv'⟩ := by
    simpa only [rwBobGraph, ofColoring, Function.comp_apply, decide_eq_false_iff_not,
      not_forall] using hB
  have he_eq : e.val.toFinset = {u', v'} :=
    (eq_of_subset_of_card_le (insert_subset hu' (singleton_subset_iff.mpr hv'))
      (by rw [card_pair huv', Sym2.card_toFinset_of_not_isDiag _ e.property])).symm
  have hmem {w} (hw : w ∈ e.val.toFinset) : σ.symm w ∈ rwAliceSet hn hmn x := by
    obtain ⟨w₀, hw₀, rfl⟩ := mem_map.mp (hA' hw)
    simpa using hw₀
  rw [he_eq, ← show ({σ.symm u', σ.symm v'} : Finset (Fin n)).image σ = {u', v'} by simp,
    rw_unique_mono_of_disjoint hn hmn hxy (fun h => huv' (σ.symm.injective h))
      (hmem hu') (hmem hv') hcol]
  simp

/-- Right-multiplying `σ` by the 3-cycle `τ = (u*, a₀, a_j)` leaves the output of `p` unchanged
when `x j = y j = true`. -/
private theorem run_rwCycle3_eq (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    (p : KWProtocol (Fin (edgeCount n))) {x y : BitString m} {j : Fin m}
    (hx : x j = true) (hy : y j = true) (σ : Equiv.Perm (Fin n)) :
    p.run (rwAliceGraph hn hmn (σ * rwCycle3 hn hmn j) x)
        (rwBobGraph (σ * rwCycle3 hn hmn j) y) =
      p.run (rwAliceGraph hn hmn σ x) (rwBobGraph σ y) := by
  have hA : rwAliceGraph hn hmn (σ * rwCycle3 hn hmn j) x = rwAliceGraph hn hmn σ x := by
    simp only [rwAliceGraph]
    congr 1
    rw [show (σ * rwCycle3 hn hmn j).toEmbedding =
      (rwCycle3 hn hmn j).toEmbedding.trans σ.toEmbedding from rfl, ← map_map,
      map_rwCycle3_rwAliceSet hn hmn hx]
  have hB : rwBobGraph (σ * rwCycle3 hn hmn j) y = rwBobGraph σ y := by
    simp only [rwBobGraph]
    congr 1
    funext v
    change rwBobColor y ((rwCycle3 hn hmn j).symm (σ.symm v)) = rwBobColor y (σ.symm v)
    simpa using (rwBobColor_rwCycle3 hn hmn hy ((rwCycle3 hn hmn j).symm (σ.symm v))).symm
  rw [hA, hB]

/-- On an intersecting pair (`x j = y j = true`), at most one third of all vertex relabelings cause
`rwOneRun` to answer `true`: the translates `E`, `E · τ`, `E · τ²` are pairwise disjoint. -/
private theorem three_mul_card_filter_rwOneRun_le (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    (p : KWProtocol (Fin (edgeCount n))) {x y : BitString m} {j : Fin m}
    (hx : x j = true) (hy : y j = true) :
    3 * #{σ : Equiv.Perm (Fin n) | (rwOneRun hn hmn p σ).run x y = true} ≤
      Fintype.card (Equiv.Perm (Fin n)) := by
  set τ := rwCycle3 hn hmn j
  set E : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun σ => (rwOneRun hn hmn p σ).run x y = true
  have hτ3 : τ * τ * τ = 1 := Equiv.ext fun v => by
    rcases eq_or_ne v (rwU hn) with rfl | h₁
    · simp [τ, rwCycle3_u, rwCycle3_a0, rwCycle3_a]
    rcases eq_or_ne v (rwA0 hn) with rfl | h₂
    · simp [τ, rwCycle3_u, rwCycle3_a0, rwCycle3_a]
    rcases eq_or_ne v (rwA hmn j) with rfl | h₃
    · simp [τ, rwCycle3_u, rwCycle3_a0, rwCycle3_a]
    · simp [τ, rwCycle3_of_ne hn hmn j h₁ h₂ h₃]
  have hpost {σ} (hσ : σ ∈ E) :
      ((edgeEquiv n).symm (p.run (rwAliceGraph hn hmn σ x) (rwBobGraph σ y))).val.toFinset =
        {σ (rwU hn), σ (rwA0 hn)} := by
    simpa [E, run_rwOneRun, rwPost] using (mem_filter.mp hσ).2
  have hstep₁ {σ} (hσ : σ ∈ E) (hστ : σ * τ ∈ E) : False := by
    have h₂ := hpost hστ
    rw [run_rwCycle3_eq hn hmn p hx hy σ, hpost hσ] at h₂
    have hm : σ (rwU hn) ∈ ({(σ * τ) (rwU hn), (σ * τ) (rwA0 hn)} : Finset (Fin n)) :=
      h₂ ▸ mem_insert_self _ _
    simp only [Equiv.Perm.mul_apply, τ, rwCycle3_u, rwCycle3_a0, mem_insert, mem_singleton] at hm
    exact hm.elim (fun h => rwU_ne_rwA0 hn (σ.injective h))
      fun h => rwU_ne_rwA hn hmn j (σ.injective h)
  have hu := card_le_univ (E ∪ (E.image (· * τ) ∪ E.image (· * (τ * τ))))
  rw [card_union_of_disjoint (disjoint_union_right.mpr
      ⟨disjoint_left.mpr fun _ hπ h₁ => (mem_image.mp h₁).elim fun _ ⟨hσ, h⟩ => hstep₁ hσ (h ▸ hπ),
       disjoint_left.mpr fun _ hπ h₂ => by
        obtain ⟨σ, hσ, rfl⟩ := mem_image.mp h₂
        refine hstep₁ hπ ?_
        rw [mul_assoc, hτ3, mul_one]
        exact hσ⟩),
    card_union_of_disjoint (disjoint_left.mpr fun _ h₁ h₂ => by
      obtain ⟨σ₁, hσ₁, rfl⟩ := mem_image.mp h₁
      obtain ⟨σ₂, hσ₂, hEq⟩ := mem_image.mp h₂
      rw [← mul_assoc] at hEq
      exact hstep₁ hσ₂ ((mul_right_cancel hEq) ▸ hσ₁)),
    card_image_of_injective E (mul_left_injective τ),
    card_image_of_injective E (mul_left_injective (τ * τ))] at hu
  omega

/-- `r` independent runs of `rwOneRun`, accepting iff every run accepts. -/
private noncomputable def rwRepeatedRun (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    (p : KWProtocol (Fin (edgeCount n))) {r : ℕ} (σs : Fin r → Equiv.Perm (Fin n)) :
    Protocol (BitString m) (BitString m) Bool :=
  Protocol.runAll (fun t => rwOneRun hn hmn p (σs t)) fun v => decide (∀ t, v t = true)

/-- Public-coin protocol running `r` uniformly independent vertex relabelings of `rwOneRun`. -/
private noncomputable def rwReduction (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    (p : KWProtocol (Fin (edgeCount n))) (r : ℕ) :
    PublicCoin (BitString m) (BitString m) Bool :=
  (PMF.uniformOfFintype (Fin r → Equiv.Perm (Fin n))).map (rwRepeatedRun hn hmn p)

private theorem depth_rwReduction_le (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    (p : KWProtocol (Fin (edgeCount n))) (r : ℕ) :
    (rwReduction hn hmn p r).depth ≤ (r * p.depth : ℕ) :=
  PMF.maxCost_map_le_of_le Protocol.depth (rwRepeatedRun hn hmn p) _ fun σs _ =>
    Protocol.depth_runAll_le fun t => depth_rwOneRun_le hn hmn p (σs t)

private theorem solves_rwReduction (hn : 4 ≤ n) (hmn : 2 * m + 2 ≤ n)
    {f : BooleanFunction (edgeCount n)} (hf : Separates (m + 2) (m + 1) f)
    {p : KWProtocol (Fin (edgeCount n))}
    (hp : p.Solves ExceedsAt {z | f z = true} {z | f z = false}) {r : ℕ} :
    (rwReduction hn hmn p r).Solves (1 / 3 ^ r) (fun x y b => disjointness x y = b)
      Set.univ Set.univ := by
  classical
  intro x _ y _
  rw [PublicCoin.errorProb, PMF.errorProb, rwReduction, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast
  set bad := (univ : Finset (Fin r → Equiv.Perm (Fin n))).filter
    (· ∈ rwRepeatedRun hn hmn p ⁻¹' {q | ¬disjointness x y = q.run x y})
  by_cases hxy : disjointness x y = true
  · simp [bad, rwRepeatedRun, run_rwOneRun_of_disjoint hn hmn hf hp hxy, hxy]
  · obtain ⟨j, hxj, hyj⟩ : ∃ j, x j = true ∧ y j = true := by
      simpa only [disjointness, decide_eq_true_eq, not_forall, Bool.and_eq_false_iff, not_or,
        Bool.not_eq_false] using hxy
    set E := (univ : Finset (Equiv.Perm (Fin n))).filter
      fun σ => (rwOneRun hn hmn p σ).run x y = true
    have hsub : bad ⊆ Fintype.piFinset fun _ : Fin r => E := fun σs hσs => by
      simp only [bad, mem_filter, Set.mem_preimage, Set.mem_ofPred_eq, rwRepeatedRun,
        Protocol.run_runAll] at hσs
      rw [Bool.eq_false_iff.mpr hxy, eq_comm, Bool.not_eq_false, decide_eq_true_iff] at hσs
      exact Fintype.mem_piFinset.mpr fun t => mem_filter.mpr ⟨mem_univ _, hσs.2 t⟩
    exact (Nat.mul_le_mul_right (3 ^ r) (by simpa using card_le_card hsub)).trans <|
      (show #E ^ r * 3 ^ r = (3 * #E) ^ r by ring) ▸
        Nat.pow_le_pow_left (three_mul_card_filter_rwOneRun_le hn hmn p hxj hyj) r

end Gadget

/-! ### Monotone Karchmer–Wigderson lower bounds for separators and `k`-clique -/

/-- **Randomized Karchmer–Wigderson reduction from Set Disjointness to clique–coloring separation:**
for any `f : BooleanFunction (edgeCount n)` separating `k`-cliques from `(k - 1)`-colorable graphs
with `2 * k ≤ n + 2` and any `r : ℕ`, public-coin communication decides `disjointness` on `k - 2`
bits with error `3 ^ (-r)` using at most `r` times the monotone Karchmer–Wigderson complexity of
`f` [RazWigderson1992]. -/
theorem ecomplexityFun_disjointness_le_mul_ecomplexity_of_separates {n k : ℕ}
    (hk : 2 * k ≤ n + 2) {f : BooleanFunction (edgeCount n)} (hf : Separates k (k - 1) f)
    (r : ℕ) :
    PublicCoin.ecomplexityFun (1 / 3 ^ r)
        (disjointness : BitString (k - 2) → BitString (k - 2) → Bool) ≤
      r * Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false} := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (PublicCoin.ecomplexity_le_depth (μ := PMF.pure (.output true)) fun _ _ _ _ =>
      PublicCoin.errorProb_le_one.trans (by norm_num)).trans (by simp)
  rcases Nat.eq_zero_or_pos (k - 2) with hm0 | hm
  · exact (PublicCoin.ecomplexity_le_depth (PublicCoin.solves_pure (p := .output true)
      (fun x _ y _ => by
        simp only [disjointness, Protocol.run_output, decide_eq_true_eq]
        exact fun i => Fin.elim0 (Fin.cast hm0 i)) (by positivity))).trans (by simp)
  cases hc : Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false}
      using ENat.recTopCoe with
  | top => simp [ENat.mul_top (Nat.cast_ne_zero.mpr hr.ne')]
  | coe c =>
    have hf' : Separates ((k - 2) + 2) ((k - 2) + 1) f := by
      rwa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega]
    obtain ⟨p, hp, hpc⟩ := Protocol.ecomplexity_le_iff.mp hc.le
    exact (PublicCoin.ecomplexity_le_depth (solves_rwReduction (by omega) (by omega) hf' hp)).trans
      ((depth_rwReduction_le (by omega) (by omega) p r).trans
        (by exact_mod_cast Nat.mul_le_mul_left r hpc))

/-- **Linear monotone Karchmer–Wigderson lower bound for clique–coloring separators:**
if `2 * k ≤ n + 2` and `f : BooleanFunction (edgeCount n)` separates `k`-cliques from
`(k - 1)`-colorable graphs, then its monotone Karchmer–Wigderson game requires at least
`(k - (2 ^ 12 + 2)) / 2 ^ 11` bits of communication [RazWigderson1992],
[KalyanasundaramSchnitger1992], [Razborov1992]. -/
theorem le_mul_ecomplexity_of_separates {n k : ℕ} (hk : 2 * k ≤ n + 2)
    {f : BooleanFunction (edgeCount n)} (hf : Separates k (k - 1) f) :
    (k : ℕ∞) ≤ 2 ^ 11 * Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false} +
      (2 ^ 12 + 2) := by
  by_cases hk2 : k ≤ 2
  · exact le_trans (by exact_mod_cast (by omega : k ≤ 2 ^ 12 + 2)) le_add_self
  have h1 := PublicCoin.le_mul_ecomplexityFun_disjointness_add_of_le
    (ε := 1 / 3 ^ 4) (by norm_num) (k - 2)
  have h2 := ecomplexityFun_disjointness_le_mul_ecomplexity_of_separates hk hf 4
  cases hc : Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false}
      using ENat.recTopCoe with
  | top => simp
  | coe c =>
    rw [hc] at h2
    have hnat : k - 2 ≤ 2 ^ 9 * (4 * c) + 2 ^ 12 := by
      exact_mod_cast h1.trans (add_le_add (mul_le_mul_right h2 (2 ^ 9)) le_rfl)
    exact_mod_cast (by omega : k ≤ 2 ^ 11 * c + (2 ^ 12 + 2))

/-- **Linear monotone Karchmer–Wigderson lower bound for `k`-clique (`2 * k ≤ n + 2`)**
[RazWigderson1992]. -/
theorem le_mul_ecomplexity_clique_add {n k : ℕ} (hk : 2 * k ≤ n + 2) :
    (k : ℕ∞) ≤ 2 ^ 11 * Protocol.ecomplexity ExceedsAt {x | clique n k x = true}
      {y | clique n k y = false} + (2 ^ 12 + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  exact le_mul_ecomplexity_of_separates hk (separates_clique (by omega))

/-! ### Apex-vertex projection to the full regime `k ≤ n` -/

private theorem neZero_edgeCount_of_le {n : ℕ} (hn : 4 ≤ n) : NeZero (edgeCount n) :=
  ⟨Nat.ne_of_gt <| by
    rw [edgeCount_eq_choose]
    exact lt_of_lt_of_le (by decide : 0 < (4 : ℕ).choose 2) (Nat.choose_le_choose 2 hn)⟩

/-- Edge-coordinate projection adding `t` universal apex vertices to an `n`-vertex graph: edges
inside `{0, …, n - 1}` map to the corresponding edge of `Fin n`, while edges incident to
`{n, …, n + t - 1}` map to `none` (filled with `true`). -/
private noncomputable def apexEmbedMap (n t : ℕ) :
    Fin (edgeCount (n + t)) → Option (Fin (edgeCount n)) := fun idx =>
  Sym2.lift
    ⟨fun u v : Fin (n + t) =>
      if h : u.val < n ∧ v.val < n ∧ u ≠ v then
        some (edgeEquiv n (edge (u := ⟨u.val, h.1⟩) (v := ⟨v.val, h.2.1⟩)
          fun heq => h.2.2 (Fin.ext (Fin.mk.inj heq))))
      else none,
      fun u v => by
        by_cases h : u.val < n ∧ v.val < n ∧ u ≠ v
        · rcases h with ⟨hu, hv, huv⟩
          dsimp only
          rw [dite_eq_left ⟨hu, hv, huv⟩, dite_eq_left ⟨hv, hu, huv.symm⟩]
          exact congrArg (fun e => some (edgeEquiv n e)) (Subtype.ext Sym2.eq_swap)
        · have h' : ¬(v.val < n ∧ u.val < n ∧ v ≠ u) :=
            fun ⟨hv, hu, hvu⟩ => h ⟨hu, hv, hvu.symm⟩
          simp [h, h']⟩
    ((edgeEquiv (n + t)).symm idx).val

private theorem apexEmbed_adj_iff (n t : ℕ) (x : BitString (edgeCount n))
    {u v : Fin (n + t)} (huv : u ≠ v) :
    (fun j => match apexEmbedMap n t j with | some i => x i | none => true)
        (edgeEquiv (n + t) (edge huv)) = true ↔
      ∀ (hu : u.val < n) (hv : v.val < n),
        x (edgeEquiv n (edge (u := ⟨u.val, hu⟩) (v := ⟨v.val, hv⟩)
          fun heq => huv (Fin.ext (Fin.mk.inj heq)))) = true := by
  simp only [apexEmbedMap, Equiv.symm_apply_apply, edge, Sym2.lift_mk]
  by_cases h : u.val < n ∧ v.val < n
  · simp [h, huv]
  · simp only [show ¬(u.val < n ∧ v.val < n ∧ u ≠ v) from fun ⟨hu, hv, _⟩ => h ⟨hu, hv⟩,
      ↓reduceDIte, true_iff]
    exact fun hu hv => (h ⟨hu, hv⟩).elim

private theorem clique_of_clique_apexEmbed (n k t : ℕ) (x : BitString (edgeCount n))
    (h : clique (n + t) (k + t)
      (fun j => match apexEmbedMap n t j with | some i => x i | none => true) = true) :
    clique n k x = true := by
  classical
  rw [clique_eq_true_iff] at h ⊢
  obtain ⟨s', hcl', hcard'⟩ := h
  let low : Finset (Fin n) := univ.filter fun u : Fin n => Fin.castAdd t u ∈ s'
  have hsub : s' ⊆ low.map (Fin.castAddEmb t) ∪ univ.map (Fin.natAddEmb n) := fun v hv => by
    rw [mem_union, mem_map, mem_map]
    rcases lt_or_ge v.val n with hlt | hge
    · exact Or.inl ⟨⟨v.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨v.val - n, by omega⟩, mem_univ _, Fin.ext (by simp [Nat.add_sub_of_le hge])⟩
  have hle : k + t ≤ #low + t :=
    (hcard' ▸ card_le_card hsub).trans
      ((card_union_le (low.map (Fin.castAddEmb t)) (univ.map (Fin.natAddEmb n))).trans_eq
        (by simp))
  obtain ⟨s, hs_sub, hs_card⟩ := exists_subset_card_eq (s := low) (by omega : k ≤ #low)
  refine ⟨s, fun u hu v hv huv => (graph_adj huv).mpr
    (((apexEmbed_adj_iff n t x (fun h => huv (Fin.castAdd_injective n t h))).mp
      ((graph_adj _).mp (hcl' (mem_filter.mp (hs_sub hu)).2 (mem_filter.mp (hs_sub hv)).2
        fun h => huv (Fin.castAdd_injective n t h)))) u.isLt v.isLt), hs_card⟩

private theorem clique_apexEmbed_of_clique (n k t : ℕ) (x : BitString (edgeCount n))
    (h : clique n k x = true) :
    clique (n + t) (k + t)
      (fun j => match apexEmbedMap n t j with | some i => x i | none => true) = true := by
  classical
  rw [clique_eq_true_iff] at h ⊢
  obtain ⟨s, hcl, hcard⟩ := h
  have hdisj : Disjoint (s.map (Fin.castAddEmb t)) (univ.map (Fin.natAddEmb n)) :=
    disjoint_left.mpr fun _ h₁ h₂ => by
      rcases mem_map.mp h₁, mem_map.mp h₂ with ⟨⟨u, -, rfl⟩, ⟨i, -, hi⟩⟩
      have := congrArg Fin.val hi
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.natAddEmb_apply, Fin.val_natAdd] at this
      omega
  refine ⟨s.map (Fin.castAddEmb t) ∪ univ.map (Fin.natAddEmb n),
    fun u hu v hv huv => (graph_adj huv).mpr
      ((apexEmbed_adj_iff n t x huv).mpr fun hu_lt hv_lt => ?_),
    by rw [card_union_of_disjoint hdisj, card_map, card_map, hcard, card_univ, Fintype.card_fin]⟩
  have hmem {w : Fin (n + t)} (hw : w ∈ s.map (Fin.castAddEmb t) ∪ univ.map (Fin.natAddEmb n))
      (hlt : w.val < n) : (⟨w.val, hlt⟩ : Fin n) ∈ s :=
    (mem_union.mp hw).elim
      (fun h => (mem_map.mp h).elim fun _ ⟨hu₀, heq⟩ => heq ▸ hu₀)
      (fun h => (mem_map.mp h).elim fun _ ⟨_, heq⟩ => absurd (heq ▸ hlt) (by simp))
  exact (graph_adj _).mp (hcl (hmem hu hu_lt) (hmem hv hv_lt)
    fun heq => huv (Fin.ext (Fin.mk.inj heq)))

/-- Adding `t` universal apex vertices maps `k`-cliques in `x` to `(k + t)`-cliques. -/
private theorem clique_apexEmbed (n k t : ℕ) (x : BitString (edgeCount n)) :
    clique (n + t) (k + t)
      (fun j => match apexEmbedMap n t j with | some i => x i | none => true) =
      clique n k x :=
  Bool.eq_iff_iff.mpr ⟨clique_of_clique_apexEmbed n k t x, clique_apexEmbed_of_clique n k t x⟩

/-- Adding `t` universal apex vertices can only increase the monotone Karchmer–Wigderson complexity
of `clique n k`. -/
private theorem ecomplexity_clique_le_add {n : ℕ} [NeZero (edgeCount n)] (k t : ℕ) :
    Protocol.ecomplexity ExceedsAt {x | clique n k x = true} {y | clique n k y = false} ≤
      Protocol.ecomplexity ExceedsAt {x | clique (n + t) (k + t) x = true}
        {y | clique (n + t) (k + t) y = false} :=
  ecomplexity_kw_le_of_projection (apexEmbedMap n t) (fun _ => true) fun x => by
    convert clique_apexEmbed n k t x using 2
    funext j
    cases apexEmbedMap n t j <;> rfl

/-- **Symmetric monotone Karchmer–Wigderson lower bound for `k`-clique across all `k ≤ n`:**
`min k (n - k + 2) ≤ 2 ^ 11 * ecomplexity + (2 ^ 12 + 2)` [RazWigderson1992]. -/
theorem min_le_mul_ecomplexity_clique_add {n k : ℕ} (hk : k ≤ n) :
    ((min k (n - k + 2) : ℕ) : ℕ∞) ≤
      2 ^ 11 * Protocol.ecomplexity ExceedsAt {x | clique n k x = true}
        {y | clique n k y = false} + (2 ^ 12 + 2) := by
  by_cases hhalf : 2 * k ≤ n + 2
  · rw [Nat.min_eq_left (by omega)]
    exact le_mul_ecomplexity_clique_add hhalf
  · rw [Nat.min_eq_right (by omega)]
    rcases Nat.eq_zero_or_pos (n - k) with hs0 | hs
    · exact le_trans (by exact_mod_cast (by omega : n - k + 2 ≤ 2 ^ 12 + 2)) le_add_self
    set n₀ := 2 * (n - k) + 2
    set k₀ := n - k + 2
    set t := 2 * k - n - 2
    have : NeZero (edgeCount n₀) := neZero_edgeCount_of_le (by omega)
    have hle : Protocol.ecomplexity ExceedsAt {x | clique n₀ k₀ x = true}
        {y | clique n₀ k₀ y = false} ≤
        Protocol.ecomplexity ExceedsAt {x | clique n k x = true} {y | clique n k y = false} := by
      rw [show n = n₀ + t by omega, show k = k₀ + t by omega]
      exact ecomplexity_clique_le_add k₀ t
    exact (le_mul_ecomplexity_clique_add (n := n₀) (k := k₀) (by omega)).trans
      (add_le_add (mul_le_mul_right hle (2 ^ 11)) le_rfl)

/-! ### Monotone formula depth, circuit depth, and formula size lower bounds -/

namespace Monotone

/-- **Linear monotone formula depth lower bound for clique–coloring separators:**
if `2 * k ≤ n + 2` and `Clique.Separates k (k - 1) f`, then
`(k : ℕ∞) ≤ 2 ^ 11 * eformulaDepth f + (2 ^ 12 + 2)` [RazWigderson1992],
[KarchmerWigderson1990]. -/
theorem le_mul_eformulaDepth_of_separates {n k : ℕ} (hk : 2 * k ≤ n + 2)
    {f : BooleanFunction (edgeCount n)} (hf : Separates k (k - 1) f) :
    (k : ℕ∞) ≤ 2 ^ 11 * eformulaDepth f + (2 ^ 12 + 2) := by
  by_cases hk2 : k ≤ 2
  · exact le_trans (by exact_mod_cast (by omega : k ≤ 2 ^ 12 + 2)) le_add_self
  have : NeZero (edgeCount n) := neZero_edgeCount_of_le (by omega)
  rw [eformulaDepth_eq_ecomplexity]
  exact le_mul_ecomplexity_of_separates hk hf

/-- **Linear monotone circuit depth lower bound for clique–coloring separators:**
if `2 * k ≤ n + 2` and a monotone circuit `C` computes a separator between `k`-cliques and
`(k - 1)`-colorable graphs, then `k ≤ 2 ^ 11 * C.depth + (2 ^ 12 + 2)` [RazWigderson1992]. -/
theorem le_mul_depth_circuit_of_separates {n k : ℕ} (hk : 2 * k ≤ n + 2)
    {f : BooleanFunction (edgeCount n)} (hf : Separates k (k - 1) f)
    (C : Circuit signature (edgeCount n) 1) (hC : C.Computes interpretation (single f)) :
    k ≤ 2 ^ 11 * C.depth + (2 ^ 12 + 2) := by
  exact_mod_cast (le_mul_eformulaDepth_of_separates hk hf).trans
    (add_le_add (mul_le_mul_right (eformulaDepth_le_circuit_depth C hC) (2 ^ 11)) le_rfl)

/-- **Symmetric monotone formula depth lower bound for `k`-clique across all `k ≤ n`:**
`min k (n - k + 2) ≤ 2 ^ 11 * eformulaDepth (clique n k) + (2 ^ 12 + 2)` [RazWigderson1992]. -/
theorem min_le_mul_eformulaDepth_clique_add {n k : ℕ} (hk : k ≤ n) :
    ((min k (n - k + 2) : ℕ) : ℕ∞) ≤ 2 ^ 11 * eformulaDepth (clique n k) + (2 ^ 12 + 2) := by
  by_cases hm2 : min k (n - k + 2) ≤ 2
  · exact le_trans (by exact_mod_cast (by omega : min k (n - k + 2) ≤ 2 ^ 12 + 2)) le_add_self
  have : NeZero (edgeCount n) := neZero_edgeCount_of_le (by omega)
  rw [eformulaDepth_eq_ecomplexity]
  exact min_le_mul_ecomplexity_clique_add hk

/-- **Symmetric monotone circuit depth lower bound for `k`-clique across all `k ≤ n`:**
every monotone circuit `C` computing `clique n k` satisfies
`min k (n - k + 2) ≤ 2 ^ 11 * C.depth + (2 ^ 12 + 2)` [RazWigderson1992]. -/
theorem min_le_mul_depth_circuit_clique_add {n k : ℕ} (hk : k ≤ n)
    (C : Circuit signature (edgeCount n) 1)
    (hC : C.Computes interpretation (single (clique n k))) :
    min k (n - k + 2) ≤ 2 ^ 11 * C.depth + (2 ^ 12 + 2) := by
  exact_mod_cast (min_le_mul_eformulaDepth_clique_add hk).trans
    (add_le_add (mul_le_mul_right (eformulaDepth_le_circuit_depth C hC) (2 ^ 11)) le_rfl)

/-- **Linear `Ω(n)` monotone circuit depth lower bound for half-size clique `clique n (n / 2)`:**
for every `n : ℕ` and every monotone circuit `C` computing `clique n (n / 2)`,
`n / 2 ≤ 2 ^ 11 * C.depth + (2 ^ 12 + 2)` [RazWigderson1992]. -/
theorem le_mul_depth_circuit_clique_half_add (n : ℕ)
    (C : Circuit signature (edgeCount n) 1)
    (hC : C.Computes interpretation (single (clique n (n / 2)))) :
    n / 2 ≤ 2 ^ 11 * C.depth + (2 ^ 12 + 2) := by
  simpa only [Nat.min_eq_left (by omega : n / 2 ≤ n - n / 2 + 2)] using
    min_le_mul_depth_circuit_clique_add (n := n) (k := n / 2) (Nat.div_le_self n 2) C hC

/-- **Exponential `2 ^ Ω(k)` monotone formula leaf-size lower bound for clique–coloring
separators** [RazWigderson1992], [Spira1971], [Wegener1983]: for `2 * k ≤ n + 2` and
`2 ^ 12 + 2 < k`, every monotone formula computing any `Clique.Separates k (k - 1) f` has more than
`2 ^ ((k - (2 ^ 12 + 3)) / 2 ^ 13)` leaves. -/
theorem two_pow_lt_leafSize_of_separates {n k : ℕ} (hk : 2 * k ≤ n + 2) (hk' : 2 ^ 12 + 2 < k)
    {f : BooleanFunction (edgeCount n)} (hf : Separates k (k - 1) f)
    {F : Formula signature (edgeCount n)} (hF : F.Computes interpretation f) :
    2 ^ ((k - (2 ^ 12 + 3)) / 2 ^ 13) < F.leafSize := by
  simpa only [show (k - (2 ^ 12 + 2) - 1) / (4 * 2 ^ 11) = (k - (2 ^ 12 + 3)) / 2 ^ 13 by omega]
    using two_pow_lt_leafSize_of_eformulaDepth (le_mul_eformulaDepth_of_separates hk hf) hk' hF

/-- **Exponential `2 ^ Ω(min(k, n - k))` monotone formula leaf-size lower bound for `k`-clique**
[RazWigderson1992], [Spira1971], [Wegener1983]. -/
theorem two_pow_lt_leafSize_clique {n k : ℕ} (hk : k ≤ n) (hk' : 2 ^ 12 + 2 < min k (n - k + 2))
    {F : Formula signature (edgeCount n)} (hF : F.Computes interpretation (clique n k)) :
    2 ^ ((min k (n - k + 2) - (2 ^ 12 + 3)) / 2 ^ 13) < F.leafSize := by
  simpa only [show (min k (n - k + 2) - (2 ^ 12 + 2) - 1) / (4 * 2 ^ 11) =
    (min k (n - k + 2) - (2 ^ 12 + 3)) / 2 ^ 13 by omega] using
    two_pow_lt_leafSize_of_eformulaDepth (min_le_mul_eformulaDepth_clique_add hk) hk' hF

/-- **Exponential `2 ^ Ω(min(k, n - k))` monotone formula gate-size lower bound for `k`-clique**
[RazWigderson1992], [Spira1971], [Wegener1983]. -/
theorem two_pow_le_size_clique {n k : ℕ} (hk : k ≤ n) (hk' : 2 ^ 12 + 2 < min k (n - k + 2))
    {F : Formula signature (edgeCount n)} (hF : F.Computes interpretation (clique n k)) :
    2 ^ ((min k (n - k + 2) - (2 ^ 12 + 3)) / 2 ^ 13) ≤ F.size := by
  have := two_pow_lt_leafSize_clique hk hk' hF
  have := Formula.leafSize_le arity_le_two F
  omega

end Monotone

end Cslib.Circuits
