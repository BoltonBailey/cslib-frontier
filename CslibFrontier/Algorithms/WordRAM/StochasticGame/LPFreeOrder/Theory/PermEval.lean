/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.BareissMMatrix
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.MarkovChain
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermAttractor

/-!
# Reduced Active `r × r` System and Bareiss Permutation Valuation

Given a permutation `π` of the `G.r` random vertices of a Simple Stochastic Game `G`, this module
builds the reduced active `r × r` half-average Markov system
`(permActiveMatrix G π, permActiveRhs G π)` from the nested MAX-attractor layer ranks in
`Theory.PermAttractor`, computes the exact Bareiss valuation `evalPerm G π`, and proves its exact
identity with `chainVal G σ (permMinStrategy G π)` for any attractor witness `(σ, ord)`.

## Main definitions and results

* `SimpleStochasticGame.permMatrix`, `SimpleStochasticGame.permRhs`,
  `SimpleStochasticGame.permReach1`, `SimpleStochasticGame.permActiveMatrix`,
  `SimpleStochasticGame.permActiveRhs`, `SimpleStochasticGame.permActiveMatrix_isHalfAvgAbsorbing`.
* `SimpleStochasticGame.permBareissState`, `SimpleStochasticGame.permRandVal`,
  `SimpleStochasticGame.evalPerm`, `SimpleStochasticGame.evalPerm_eq_chainVal_of_attrWitness`,
  `SimpleStochasticGame.evalPerm_eq_chainVal`.

## Implementation notes

* Keeping Bareiss permutation evaluation separate from `Theory.PermAttractor` decouples Phase 2
  attractor BFS (`LPFreeOrder.Phase2Attractor`) from `BareissMMatrix`, `BareissElimination`, and
  `Multiword`.
* Reachability propagation along an attractor witness is factored into
  `evalPerm_eq_zero_of_notMem_chainReach1` so `evalPerm_eq_chainVal_of_attrWitness` reads directly
  as a harmonic-characterization check.

## References

* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

namespace SimpleStochasticGame

/-! ## Reduced active `r × r` system and Bareiss valuation `evalPerm` -/

/-- Reduced `r × r` integer transition matrix `A_π` on random vertices ordered by `π`. -/
@[expose] def permMatrix (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Matrix (Fin G.r) (Fin G.r) ℤ :=
  Matrix.of fun i j =>
    let u := G.randomVertex (π i)
    (if G.permRank π (G.avgLeft u) = j.val + 1 then 1 else 0) +
    (if G.permRank π (G.avgRight u) = j.val + 1 then 1 else 0)

/-- Reduced RHS `b_π` on random vertices ordered by `π`. -/
@[expose] def permRhs (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (i : Fin G.r) : ℤ :=
  let u := G.randomVertex (π i)
  (if G.permRank π (G.avgLeft u) = G.r + 1 then 1 else 0) +
  (if G.permRank π (G.avgRight u) = G.r + 1 then 1 else 0)

/-- One backward reachability step in the reduced `r`-vertex chain `A_π` toward `{b_π > 0}`. -/
@[expose] def permReachStep (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (S : Finset (Fin G.r)) : Finset (Fin G.r) :=
  Finset.univ.filter fun i =>
    decide (i ∈ S) || decide (0 < G.permRhs π i) ||
      (List.finRange G.r).any fun j => decide (0 < G.permMatrix π i j ∧ j ∈ S)

/-- Random indices (in `π`-order) that can reach `sink1` in the reduced chain `A_π`. -/
@[expose] def permReach1 (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Finset (Fin G.r) :=
  (G.permReachStep π)^[G.r] (Finset.univ.filter fun i => 0 < G.permRhs π i)

/-- Active reduced transition matrix `A_π` zeroed outside `permReach1 G π` (always
`IsHalfAvgAbsorbing` on `Fin G.r`). -/
@[expose] def permActiveMatrix (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Matrix (Fin G.r) (Fin G.r) ℤ :=
  Matrix.of fun i j =>
    if i ∈ G.permReach1 π ∧ j ∈ G.permReach1 π then G.permMatrix π i j else 0

/-- Active reduced RHS `b_π` zeroed outside `permReach1 G π`. -/
@[expose] def permActiveRhs (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) : ℤ :=
  if i ∈ G.permReach1 π then G.permRhs π i else 0

/-- Bareiss–Jordan state on the active reduced system `[2I - A_π | b_π]` for permutation `π`. -/
@[expose] def permBareissState (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Cslib.LinearAlgebra.BareissState :=
  Cslib.LinearAlgebra.bareissElimCols
    (halfAvgSystemTable (G.permActiveMatrix π) (G.permActiveRhs π)) G.r

/-- Exact rational valuation of the `i`-th random vertex under permutation `π` computed by
no-pivot M-matrix Bareiss elimination. -/
@[expose] def permRandVal (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) : ℚ :=
  let st := G.permBareissState π
  (st.table.entry i.val G.r : ℚ) / (st.pivotDet : ℚ)

/-- LP-free valuation `evalPerm G π : Fin G.n → ℚ` induced by permutation `π` via nested
MAX-attractors and no-pivot M-matrix Bareiss elimination. -/
@[expose] def evalPerm (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) : ℚ :=
  let rk := G.permRank π u
  if rk = 0 then 0
  else if h : rk - 1 < G.r then G.permRandVal π ⟨rk - 1, h⟩
  else 1

section PermEval

variable (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))

/-- Membership characterization of one reduced reachability step `permReachStep G π S`. -/
theorem mem_permReachStep_iff (S : Finset (Fin G.r)) (i : Fin G.r) :
    i ∈ G.permReachStep π S ↔
      i ∈ S ∨ 0 < G.permRhs π i ∨ ∃ j : Fin G.r, 0 < G.permMatrix π i j ∧ j ∈ S := by
  simp [permReachStep, or_assoc]

/-- `permReachStep G π` is inflationary (`S ⊆ permReachStep G π S`). -/
theorem permReachStep_inc (S : Finset (Fin G.r)) : S ⊆ G.permReachStep π S :=
  fun _ hi => (G.mem_permReachStep_iff π S _).2 (.inl hi)

/-- `permReach1 G π` is a fixed point of `permReachStep G π`. -/
theorem permReachStep_permReach1 :
    G.permReachStep π (G.permReach1 π) = G.permReach1 π := by
  simpa [permReach1, Fintype.card_fin] using
    iterate_fixed_of_card (G.permReachStep_inc π) (Finset.univ.filter fun i => 0 < G.permRhs π i)

private theorem permMatrix_nonneg (i j : Fin G.r) : 0 ≤ G.permMatrix π i j := by
  dsimp only [permMatrix, Matrix.of_apply]
  split_ifs <;> omega

private theorem permRhs_nonneg (i : Fin G.r) : 0 ≤ G.permRhs π i := by
  dsimp only [permRhs]
  split_ifs <;> omega

private theorem sum_permRank_ite {R : Type*} [AddCommMonoid R] (w : Fin G.n) (f : Fin G.r → R) :
    (∑ j : Fin G.r, if G.permRank π w = j.val + 1 then f j else 0) =
      if G.permRank π w = 0 then 0
      else if h : G.permRank π w - 1 < G.r then f ⟨G.permRank π w - 1, h⟩
      else 0 := by
  split_ifs with h0 h
  · exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by omega)
  · rw [Finset.sum_eq_single ⟨G.permRank π w - 1, h⟩
      (fun _ _ hj => ite_eq_right fun h' => hj (Fin.ext (by dsimp only; omega))) (by simp)]
    exact ite_eq_left (by dsimp only; omega)
  · exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by omega)

/-- The active reduced system `(permActiveMatrix G π, permActiveRhs G π)` is always an absorbing
half-average system (`IsHalfAvgSystem`). -/
theorem permActiveMatrix_isHalfAvgAbsorbing :
    IsHalfAvgSystem (G.permActiveMatrix π) (G.permActiveRhs π) := by
  have hA_nn (i j : Fin G.r) : 0 ≤ G.permActiveMatrix π i j :=
    ite_nonneg (G.permMatrix_nonneg π i j) le_rfl
  have hArhs_nn (i : Fin G.r) : 0 ≤ G.permActiveRhs π i :=
    ite_nonneg (G.permRhs_nonneg π i) le_rfl
  have hsum_act (i : Fin G.r) :
      ∑ j : Fin G.r, G.permActiveMatrix π i j + G.permActiveRhs π i ≤ 2 := by
    have h1 (w : Fin G.n) :
        (∑ j : Fin G.r, if G.permRank π w = j.val + 1 then (1 : ℤ) else 0) +
        (if G.permRank π w = G.r + 1 then (1 : ℤ) else 0) ≤ 1 := by
      rw [G.sum_permRank_ite π w]
      split_ifs <;> omega
    have hle : ∑ j : Fin G.r, G.permActiveMatrix π i j + G.permActiveRhs π i ≤
        ∑ j : Fin G.r, G.permMatrix π i j + G.permRhs π i :=
      add_le_add (Finset.sum_le_sum fun j _ => by
        dsimp only [permActiveMatrix, Matrix.of_apply]
        split_ifs <;> first | exact le_rfl | exact G.permMatrix_nonneg π i j)
        (by
          dsimp only [permActiveRhs]
          split_ifs <;> first | exact le_rfl | exact G.permRhs_nonneg π i)
    simp only [permMatrix, permRhs, Matrix.of_apply, Finset.sum_add_distrib] at hle
    linarith [h1 (G.avgLeft (G.randomVertex (π i))), h1 (G.avgRight (G.randomVertex (π i)))]
  refine ⟨⟨hA_nn, fun i => by linarith [hsum_act i, hArhs_nn i], fun S hS => ?_⟩,
    hArhs_nn, hsum_act⟩
  by_cases hbad : ∃ i ∈ S, i ∉ G.permReach1 π
  · obtain ⟨i, hiS, hnot⟩ := hbad
    exact ⟨i, hiS, by simp [permActiveMatrix, hnot]⟩
  · push Not at hbad
    classical
    let base := Finset.univ.filter fun j => 0 < G.permRhs π j
    have hex : ∃ t, ∃ i ∈ S, i ∈ (G.permReachStep π)^[t] base :=
      let ⟨i₀, hi₀⟩ := hS
      ⟨G.r, i₀, hi₀, hbad i₀ hi₀⟩
    obtain ⟨i, hiS, hi_t⟩ := Nat.find_spec hex
    refine ⟨i, hiS, ?_⟩
    by_cases hrhs : 0 < G.permRhs π i
    · linarith [hsum_act i, Finset.sum_le_univ_sum_of_nonneg (s := S) fun j => hA_nn i j,
        show 0 < G.permActiveRhs π i by simp [permActiveRhs, hbad i hiS, hrhs]]
    · obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h0 => hrhs (by
          rw [h0] at hi_t
          exact (Finset.mem_filter.mp hi_t).2)
      have hmin : ∀ j ∈ S, j ∉ (G.permReachStep π)^[t] base := fun j hjS hj =>
        Nat.find_min hex (by omega) ⟨j, hjS, hj⟩
      rw [ht, Function.iterate_succ_apply', mem_permReachStep_iff] at hi_t
      obtain ⟨j₀, hMpos, hj₀_t⟩ := (hi_t.resolve_left (hmin i hiS)).resolve_left hrhs
      have hj₀_R : j₀ ∈ G.permReach1 π := iterate_le_subset (G.permReachStep_inc π) base
        (by have := Nat.find_min' hex (let ⟨i₀, hi₀⟩ := hS; ⟨i₀, hi₀, hbad i₀ hi₀⟩); omega) hj₀_t
      have hsum_ins : ∑ j ∈ insert j₀ S, G.permActiveMatrix π i j ≤ 2 :=
        (Finset.sum_le_univ_sum_of_nonneg fun j => hA_nn i j).trans
          (by linarith [hsum_act i, hArhs_nn i])
      rw [Finset.sum_insert fun h => hmin j₀ h hj₀_t] at hsum_ins
      linarith [show 0 < G.permActiveMatrix π i j₀ by
        simp [permActiveMatrix, hbad i hiS, hj₀_R, hMpos]]

private theorem permBareiss_spec :
    BareissNoPivotSpec (G.permActiveMatrix π) (G.permActiveRhs π) :=
  let h := G.permActiveMatrix_isHalfAvgAbsorbing π
  mmatrix_bareiss_nopivot_bound h.absorbing h.rhs_nonneg h.rowSum_add_rhs_le

/-- Evaluating `evalPerm G π` at the `i`-th random vertex in `π`-order returns
`permRandVal G π i`. -/
theorem evalPerm_randomVertex (i : Fin G.r) :
    G.evalPerm π (G.randomVertex (π i)) = G.permRandVal π i := by
  simp [evalPerm, G.permRank_randomVertex π i, i.isLt]

/-- Every coordinate of `evalPerm G π` lies in `[0, 1]`. -/
theorem evalPerm_mem_Icc (u : Fin G.n) :
    0 ≤ G.evalPerm π u ∧ G.evalPerm π u ≤ 1 := by
  dsimp only [evalPerm]
  split_ifs <;> first | simp | exact (G.permBareiss_spec π).sol_mem_Icc _

private theorem permRandVal_eq_zero_of_notMem {i : Fin G.r} (hi : i ∉ G.permReach1 π) :
    G.permRandVal π i = 0 := by
  have hrow := congrFun (G.permBareiss_spec π).mulVec_sol i
  rw [halfAvgMMatrixQ_mulVec_apply] at hrow
  simp only [permActiveMatrix, permActiveRhs, Matrix.of_apply, hi, false_and, ↓reduceIte,
    Int.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero] at hrow
  change 2 * G.permRandVal π i = 0 at hrow
  linarith

/-- Decomposition of the reduced matrix-vector product plus RHS at row `i` into left and right
successor rank indicators. -/
theorem sum_permMatrix_add_rhs_eq (i : Fin G.r) (f : Fin G.r → ℚ) :
    ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * f j + (G.permRhs π i : ℚ) =
      ((∑ j : Fin G.r,
          (if G.permRank π (G.avgLeft (G.randomVertex (π i))) = j.val + 1 then (1 : ℚ) else 0) *
            f j) +
        if G.permRank π (G.avgLeft (G.randomVertex (π i))) = G.r + 1 then (1 : ℚ) else 0) +
      ((∑ j : Fin G.r,
          (if G.permRank π (G.avgRight (G.randomVertex (π i))) = j.val + 1 then (1 : ℚ) else 0) *
            f j) +
        if G.permRank π (G.avgRight (G.randomVertex (π i))) = G.r + 1 then (1 : ℚ) else 0) := by
  simp only [permMatrix, permRhs, Matrix.of_apply, Int.cast_add, apply_ite Int.cast,
    Int.cast_one, Int.cast_zero, add_mul, Finset.sum_add_distrib]
  ring

private theorem permRandVal_eq_avg (i : Fin G.r) :
    G.permRandVal π i =
      (G.evalPerm π (G.avgLeft (G.randomVertex (π i))) +
        G.evalPerm π (G.avgRight (G.randomVertex (π i)))) / 2 := by
  have hrow := congrFun (G.permBareiss_spec π).mulVec_sol i
  change (halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ G.permRandVal π) i =
    (G.permActiveRhs π i : ℚ) at hrow
  rw [halfAvgMMatrixQ_mulVec_apply] at hrow
  have hact_eq : ∑ j : Fin G.r, (G.permActiveMatrix π i j : ℚ) * G.permRandVal π j +
      (G.permActiveRhs π i : ℚ) =
      ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * G.permRandVal π j + (G.permRhs π i : ℚ) := by
    by_cases hi : i ∈ G.permReach1 π
    · refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (by simp [permActiveRhs, hi])
      by_cases hj : j ∈ G.permReach1 π <;>
        simp [permActiveMatrix, hi, hj, G.permRandVal_eq_zero_of_notMem π]
    · have hnot : i ∉ G.permReachStep π (G.permReach1 π) := by rwa [G.permReachStep_permReach1 π]
      rw [mem_permReachStep_iff, not_or, not_or] at hnot
      have hr0 := le_antisymm (not_lt.mp hnot.2.1) (G.permRhs_nonneg π i)
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
        (by simp [permActiveRhs, hi, hr0])
      by_cases hj : j ∈ G.permReach1 π
      · have hm0 := le_antisymm (not_lt.mp fun h => hnot.2.2 ⟨j, h, hj⟩) (G.permMatrix_nonneg π i j)
        simp [permActiveMatrix, hi, hm0]
      · simp [permActiveMatrix, hi, G.permRandVal_eq_zero_of_notMem π hj]
  have hind (w : Fin G.n) :
      (∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) * G.permRandVal π j) +
      (if G.permRank π w = G.r + 1 then (1 : ℚ) else 0) = G.evalPerm π w := by
    have := G.permRank_le π w
    simp only [ite_mul, one_mul, zero_mul, G.sum_permRank_ite π w, evalPerm]
    split_ifs <;> first | omega | simp
  have hexpand := G.sum_permMatrix_add_rhs_eq π i (G.permRandVal π)
  rw [hind, hind] at hexpand
  linarith

end PermEval

/-! ## Exact Markov-chain identity for attractor witnesses -/

private theorem evalPerm_eq_zero_of_notMem_chainReach1 {G : SimpleStochasticGame}
    {π : Equiv.Perm (Fin G.r)} {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ}
    (hw : G.IsAttrWitness π σ ord) {u : Fin G.n}
    (hu : u ∉ G.chainReach1 σ (G.permMinStrategy π)) :
    G.evalPerm π u = 0 := by
  let ρ := G.permMinStrategy π
  have hlayer {rk : ℕ} (hrk : 0 < rk)
      (havg : ∀ k : Fin G.r, k.val + 1 = rk → G.randomVertex (π k) ∈ G.chainReach1 σ ρ) :
      ∀ w, G.permRank π w = rk → w ∈ G.chainReach1 σ ρ := by
    intro w hrkw
    induction hd : ord w using Nat.strong_induction_on generalizing w with
    | ind d ih =>
      cases ht : G.vtype w with
      | sink0 => have := G.permRank_sink0 π ht; omega
      | sink1 => exact G.sink1_mem_chainReach1 σ ρ ht
      | avg =>
        obtain ⟨j, rfl⟩ := G.exists_randomVertex_eq ht
        have hr := G.permRank_randomVertex π (π.symm j)
        rw [Equiv.apply_symm_apply] at hr
        exact Equiv.apply_symm_apply π j ▸ havg (π.symm j) (by omega)
      | max =>
        obtain ⟨hrk', hlt⟩ := hw.max_step w ht (by omega)
        rw [← G.chainReachStep_chainReach1, mem_chainReachStep_iff]
        exact .inr (by simp [ht, ih _ (by omega) (σ w) (by omega) rfl])
      | min =>
        have hρrk : G.permRank π (ρ w) = G.permRank π w := (G.permMinStrategy_rank_and_dist π ht).1
        have hlt := hw.min_step w ht (by omega) (ρ w) (G.permMinStrategy_isMin π w ht) hρrk
        rw [← G.chainReachStep_chainReach1, mem_chainReachStep_iff]
        exact .inr (by simp [ht, ih _ (by omega) (ρ w) (by omega) rfl])
  have hstep {i : Fin G.r} {tgt : ℕ} (htgt : ∀ w, G.permRank π w = tgt → w ∈ G.chainReach1 σ ρ)
      (h : (0 : ℤ) < (if G.permRank π (G.avgLeft (G.randomVertex (π i))) = tgt then 1 else 0) +
        (if G.permRank π (G.avgRight (G.randomVertex (π i))) = tgt then 1 else 0)) :
      G.randomVertex (π i) ∈ G.chainReach1 σ ρ := by
    rw [← G.chainReachStep_chainReach1, mem_chainReachStep_iff]
    right
    simp only [G.vtype_randomVertex]
    split_ifs at h <;> first | exact .inl (htgt _ ‹_›) | exact .inr (htgt _ ‹_›) | omega
  have htop : ∀ w, G.permRank π w = G.r + 1 → w ∈ G.chainReach1 σ ρ :=
    hlayer (Nat.succ_pos _) fun k hk => absurd hk (by omega)
  have hrand_reach : ∀ t (i : Fin G.r),
      i ∈ (G.permReachStep π)^[t] (Finset.univ.filter fun j => 0 < G.permRhs π j) →
      G.randomVertex (π i) ∈ G.chainReach1 σ ρ := by
    intro t
    induction t with
    | zero => exact fun _ hi => hstep htop (Finset.mem_filter.mp hi).2
    | succ _ ih =>
      intro i hi
      rw [Function.iterate_succ_apply', mem_permReachStep_iff] at hi
      rcases hi with h | hpos | ⟨j, hMpos, hj⟩
      · exact ih i h
      · exact hstep htop hpos
      · rw [permMatrix, Matrix.of_apply] at hMpos
        exact hstep (hlayer (rk := j.val + 1) (Nat.succ_pos _) fun k hk =>
          (Fin.ext (by omega) : j = k) ▸ ih j hj) hMpos
  dsimp only [evalPerm]
  split_ifs with h0 hlt
  · rfl
  · exact G.permRandVal_eq_zero_of_notMem π fun hkR => hu (hlayer (rk := G.permRank π u)
      (by omega) (fun k hk =>
        (Fin.ext (by dsimp only; omega) : (⟨G.permRank π u - 1, hlt⟩ : Fin G.r) = k) ▸
          hrand_reach G.r _ hkR) u rfl)
  · exact absurd (htop u (by have := G.permRank_le π u; omega)) hu

/-- **Strategy-parametric identity `evalPerm G π = chainVal G σ (permMinStrategy G π)`**:
for any attractor witness `(σ, ord)` of `π`, the LP-free permutation valuation equals the exact
Markov-chain valuation of `(σ, permMinStrategy G π)`. -/
theorem evalPerm_eq_chainVal_of_attrWitness {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ} (hw : G.IsAttrWitness π σ ord) :
    G.evalPerm π = G.chainVal σ (G.permMinStrategy π) := by
  refine G.chainVal_eq_of_harmonic
    (fun _ hu => G.evalPerm_eq_zero_of_notMem_chainReach1 hw hu) fun u _ => ?_
  cases ht : G.vtype u with
  | sink0 => simp [evalStep, ht, evalPerm, G.permRank_sink0 π ht]
  | sink1 => simp [evalStep, ht, evalPerm, G.permRank_sink1 π ht]
  | min => simp [evalStep, ht, evalPerm, (G.permMinStrategy_rank_and_dist π ht).1]
  | max =>
    by_cases h0 : G.permRank π u = 0
    · have := G.permRank_adj_le_of_max π ht (hw.isMax u ht)
      simp [evalStep, ht, evalPerm, h0, show G.permRank π (σ u) = 0 by omega]
    · simp [evalStep, ht, evalPerm, (hw.max_step u ht (Nat.pos_of_ne_zero h0)).1]
  | avg =>
    obtain ⟨j, rfl⟩ := G.exists_randomVertex_eq ht
    simpa [evalStep, G.vtype_randomVertex, ← G.evalPerm_randomVertex π (π.symm j)] using
      G.permRandVal_eq_avg π (π.symm j)

/-- **Exact identity `evalPerm G π = chainVal G (permMaxStrategy G π) (permMinStrategy G π)`**:
the LP-free permutation valuation equals the exact Markov-chain valuation of its induced
attractor strategy pair. -/
theorem evalPerm_eq_chainVal (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    G.evalPerm π = G.chainVal (G.permMaxStrategy π) (G.permMinStrategy π) :=
  G.evalPerm_eq_chainVal_of_attrWitness (G.permMaxStrategy_isAttrWitness π)

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
