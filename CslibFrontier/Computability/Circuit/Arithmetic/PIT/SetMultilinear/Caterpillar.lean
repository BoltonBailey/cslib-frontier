/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Circuit
import Mathlib.Tactic.Ring

/-!
# Zero-blowup caterpillar decomposition of syntactically set-multilinear circuits

Given a syntactically set-multilinear DAG circuit `C : SMCircuit R d t` over any commutative
semiring `R` of size `s = C.size ≥ 1`, depth `Δ = C.depth`, root degree
`k = (C.blocks C.root).card ≥ 1`, and block-size cap `D ≥ 1`, let `τ = D / 2 + 1`. Selecting a
deterministic antichain of pivot gates `pivotList C D` (`mul` gates with `|B| ≥ τ` and both
children `< τ` when `D ≥ 2`; variable leaves of the minimum root block when `D = 1`) and
differentiating formally with respect to each pivot in sequence while killing earlier pivots
decomposes `C.poly` into a sum of at most `s ^ ((k - 1) / τ)` products of at most
`1 + (k - 1) / τ` factors partitioning `C.blocks C.root` into nonempty subsets of size at most `D`.
Every factor circuit has exact size `s` (zero size blowup at every recursion depth) and depth at
most `Δ`.

## Main definitions

* `Cslib.Circuits.Arithmetic.SetMultilinearPIT.SMCircuit.kill`: replace a set of gates by typed
  `zero` leaves.
* `SMCircuit.scalarDeriv`, `SMCircuit.diffAt`: formal scalar and polynomial partial derivative with
  respect to a gate `u`, folding degree-zero derivatives into unary `scale` gates.
* `SMCircuit.isPivotGate`, `SMCircuit.pivotList`, `SMCircuit.scanKilled`: deterministic pivot
  extraction.
* `SMCircuit.termPoly`, `SMCircuit.decompPoly`, `SMCircuit.caterpillarDecomp`,
  `SMCircuit.decompBuildGates`: recursive caterpillar decomposition and intermediate gate count.

## Main results

* `SMCircuit.poly_kill_eq_add_mul_diff`: single-step affine-linear differentiation identity.
* `SMCircuit.caterpillarDecomp_spec`: exact polynomial equality, term-count bound
  `s ^ ((k - 1) / τ)`, factor-count bound `1 + (k - 1) / τ`, disjoint partition, exact size `s`,
  depth bound `≤ Δ`, and factor degree cap `1 ≤ |S| ≤ D`.
* `SMCircuit.decompBuildGates_le`: intermediate gate copy count bounded by
  `((k - 1) / τ) * s ^ (1 + (k - 1) / τ)`.
-/

public section

namespace Cslib.Circuits.Arithmetic.SetMultilinearPIT

open Finset

namespace SMCircuit

variable {R : Type*} {d t : ℕ}

/-! ### Killing gates, formal partial derivatives, and zero-blowup caterpillar decomposition -/

/-- Replace every gate in `killed` with a typed `zero` leaf, keeping size, blocks, and root. -/
@[expose] def kill (C : SMCircuit R d t) (killed : Finset (Fin C.size)) : SMCircuit R d t where
  size := C.size
  gates i := if i ∈ killed then .zero (C.blocks i) else C.gates i
  blocks := C.blocks
  blocks_nonempty := C.blocks_nonempty
  typed i := by
    by_cases hk : i ∈ killed
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact C.typed i
  root := C.root

theorem kill_gates (C : SMCircuit R d t) (killed : Finset (Fin C.size)) (i : Fin C.size) :
    (C.kill killed).gates i = if i ∈ killed then .zero (C.blocks i) else C.gates i := rfl

private theorem polyAt_kill_eq [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (i : Fin C.size) :
    (C.kill killed).polyAt i = if i ∈ killed then 0 else match C.gates i with
      | .var j v c => MvPolynomial.C c * MvPolynomial.X (j, v)
      | .zero _ => 0
      | .scale g c => MvPolynomial.C c * (C.kill killed).polyAt (liftChild (s := C.size) g)
      | .add g₁ g₂ =>
        (C.kill killed).polyAt (liftChild (s := C.size) g₁) +
          (C.kill killed).polyAt (liftChild (s := C.size) g₂)
      | .mul g₁ g₂ =>
        (C.kill killed).polyAt (liftChild (s := C.size) g₁) *
          (C.kill killed).polyAt (liftChild (s := C.size) g₂) := by
  rw [polyAt_eq (C.kill killed) i, kill_gates]
  split_ifs
  · rfl
  · cases C.gates i <;> rfl

private theorem polyAt_eq_of_gates_eq [CommSemiring R] {C₁ C₂ : SMCircuit R d t}
    (hsz : C₁.size = C₂.size) {P : Finset (Fin d) → Prop}
    (hP : ∀ ⦃A B⦄, A ⊆ B → P B → P A)
    (hg : ∀ i : Fin C₁.size, P (C₁.blocks i) → C₁.gates i = C₂.gates (i.cast hsz))
    (i : Fin C₁.size) (hi : P (C₁.blocks i)) :
    C₁.polyAt i = C₂.polyAt (i.cast hsz) := by
  rw [polyAt_eq C₁ i, polyAt_eq C₂ (i.cast hsz), ← hg i hi]
  have ht := C₁.typed i
  generalize C₁.gates i = g at ht ⊢
  cases g with
  | var _ _ _ | zero _ => rfl
  | scale g c =>
    exact congrArg (MvPolynomial.C c * ·)
      (polyAt_eq_of_gates_eq hsz hP hg (liftChild g) (ht ▸ hi))
  | add g₁ g₂ =>
    exact congrArg₂ (· + ·)
      (polyAt_eq_of_gates_eq hsz hP hg (liftChild g₁) (ht.1 ▸ hi))
      (polyAt_eq_of_gates_eq hsz hP hg (liftChild g₂) (ht.2 ▸ ht.1 ▸ hi))
  | mul g₁ g₂ =>
    exact congrArg₂ (· * ·)
      (polyAt_eq_of_gates_eq hsz hP hg (liftChild g₁) (hP (ht.2 ▸ subset_union_left) hi))
      (polyAt_eq_of_gates_eq hsz hP hg (liftChild g₂) (hP (ht.2 ▸ subset_union_right) hi))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem polyAt_kill_empty [CommSemiring R] (C : SMCircuit R d t) (i : Fin C.size) :
    (C.kill ∅).polyAt i = C.polyAt i :=
  polyAt_eq_of_gates_eq (C₁ := C.kill ∅) (C₂ := C) (P := fun _ => True) rfl
    (fun _ _ _ _ => trivial)
    (fun (j : Fin C.size) _ => show (C.kill ∅).gates j = C.gates j by simp [kill_gates]) i trivial

/-- Formal scalar derivative `∂(kill C killed)(i) / ∂u` for gates with `C.blocks i = C.blocks u`.
Returns `0` for gates of other types. -/
@[expose] def scalarDeriv [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) : R :=
  if i ∈ killed then 0
  else if i = u then 1
  else if C.blocks i = C.blocks u then
    match C.gates i with
    | .var _ _ _ => 0
    | .zero _ => 0
    | .scale g c => c * C.scalarDeriv killed u (liftChild g)
    | .add g₁ g₂ =>
      C.scalarDeriv killed u (liftChild g₁) + C.scalarDeriv killed u (liftChild g₂)
    | .mul _ _ => 0
  else 0
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Zero-blowup formal partial derivative `∂(kill C killed) / ∂u` with respect to gate `u`.
Preserves `size = C.size` and topological gate indexing: gates `i` with `B(u) ⊊ B(i)` compute
`∂i / ∂u` on type `B(i) \ B(u)` (folding scalar derivatives on `B(g) = B(u)` into unary `scale`
gates), gates with `B(u) = B(i)` become `zero`, and gates with `¬(B(u) ⊆ B(i))` keep their
`kill`-semantics unchanged. -/
@[expose] def diffAt [CommSemiring R] (C : SMCircuit R d t) (killed : Finset (Fin C.size))
    (u : Fin C.size) : SMCircuit R d t where
  size := C.size
  blocks i := if C.blocks u ⊂ C.blocks i then C.blocks i \ C.blocks u else C.blocks i
  blocks_nonempty i := by
    by_cases hs : C.blocks u ⊂ C.blocks i
    · rw [ite_eq_left hs]
      exact Finset.sdiff_nonempty.mpr hs.not_subset
    · rw [ite_eq_right hs]
      exact C.blocks_nonempty i
  gates i :=
    if hsub : C.blocks u ⊂ C.blocks i then
      if i ∈ killed then .zero (C.blocks i \ C.blocks u)
      else match C.gates i with
        | .var _ _ _ => .zero (C.blocks i \ C.blocks u)
        | .zero _ => .zero (C.blocks i \ C.blocks u)
        | .scale g c => .scale g c
        | .add g₁ g₂ => .add g₁ g₂
        | .mul g₁ g₂ =>
          if C.blocks u = C.blocks (liftChild g₁) then
            .scale g₂ (C.scalarDeriv killed u (liftChild g₁))
          else if C.blocks u ⊂ C.blocks (liftChild g₁) then
            .mul g₁ g₂
          else if C.blocks u = C.blocks (liftChild g₂) then
            .scale g₁ (C.scalarDeriv killed u (liftChild g₂))
          else if C.blocks u ⊂ C.blocks (liftChild g₂) then
            .mul g₁ g₂
          else .zero (C.blocks i \ C.blocks u)
    else if C.blocks u = C.blocks i then .zero (C.blocks i)
    else if i ∈ killed then .zero (C.blocks i)
    else C.gates i
  typed i := by
    have ht := C.typed i
    have hune : (C.blocks u).Nonempty := C.blocks_nonempty u
    by_cases hsub : C.blocks u ⊂ C.blocks i
    · simp only [hsub, ↓reduceDIte, ↓reduceIte]
      by_cases hk : i ∈ killed
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        cases hg : C.gates i with
        | var _ _ _ => rfl
        | zero _ => rfl
        | scale g c =>
          rw [hg] at ht; rw [ht] at hsub ⊢
          simp [hsub]
        | add g₁ g₂ =>
          rw [hg] at ht; rcases ht with ⟨h1, h2⟩
          rw [h1] at hsub ⊢
          have hsub2 : C.blocks u ⊂ C.blocks (liftChild g₂) := h2 ▸ hsub
          simp [hsub2, h2]
        | mul g₁ g₂ =>
          rw [hg] at ht; rcases ht with ⟨hdisj, hunion⟩; dsimp only
          have hnot2_of_sub1 : C.blocks u ⊆ C.blocks (liftChild g₁) →
              ¬ C.blocks u ⊂ C.blocks (liftChild g₂) := by
            intro hs1 hs2
            obtain ⟨b, hb⟩ := hune
            exact disjoint_left.mp hdisj (hs1 hb) (hs2.subset hb)
          have hnot1_of_sub2 : C.blocks u ⊆ C.blocks (liftChild g₂) →
              ¬ C.blocks u ⊂ C.blocks (liftChild g₁) := by
            intro hs2 hs1
            obtain ⟨b, hb⟩ := hune
            exact disjoint_left.mp hdisj (hs1.subset hb) (hs2 hb)
          split_ifs with he1 hs1 he2 hs2
          · dsimp only
            rw [ite_eq_right (hnot2_of_sub1 he1.subset), hunion, he1]
            exact Finset.union_sdiff_cancel_left hdisj
          · dsimp only
            rw [ite_eq_left hs1, ite_eq_right (hnot2_of_sub1 hs1.subset), hunion]
            refine ⟨hdisj.mono_left sdiff_subset, ?_⟩
            rw [Finset.union_sdiff_distrib,
              Finset.sdiff_eq_self_of_disjoint (hdisj.symm.mono_right hs1.subset)]
          · dsimp only
            rw [ite_eq_right (hnot1_of_sub2 he2.subset), hunion, he2]
            exact Finset.union_sdiff_cancel_right hdisj
          · dsimp only
            rw [ite_eq_right (hnot1_of_sub2 hs2.subset), ite_eq_left hs2, hunion]
            refine ⟨hdisj.mono_right sdiff_subset, ?_⟩
            rw [Finset.union_sdiff_distrib,
              Finset.sdiff_eq_self_of_disjoint (hdisj.mono_right hs2.subset)]
          · rfl
    · simp only [hsub, ↓reduceDIte, ↓reduceIte]
      by_cases heq : C.blocks u = C.blocks i
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        have hnsub : ¬ C.blocks u ⊆ C.blocks i := fun hs =>
          hsub (Finset.ssubset_iff_subset_ne.mpr ⟨hs, heq⟩)
        by_cases hk : i ∈ killed
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          cases hg : C.gates i with
          | var j _ _ => rw [hg] at ht; exact ht
          | zero B => rw [hg] at ht; exact ht
          | scale g _ =>
            rw [hg] at ht; rw [ht] at hnsub ⊢; dsimp only
            rw [ite_eq_right (fun hs : C.blocks u ⊂ C.blocks (liftChild g) => hnsub hs.subset)]
          | add g₁ g₂ =>
            rw [hg] at ht; rcases ht with ⟨h1, h2⟩; rw [h1] at hnsub ⊢; dsimp only
            rw [ite_eq_right (fun hs : C.blocks u ⊂ C.blocks (liftChild g₁) => hnsub hs.subset),
              ite_eq_right (fun hs : C.blocks u ⊂ C.blocks (liftChild g₂) =>
                hnsub (h2 ▸ hs.subset))]
            exact ⟨rfl, h2⟩
          | mul g₁ g₂ =>
            rw [hg] at ht; rcases ht with ⟨hdisj, hunion⟩; dsimp only
            have hns1 : ¬ C.blocks u ⊂ C.blocks (liftChild g₁) := fun hs =>
              hnsub (hs.subset.trans (hunion ▸ subset_union_left))
            have hns2 : ¬ C.blocks u ⊂ C.blocks (liftChild g₂) := fun hs =>
              hnsub (hs.subset.trans (hunion ▸ subset_union_right))
            rw [ite_eq_right hns1, ite_eq_right hns2]
            exact ⟨hdisj, hunion⟩
  root := C.root

theorem scalarDeriv_eq [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    C.scalarDeriv killed u i =
      if i ∈ killed then 0
      else if i = u then 1
      else if C.blocks i = C.blocks u then
        match C.gates i with
        | .var _ _ _ => 0
        | .zero _ => 0
        | .scale g c => c * C.scalarDeriv killed u (liftChild g)
        | .add g₁ g₂ =>
          C.scalarDeriv killed u (liftChild g₁) + C.scalarDeriv killed u (liftChild g₂)
        | .mul _ _ => 0
      else 0 := by
  rw [scalarDeriv]

theorem diffAt_gates [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    (C.diffAt killed u).gates i =
      if C.blocks u ⊂ C.blocks i then
        if i ∈ killed then .zero (C.blocks i \ C.blocks u)
        else match C.gates i with
          | .var _ _ _ => .zero (C.blocks i \ C.blocks u)
          | .zero _ => .zero (C.blocks i \ C.blocks u)
          | .scale g c => .scale g c
          | .add g₁ g₂ => .add g₁ g₂
          | .mul g₁ g₂ =>
            if C.blocks u = C.blocks (liftChild g₁) then
              .scale g₂ (C.scalarDeriv killed u (liftChild g₁))
            else if C.blocks u ⊂ C.blocks (liftChild g₁) then .mul g₁ g₂
            else if C.blocks u = C.blocks (liftChild g₂) then
              .scale g₁ (C.scalarDeriv killed u (liftChild g₂))
            else if C.blocks u ⊂ C.blocks (liftChild g₂) then .mul g₁ g₂
            else .zero (C.blocks i \ C.blocks u)
      else if C.blocks u = C.blocks i then .zero (C.blocks i)
      else if i ∈ killed then .zero (C.blocks i)
      else C.gates i := rfl

theorem depthAt_diffAt_le [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    (C.diffAt killed u).depthAt i ≤ C.depthAt i := by
  rw [depthAt_eq (C.diffAt killed u) i, depthAt_eq C i, diffAt_gates]
  cases C.gates i with
  | var _ _ _ | zero _ =>
    dsimp only
    split_ifs <;> exact Nat.zero_le _
  | scale g _ =>
    have h := C.depthAt_diffAt_le killed u (liftChild g)
    dsimp only
    split_ifs <;> dsimp only
    all_goals first | exact Nat.zero_le _ | exact Nat.succ_le_succ h
  | add g₁ g₂ | mul g₁ g₂ =>
    have h1 := C.depthAt_diffAt_le killed u (liftChild g₁)
    have h2 := C.depthAt_diffAt_le killed u (liftChild g₂)
    dsimp only
    split_ifs <;> dsimp only
    all_goals first
      | exact Nat.zero_le _
      | exact Nat.succ_le_succ (max_le_max h1 h2)
      | exact Nat.succ_le_succ (h1.trans (le_max_left _ _))
      | exact Nat.succ_le_succ (h2.trans (le_max_right _ _))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem depth_diffAt_le [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u : Fin C.size) :
    (C.diffAt killed u).depth ≤ C.depth :=
  Finset.sup_le fun i _ => le_trans (C.depthAt_diffAt_le killed u i) (C.depthAt_le_depth i)

private theorem polyAt_kill_not_subset [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) (hnsub : ¬ C.blocks u ⊆ C.blocks i) :
    (C.kill killed).polyAt i = (C.kill (insert u killed)).polyAt i ∧
      (C.diffAt killed u).polyAt i = (C.kill (insert u killed)).polyAt i := by
  have hP : ∀ ⦃A B⦄, A ⊆ B → ¬ C.blocks u ⊆ B → ¬ C.blocks u ⊆ A := fun _ _ hAB hB hA =>
    hB (hA.trans hAB)
  have hneq (j : Fin C.size) (hj : ¬ C.blocks u ⊆ C.blocks j) :
      j ≠ u ∧ ¬ C.blocks u ⊂ C.blocks j ∧ C.blocks u ≠ C.blocks j :=
    ⟨fun h => hj (h ▸ Subset.rfl), fun h => hj h.subset, fun h => hj h.subset⟩
  refine ⟨polyAt_eq_of_gates_eq (C₁ := C.kill killed) (C₂ := C.kill (insert u killed)) rfl hP
      (fun (j : Fin C.size) hj =>
        show (C.kill killed).gates j = (C.kill (insert u killed)).gates j by
          simp [kill_gates, (hneq j hj).1]) i hnsub,
    (polyAt_eq_of_gates_eq (C₁ := C.kill (insert u killed)) (C₂ := C.diffAt killed u) rfl hP
      (fun (j : Fin C.size) hj =>
        show (C.kill (insert u killed)).gates j = (C.diffAt killed u).gates j by
          obtain ⟨hju, hns, hne⟩ := hneq j hj
          simp [kill_gates, diffAt_gates, hju, hns, hne]) i hnsub).symm⟩

/-- Three-way syntactic multilinearity differentiation identity for `diffAt`. -/
private theorem polyAt_kill_diff_trichotomy [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    (C.blocks u = C.blocks i →
      (C.kill killed).polyAt i =
        (C.kill (insert u killed)).polyAt i +
        MvPolynomial.C (C.scalarDeriv killed u i) * (C.kill killed).polyAt u) ∧
    (C.blocks u ⊂ C.blocks i →
      (C.kill killed).polyAt i =
        (C.kill (insert u killed)).polyAt i +
        (C.diffAt killed u).polyAt i * (C.kill killed).polyAt u) := by
  have ht := C.typed i
  refine ⟨fun heq => ?_, fun hsub => ?_⟩
  · by_cases hk : i ∈ killed
    · rw [polyAt_kill_eq, polyAt_kill_eq, scalarDeriv_eq]
      simp [hk]
    · by_cases hiu : i = u
      · subst hiu
        rw [polyAt_kill_eq C (insert i killed) i, scalarDeriv_eq]
        simp [hk]
      · rw [polyAt_kill_eq, polyAt_kill_eq, scalarDeriv_eq]
        simp only [hk, hiu, mem_insert, or_self, heq.symm, ↓reduceIte]
        cases hg : C.gates i with
        | var _ _ _ | zero _ => simp
        | scale g c =>
          rw [hg] at ht
          dsimp only
          rw [(C.polyAt_kill_diff_trichotomy killed u (liftChild g)).1 (heq.trans ht), map_mul]
          ring
        | add g₁ g₂ =>
          rw [hg] at ht
          dsimp only
          rw [(C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).1 (heq.trans ht.1),
            (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).1 ((heq.trans ht.1).trans ht.2),
            map_add]
          ring
        | mul g₁ g₂ =>
          rw [hg] at ht
          dsimp only
          have hns1 : ¬ C.blocks u ⊆ C.blocks (liftChild g₁) := fun hs =>
            let ⟨_, hb⟩ := C.blocks_nonempty (liftChild g₂)
            disjoint_left.mp ht.1 (hs (heq ▸ ht.2 ▸ mem_union_right _ hb)) hb
          have hns2 : ¬ C.blocks u ⊆ C.blocks (liftChild g₂) := fun hs =>
            let ⟨_, hb⟩ := C.blocks_nonempty (liftChild g₁)
            disjoint_left.mp ht.1 hb (hs (heq ▸ ht.2 ▸ mem_union_left _ hb))
          rw [(C.polyAt_kill_not_subset killed u (liftChild g₁) hns1).1,
            (C.polyAt_kill_not_subset killed u (liftChild g₂) hns2).1]
          simp
  · have hiu : i ≠ u := fun h => hsub.ne (h ▸ rfl)
    rw [polyAt_kill_eq, polyAt_kill_eq, polyAt_eq (C.diffAt killed u) i, diffAt_gates]
    by_cases hk : i ∈ killed
    · simp [hk, hsub]
    · simp only [hk, hiu, mem_insert, or_self, hsub, ↓reduceIte]
      cases hg : C.gates i with
      | var _ _ _ =>
        rw [hg] at ht
        have := Finset.card_lt_card hsub
        have := Finset.card_pos.mpr (C.blocks_nonempty u)
        simp only [ht, card_singleton] at *
        omega
      | zero _ => simp
      | scale g c =>
        rw [hg] at ht
        dsimp only
        rw [(C.polyAt_kill_diff_trichotomy killed u (liftChild g)).2 (ht ▸ hsub)]
        change _ = _ + MvPolynomial.C c * (C.diffAt killed u).polyAt (liftChild (s := C.size) g) * _
        ring
      | add g₁ g₂ =>
        rw [hg] at ht
        dsimp only
        rw [(C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).2 (ht.1 ▸ hsub),
          (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).2 (ht.2 ▸ ht.1 ▸ hsub)]
        change _ = _ + ((C.diffAt killed u).polyAt (liftChild (s := C.size) g₁) +
          (C.diffAt killed u).polyAt (liftChild (s := C.size) g₂)) * _
        ring
      | mul g₁ g₂ =>
        rw [hg] at ht
        dsimp only
        obtain ⟨b, hb⟩ := C.blocks_nonempty u
        have hdisj (h1 : C.blocks u ⊆ C.blocks (liftChild g₁))
            (h2 : C.blocks u ⊆ C.blocks (liftChild g₂)) : False :=
          disjoint_left.mp ht.1 (h1 hb) (h2 hb)
        split_ifs with he1 hs1 he2 hs2 <;> dsimp only
        · have ih2 := C.polyAt_kill_not_subset killed u (liftChild g₂) (hdisj he1.subset)
          change _ = _ +
            (MvPolynomial.C _ * (C.diffAt killed u).polyAt (liftChild (s := C.size) g₂)) * _
          rw [(C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).1 he1, ih2.1, ih2.2]
          ring
        · have ih2 := C.polyAt_kill_not_subset killed u (liftChild g₂) (hdisj hs1.subset)
          change _ = _ + ((C.diffAt killed u).polyAt (liftChild (s := C.size) g₁) *
            (C.diffAt killed u).polyAt (liftChild (s := C.size) g₂)) * _
          rw [(C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).2 hs1, ih2.1, ih2.2]
          ring
        · have ih1 := C.polyAt_kill_not_subset killed u (liftChild g₁) (fun h => hdisj h he2.subset)
          change _ = _ +
            (MvPolynomial.C _ * (C.diffAt killed u).polyAt (liftChild (s := C.size) g₁)) * _
          rw [(C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).1 he2, ih1.1, ih1.2]
          ring
        · have ih1 := C.polyAt_kill_not_subset killed u (liftChild g₁) (fun h => hdisj h hs2.subset)
          change _ = _ + ((C.diffAt killed u).polyAt (liftChild (s := C.size) g₁) *
            (C.diffAt killed u).polyAt (liftChild (s := C.size) g₂)) * _
          rw [(C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).2 hs2, ih1.1, ih1.2]
          ring
        · rw [(C.polyAt_kill_not_subset killed u (liftChild g₁)
                fun h => hs1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, he1⟩)).1,
              (C.polyAt_kill_not_subset killed u (liftChild g₂)
                fun h => hs2 (Finset.ssubset_iff_subset_ne.mpr ⟨h, he2⟩)).1]
          simp
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Single-step formal differentiation identity at root `C.root`. -/
theorem poly_kill_eq_add_mul_diff [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u : Fin C.size) (hsub : C.blocks u ⊂ C.blocks C.root) :
    (C.kill killed).poly =
      (C.kill (insert u killed)).poly + (C.diffAt killed u).poly * (C.kill killed).polyAt u :=
  (C.polyAt_kill_diff_trichotomy killed u C.root).2 hsub

/-- Pivot selection threshold predicate for one level of the caterpillar decomposition. -/
@[expose] def isPivotGate (C : SMCircuit R d t) (D : ℕ) (i : Fin C.size) : Bool :=
  if 2 ≤ D then
    let τ := D / 2 + 1
    match C.gates i with
    | .mul g₁ g₂ =>
      decide (C.blocks i ⊆ C.blocks C.root ∧ τ ≤ (C.blocks i).card ∧
        (C.blocks (liftChild g₁)).card < τ ∧ (C.blocks (liftChild g₂)).card < τ)
    | _ => false
  else
    let b₀ := (C.blocks C.root).min' (C.blocks_nonempty C.root)
    match C.gates i with
    | .var j _ _ => decide (j = b₀)
    | _ => false

/-- Deterministic list of pivot gates for block-size cap `D ≥ 1`. -/
@[expose] def pivotList (C : SMCircuit R d t) (D : ℕ) : List (Fin C.size) :=
  (List.finRange C.size).filter (C.isPivotGate D)

theorem pivotList_nodup (C : SMCircuit R d t) (D : ℕ) : (C.pivotList D).Nodup :=
  (List.nodup_finRange C.size).filter _

theorem pivotList_length_le (C : SMCircuit R d t) (D : ℕ) :
    (C.pivotList D).length ≤ C.size :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

theorem pivot_card_bounds (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D)
    (hgt : D < (C.blocks C.root).card) {u : Fin C.size} (hu : u ∈ C.pivotList D) :
    D / 2 + 1 ≤ (C.blocks u).card ∧ (C.blocks u).card ≤ D ∧
      C.blocks u ⊂ C.blocks C.root := by
  have hp := (List.mem_filter.mp hu).2
  have ht := C.typed u
  unfold isPivotGate at hp
  generalize C.gates u = g at hp ht
  split_ifs at hp with h2
  · cases g with
    | mul g₁ g₂ =>
      simp only [decide_eq_true_eq] at hp
      have hcard : (C.blocks u).card =
          (C.blocks (liftChild g₁)).card + (C.blocks (liftChild g₂)).card := by
        rw [ht.2, Finset.card_union_of_disjoint ht.1]
      exact ⟨hp.2.1, by omega, Finset.ssubset_iff_subset_ne.mpr
        ⟨hp.1, fun heq => by rw [heq] at hcard; omega⟩⟩
    | var _ _ _ | zero _ | scale _ _ | add _ _ => cases hp
  · cases g with
    | var j _ _ =>
      simp only [decide_eq_true_eq] at hp
      have hbmem : j ∈ C.blocks C.root := hp ▸ Finset.min'_mem _ _
      rw [ht, card_singleton]
      exact ⟨by omega, by omega, Finset.ssubset_iff_subset_ne.mpr
        ⟨singleton_subset_iff.mpr hbmem, fun heq => by rw [← heq, card_singleton] at hgt; omega⟩⟩
    | zero _ | scale _ _ | add _ _ | mul _ _ => cases hp

/-- Killing earlier pivots does not alter the polynomial evaluated at any unkilled pivot `u`. -/
theorem polyAt_kill_pivot_eq [CommSemiring R] (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D)
    (hgt : D < (C.blocks C.root).card) {killed : Finset (Fin C.size)}
    (hksub : ∀ w ∈ killed, w ∈ C.pivotList D)
    {u : Fin C.size} (hu : u ∈ C.pivotList D) (huk : u ∉ killed) :
    (C.kill killed).polyAt u = C.polyAt u := by
  have hp := (List.mem_filter.mp hu).2
  unfold isPivotGate at hp
  rw [polyAt_kill_eq, polyAt_eq C u, ite_eq_right huk]
  generalize C.gates u = g at hp ⊢
  split_ifs at hp with h2
  · cases g with
    | mul g₁ g₂ =>
      simp only [decide_eq_true_eq] at hp
      have hsmall (i : Fin C.size) (hi : (C.blocks i).card < D / 2 + 1) :
          (C.kill killed).polyAt i = C.polyAt i :=
        polyAt_eq_of_gates_eq (C₁ := C.kill killed) (C₂ := C) (P := fun B => B.card < D / 2 + 1)
          rfl (fun _ _ hsub h => (Finset.card_le_card hsub).trans_lt h)
          (fun (j : Fin C.size) hj => show (C.kill killed).gates j = C.gates j by
            rw [kill_gates, ite_eq_right fun hk => by
              have := (C.pivot_card_bounds hD hgt (hksub j hk)).1
              change (C.blocks j).card < _ at hj
              omega])
          i hi
      exact congrArg₂ (· * ·) (hsmall _ hp.2.2.1) (hsmall _ hp.2.2.2)
    | var _ _ _ | zero _ | scale _ _ | add _ _ => cases hp
  · cases g with
    | var _ _ _ => rfl
    | zero _ | scale _ _ | add _ _ | mul _ _ => cases hp

private theorem polyAt_kill_eq_zero_of_pred [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (P : Finset (Fin d) → Prop)
    (hvar : ∀ i j idx c, C.gates i = .var j idx c → P (C.blocks i) → i ∈ killed)
    (hmul : ∀ i g₁ g₂, C.gates i = .mul g₁ g₂ → P (C.blocks i) → i ∉ killed →
      P (C.blocks (liftChild g₁)) ∨ P (C.blocks (liftChild g₂)))
    (i : Fin C.size) (hi : P (C.blocks i)) :
    (C.kill killed).polyAt i = 0 := by
  rw [polyAt_kill_eq]
  by_cases hm : i ∈ killed
  · simp [hm]
  · rw [ite_eq_right hm]
    have ht := C.typed i
    cases hg : C.gates i with
    | var j idx c => exact absurd (hvar i j idx c hg hi) hm
    | zero _ => rfl
    | scale g _ =>
      rw [hg] at ht
      dsimp only
      exact mul_eq_zero_of_right _
        (C.polyAt_kill_eq_zero_of_pred killed P hvar hmul (liftChild g) (ht ▸ hi))
    | add g₁ g₂ =>
      rw [hg] at ht
      dsimp only
      rw [C.polyAt_kill_eq_zero_of_pred killed P hvar hmul (liftChild g₁) (ht.1 ▸ hi),
        C.polyAt_kill_eq_zero_of_pred killed P hvar hmul (liftChild g₂) (ht.2 ▸ ht.1 ▸ hi),
        add_zero]
    | mul g₁ g₂ =>
      dsimp only
      rcases hmul i g₁ g₂ hg hi hm with h1 | h2
      · exact mul_eq_zero_of_left (C.polyAt_kill_eq_zero_of_pred killed P hvar hmul _ h1) _
      · exact mul_eq_zero_of_right _ (C.polyAt_kill_eq_zero_of_pred killed P hvar hmul _ h2)
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Setting all pivot gates in `pivotList C D` to `zero` annihilates the root polynomial whenever
`1 ≤ D < (C.blocks C.root).card`. -/
theorem poly_kill_all_pivots [CommSemiring R] (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D)
    (hgt : D < (C.blocks C.root).card) :
    (C.kill (C.pivotList D).toFinset).poly = 0 := by
  by_cases h2 : 2 ≤ D
  · refine C.polyAt_kill_eq_zero_of_pred _ (fun B => B ⊆ C.blocks C.root ∧ D / 2 + 1 ≤ B.card)
      (fun i j _ _ hg hi => by
        have ht := C.typed i
        rw [hg] at ht
        rw [ht, card_singleton] at hi
        omega)
      (fun i g₁ g₂ hg hi hni => ?_) C.root ⟨Subset.rfl, by omega⟩
    have ht := C.typed i
    rw [hg] at ht
    by_contra h
    push Not at h
    have h1 := h.1 (subset_union_left.trans (ht.2 ▸ hi.1))
    have h2' := h.2 (subset_union_right.trans (ht.2 ▸ hi.1))
    apply hni
    simp only [List.mem_toFinset, pivotList, List.mem_filter, List.mem_finRange, true_and,
      isPivotGate, h2, ↓reduceIte, hg, decide_eq_true_eq]
    exact ⟨hi.1, hi.2, by omega, by omega⟩
  · have hD1 : D = 1 := by omega
    subst hD1
    refine C.polyAt_kill_eq_zero_of_pred _
      (fun B => (C.blocks C.root).min' (C.blocks_nonempty C.root) ∈ B)
      (fun i j _ _ hg hi => by
        have ht := C.typed i
        rw [hg] at ht
        rw [ht, mem_singleton] at hi
        simp [pivotList, isPivotGate, hg, hi])
      (fun i g₁ g₂ hg hi _ => by
        have ht := C.typed i
        rw [hg] at ht
        rwa [ht.2, mem_union] at hi)
      C.root (Finset.min'_mem _ _)

/-- Product of root polynomials of a list of factor circuits. -/
@[expose] noncomputable def termPoly [CommSemiring R] (term : List (SMCircuit R d t)) :
    MvPolynomial (Fin d × Fin t) R :=
  (term.map SMCircuit.poly).prod

/-- Sum of `termPoly` over a list of factored terms. -/
@[expose] noncomputable def decompPoly [CommSemiring R]
    (terms : List (List (SMCircuit R d t))) : MvPolynomial (Fin d × Fin t) R :=
  (terms.map termPoly).sum

/-- List of `(killed_prefix, pivot)` pairs produced by scanning `pivots` from left to right. -/
@[expose] def scanKilled {α : Type*} [DecidableEq α] :
    Finset α → List α → List (Finset α × α)
  | _, [] => []
  | acc, u :: rest => (acc, u) :: scanKilled (insert u acc) rest

private theorem scanKilled_length {α : Type*} [DecidableEq α] (acc : Finset α) (l : List α) :
    (scanKilled acc l).length = l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons u rest ih => simp [scanKilled, ih]

private theorem mem_scanKilled_subset {α : Type*} [DecidableEq α] {acc : Finset α}
    {l : List α} (hnd : l.Nodup) (hdisj : ∀ x ∈ l, x ∉ acc)
    {p : Finset α × α} (hp : p ∈ scanKilled acc l) :
    p.2 ∈ l ∧ p.2 ∉ p.1 ∧ (∀ w ∈ p.1, w ∈ acc ∨ w ∈ l) := by
  induction l generalizing acc with
  | nil => cases hp
  | cons u rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hunot, hnd'⟩
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨List.mem_cons_self, hdisj u List.mem_cons_self, fun _ => Or.inl⟩
    · have hdisj' : ∀ x ∈ rest, x ∉ insert u acc := fun x hx hmem => by
        rcases Finset.mem_insert.mp hmem with rfl | hacc
        · exact hunot hx
        · exact hdisj x (List.mem_cons_of_mem u hx) hacc
      rcases ih hnd' hdisj' hrest with ⟨h1, h2, h3⟩
      refine ⟨List.mem_cons_of_mem u h1, h2, fun w hw => ?_⟩
      rcases h3 w hw with hia | hr
      · rcases Finset.mem_insert.mp hia with rfl | ha
        · exact Or.inr List.mem_cons_self
        · exact Or.inl ha
      · exact Or.inr (List.mem_cons_of_mem u hr)

private theorem telescoping_scanKilled [CommSemiring R] (C : SMCircuit R d t)
    (acc : Finset (Fin C.size)) (l : List (Fin C.size))
    (hsub : ∀ u ∈ l, C.blocks u ⊂ C.blocks C.root) :
    (C.kill acc).poly =
      (C.kill (acc ∪ l.toFinset)).poly +
      ((scanKilled acc l).map fun p =>
        (C.kill p.1).polyAt p.2 * (C.diffAt p.1 p.2).poly).sum := by
  induction l generalizing acc with
  | nil => simp [scanKilled]
  | cons u rest ih =>
    have hrec := ih (insert u acc) fun x hx => hsub x (List.mem_cons_of_mem u hx)
    have hunion : insert u acc ∪ rest.toFinset = acc ∪ (u :: rest).toFinset := by
      ext x
      simp only [mem_union, mem_insert, List.toFinset_cons]
      tauto
    rw [hunion] at hrec
    simp only [scanKilled, List.map_cons, List.sum_cons]
    rw [C.poly_kill_eq_add_mul_diff acc u (hsub u List.mem_cons_self), hrec]
    ring

/-- Deterministic zero-blowup caterpillar decomposition of `C` with factor block-size cap `D`.
Each output term is a list of syntactically set-multilinear factor circuits whose root block sets
partition `C.blocks C.root` into nonempty subsets of size at most `D`, each of exact size
`C.size` and depth at most `C.depth`. -/
@[expose] def caterpillarDecomp [CommSemiring R] (C : SMCircuit R d t) (D : ℕ) :
    List (List (SMCircuit R d t)) :=
  if 1 ≤ D ∧ D < (C.blocks C.root).card then
    (scanKilled ∅ (C.pivotList D)).attach.flatMap fun ⟨⟨killed, u⟩, _⟩ =>
      if C.blocks u ⊂ C.blocks C.root then
        let A : SMCircuit R d t := { C with root := u }
        let B : SMCircuit R d t := C.diffAt killed u
        (B.caterpillarDecomp D).map (A :: ·)
      else []
  else [[C]]
termination_by (C.blocks C.root).card
decreasing_by
  rename_i hss
  change ((C.diffAt killed u).blocks C.root).card < (C.blocks C.root).card
  dsimp only [diffAt]
  rw [ite_eq_left hss]
  exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))

theorem caterpillarDecomp_eq [CommSemiring R] (C : SMCircuit R d t) (D : ℕ) :
    C.caterpillarDecomp D =
      if 1 ≤ D ∧ D < (C.blocks C.root).card then
        (scanKilled ∅ (C.pivotList D)).attach.flatMap fun ⟨⟨killed, u⟩, _⟩ =>
          if C.blocks u ⊂ C.blocks C.root then
            ((C.diffAt killed u).caterpillarDecomp D).map ({ C with root := u } :: ·)
          else []
      else [[C]] := by
  rw [caterpillarDecomp]

/-- Total count of gate copies produced across all intermediate differentiated circuits during
`caterpillarDecomp C D`. -/
@[expose] def decompBuildGates [CommSemiring R] (C : SMCircuit R d t) (D : ℕ) : ℕ :=
  if 1 ≤ D ∧ D < (C.blocks C.root).card then
    ((scanKilled ∅ (C.pivotList D)).attach.map fun ⟨⟨killed, u⟩, _⟩ =>
      if C.blocks u ⊂ C.blocks C.root then
        C.size + (C.diffAt killed u).decompBuildGates D
      else 0).sum
  else 0
termination_by (C.blocks C.root).card
decreasing_by
  rename_i hss
  change ((C.diffAt killed u).blocks C.root).card < (C.blocks C.root).card
  dsimp only [diffAt]
  rw [ite_eq_left hss]
  exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))

theorem decompBuildGates_eq [CommSemiring R] (C : SMCircuit R d t) (D : ℕ) :
    C.decompBuildGates D =
      if 1 ≤ D ∧ D < (C.blocks C.root).card then
        ((scanKilled ∅ (C.pivotList D)).attach.map fun ⟨⟨killed, u⟩, _⟩ =>
          if C.blocks u ⊂ C.blocks C.root then
            C.size + (C.diffAt killed u).decompBuildGates D
          else 0).sum
      else 0 := by
  rw [decompBuildGates]

private theorem diffAt_blocks_root [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) {u : Fin C.size} (hss : C.blocks u ⊂ C.blocks C.root) :
    (C.diffAt killed u).blocks (C.diffAt killed u).root = C.blocks C.root \ C.blocks u ∧
      ((C.diffAt killed u).blocks (C.diffAt killed u).root).card =
        (C.blocks C.root).card - (C.blocks u).card ∧
      ((C.diffAt killed u).blocks (C.diffAt killed u).root).card < (C.blocks C.root).card := by
  have hb : (C.diffAt killed u).blocks (C.diffAt killed u).root = C.blocks C.root \ C.blocks u := by
    dsimp only [diffAt]
    rw [ite_eq_left hss]
  exact ⟨hb, hb.symm ▸ Finset.card_sdiff_of_subset hss.subset,
    hb.symm ▸ Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))⟩

private theorem sum_map_scanKilled_le (C : SMCircuit R d t) (D M : ℕ)
    (f : {p // p ∈ scanKilled ∅ (C.pivotList D)} → ℕ) (hf : ∀ x, f x ≤ M) :
    ((scanKilled ∅ (C.pivotList D)).attach.map f).sum ≤ C.size * M :=
  calc ((scanKilled ∅ (C.pivotList D)).attach.map f).sum
      ≤ ((scanKilled ∅ (C.pivotList D)).attach.map f).length * M :=
        (List.sum_le_length_nsmul _ M fun n hn => by
          rcases List.mem_map.mp hn with ⟨x, _, rfl⟩
          exact hf x).trans_eq (smul_eq_mul _ _)
    _ ≤ C.size * M := by
        rw [List.length_map, List.length_attach, scanKilled_length]
        exact Nat.mul_le_mul_right M (C.pivotList_length_le D)

private theorem div_step_le {k c D : ℕ} (hgt : D < k)
    (hge : D / 2 + 1 ≤ c) (hle : c ≤ D) :
    (k - c - 1) / (D / 2 + 1) + 1 ≤ (k - 1) / (D / 2 + 1) := by
  set τ := D / 2 + 1
  calc (k - c - 1) / τ + 1
      ≤ (k - 1 - τ) / τ + 1 := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    _ = (k - 1 - τ + τ) / τ := (Nat.add_div_right _ (Nat.succ_pos _)).symm
    _ = (k - 1) / τ := by rw [Nat.sub_add_cancel (by omega)]

private theorem depthAt_reroot (C : SMCircuit R d t) (u i : Fin C.size) :
    ({ C with root := u } : SMCircuit R d t).depthAt i = C.depthAt i := by
  rw [depthAt_eq { C with root := u } i, depthAt_eq C i]
  cases C.gates i with
  | var _ _ _ | zero _ => rfl
  | scale g _ => exact congrArg (· + 1) (depthAt_reroot C u (liftChild g))
  | add g₁ g₂ | mul g₁ g₂ =>
    exact congrArg (· + 1) (congrArg₂ max
      (depthAt_reroot C u (liftChild g₁)) (depthAt_reroot C u (liftChild g₂)))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- **Zero-blowup caterpillar decomposition theorem.** Over any commutative semiring `R`, for any
circuit `C` of size `s = C.size ≥ 1`, depth `Δ = C.depth`, root degree `k = (C.blocks C.root).card`,
and block-size cap `D ≥ 1` with threshold `τ = D / 2 + 1`, `C.caterpillarDecomp D` produces a list
of factored product terms such that:
1. their sum of products equals `C.poly`,
2. the number of terms is at most `s ^ ((k - 1) / τ)`,
3. each term has at most `1 + (k - 1) / τ` factors whose root block sets form a pairwise disjoint
   partition of `C.blocks C.root`, and
4. every factor circuit has exact size `s`, depth at most `Δ`, and root block size in `[1, D]`. -/
theorem caterpillarDecomp_spec [CommSemiring R] (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D) :
    let τ := D / 2 + 1
    let k := (C.blocks C.root).card
    let terms := C.caterpillarDecomp D
    decompPoly terms = C.poly ∧
    terms.length ≤ C.size ^ ((k - 1) / τ) ∧
    (∀ term ∈ terms,
      term.length ≤ 1 + (k - 1) / τ ∧
      (term.map fun F => F.blocks F.root).Pairwise Disjoint ∧
      (term.map fun F => F.blocks F.root).foldr (· ∪ ·) ∅ = C.blocks C.root ∧
      ∀ F ∈ term,
        F.size = C.size ∧ F.depth ≤ C.depth ∧
        1 ≤ (F.blocks F.root).card ∧ (F.blocks F.root).card ≤ D) := by
  dsimp only
  set τ := D / 2 + 1
  set k := (C.blocks C.root).card
  rw [caterpillarDecomp_eq]
  by_cases hgt : D < k
  · rw [ite_eq_left ⟨hD, hgt⟩]
    set pairs := scanKilled ∅ (C.pivotList D)
    have hp_info : ∀ p ∈ pairs,
        p.2 ∈ C.pivotList D ∧ p.2 ∉ p.1 ∧ (∀ w ∈ p.1, w ∈ C.pivotList D) := fun p hp => by
      rcases mem_scanKilled_subset (C.pivotList_nodup D) (fun _ _ => notMem_empty _) hp
        with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun w hw => (h3 w hw).resolve_left (notMem_empty w)⟩
    have hdiv_ge : 1 ≤ (k - 1) / τ := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have hsum_flatMap (l : List {p // p ∈ pairs}) (f : _ → List (List (SMCircuit R d t))) :
          decompPoly (l.flatMap f) = (l.map fun x => decompPoly (f x)).sum := by
        induction l with
        | nil => rfl
        | cons _ _ ih =>
          simp only [decompPoly, List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]
      have hterm_eq : ∀ x ∈ pairs.attach,
          decompPoly (if C.blocks x.val.2 ⊂ C.blocks C.root then
              ((C.diffAt x.val.1 x.val.2).caterpillarDecomp D).map ({ C with root := x.val.2 } :: ·)
            else []) =
          (C.kill x.val.1).polyAt x.val.2 * (C.diffAt x.val.1 x.val.2).poly := by
        rintro ⟨⟨killed, u⟩, hx⟩ _
        dsimp only
        rcases hp_info ⟨killed, u⟩ hx with ⟨hu_piv, huk, hksub⟩
        have hss := (C.pivot_card_bounds hD hgt hu_piv).2.2
        have ihB := (C.diffAt killed u).caterpillarDecomp_spec hD
        have hA : ({ C with root := u } : SMCircuit R d t).poly = (C.kill killed).polyAt u :=
          (polyAt_eq_of_gates_eq (C₁ := { C with root := u }) (C₂ := C) (P := fun _ => True)
            rfl (fun _ _ _ _ => trivial) (fun _ _ => rfl) u trivial).trans
            (C.polyAt_kill_pivot_eq hD hgt hksub hu_piv huk).symm
        rw [ite_eq_left hss, decompPoly, List.map_map]
        have hmul (ts : List (List (SMCircuit R d t))) :
            (ts.map (termPoly ∘ ({ C with root := u } :: ·))).sum =
              ({ C with root := u } : SMCircuit R d t).poly * decompPoly ts := by
          induction ts with
          | nil => simp [decompPoly]
          | cons _ _ iht => simp [termPoly, decompPoly, mul_add, iht]
        rw [hmul, hA, ihB.1]
      rw [hsum_flatMap, List.map_congr_left hterm_eq,
        pairs.attach_map_val (f := fun p => (C.kill p.1).polyAt p.2 * (C.diffAt p.1 p.2).poly)]
      have htel := C.telescoping_scanKilled ∅ (C.pivotList D)
        fun u hu => (C.pivot_card_bounds hD hgt hu).2.2
      rw [Finset.empty_union, C.poly_kill_all_pivots hD hgt, zero_add] at htel
      exact htel.symm.trans (C.polyAt_kill_empty C.root)
    · rw [List.length_flatMap]
      refine (C.sum_map_scanKilled_le D (C.size ^ ((k - 1) / τ - 1)) _
        fun ⟨⟨killed, u⟩, hx⟩ => ?_).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hdiv_ge])
      dsimp only
      have hu_piv : u ∈ C.pivotList D := (hp_info (killed, u) hx).1
      rcases C.pivot_card_bounds hD hgt hu_piv with ⟨hge, hle, hss⟩
      have hd := div_step_le hgt hge hle
      rw [ite_eq_left hss, List.length_map]
      refine ((C.diffAt killed u).caterpillarDecomp_spec hD).2.1.trans ?_
      change C.size ^ ((((C.diffAt killed u).blocks (C.diffAt killed u).root).card - 1) / τ) ≤ _
      rw [(C.diffAt_blocks_root killed hss).2.1]
      exact Nat.pow_le_pow_right C.size_pos (by dsimp only [τ, k] at *; omega)
    · intro term hterm
      rcases List.mem_flatMap.mp hterm with ⟨⟨⟨killed, u⟩, hx⟩, _, hterm'⟩
      dsimp only at hterm'
      have hu_piv : u ∈ C.pivotList D := (hp_info (killed, u) hx).1
      rcases C.pivot_card_bounds hD hgt hu_piv with ⟨hge, hle, hss⟩
      rw [ite_eq_left hss, List.mem_map] at hterm'
      rcases hterm' with ⟨rest, hrest, rfl⟩
      have ihB := ((C.diffAt killed u).caterpillarDecomp_spec hD).2.2 rest hrest
      obtain ⟨hBroot, hBcard, _⟩ := C.diffAt_blocks_root killed hss
      have hd := div_step_le hgt hge hle
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 := ihB.1
        rw [hBcard] at h1
        simp only [List.length_cons]
        dsimp only [τ, k] at *
        omega
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun B hB => ?_, ihB.2.1⟩
        let rec hsub_fold : ∀ {ls : List (Finset (Fin d))}, B ∈ ls → B ⊆ ls.foldr (· ∪ ·) ∅
          | [], h => nomatch h
          | _ :: _, h => (List.mem_cons.mp h).elim (fun e => e ▸ subset_union_left)
              fun h' => (hsub_fold h').trans subset_union_right
        exact disjoint_sdiff_self_right.mono_right (hBroot ▸ ihB.2.2.1 ▸ hsub_fold hB)
      · simp only [List.map_cons, List.foldr_cons, ihB.2.2.1, hBroot]
        exact Finset.union_sdiff_of_subset hss.subset
      · intro F hF
        rcases List.mem_cons.mp hF with rfl | hFr
        · exact ⟨rfl, Finset.sup_le fun i _ =>
              le_of_eq_of_le (depthAt_reroot C u i) (C.depthAt_le_depth i),
            Finset.card_pos.mpr (C.blocks_nonempty u), hle⟩
        · rcases ihB.2.2.2 F hFr with ⟨hsF, hdF, hc1, hc2⟩
          exact ⟨hsF, hdF.trans (C.depth_diffAt_le killed u), hc1, hc2⟩
  · rw [ite_eq_right (fun h => hgt h.2)]
    exact ⟨by simp [decompPoly, termPoly], by simp [Nat.one_le_pow _ _ C.size_pos], by
      simp [C.blocks_nonempty C.root, show (C.blocks C.root).card ≤ D by omega]⟩
termination_by (C.blocks C.root).card
decreasing_by all_goals exact (C.diffAt_blocks_root killed hss).2.2

/-- Explicit upper bound on total intermediate gate copies created across `caterpillarDecomp`:
`decompBuildGates C D ≤ ((k - 1) / τ) * s ^ (1 + (k - 1) / τ)` (matching both `s = 1` and
`s ≥ 2`). -/
theorem decompBuildGates_le [CommSemiring R] (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D) :
    C.decompBuildGates D ≤
      ((C.blocks C.root).card - 1) / (D / 2 + 1) *
        C.size ^ (1 + ((C.blocks C.root).card - 1) / (D / 2 + 1)) := by
  set τ := D / 2 + 1
  set k := (C.blocks C.root).card
  rw [decompBuildGates_eq]
  by_cases hgt : D < k
  · rw [ite_eq_left ⟨hD, hgt⟩]
    set m := (k - 1) / τ
    have hm_pos : 1 ≤ m := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by omega)
    refine (C.sum_map_scanKilled_le D (m * C.size ^ m) _ fun ⟨⟨killed, u⟩, hx⟩ => ?_).trans_eq
      (by rw [Nat.add_comm 1 m, pow_succ']; ring)
    dsimp only
    have hu_piv : u ∈ C.pivotList D :=
      (mem_scanKilled_subset (C.pivotList_nodup D) (fun _ _ => notMem_empty _) hx).1
    rcases C.pivot_card_bounds hD hgt hu_piv with ⟨hge, hle, hss⟩
    rw [ite_eq_left hss]
    have ih := (C.diffAt killed u).decompBuildGates_le hD
    rw [(C.diffAt_blocks_root killed hss).2.1] at ih
    set m' := (k - (C.blocks u).card - 1) / τ
    have hm' : m' + 1 ≤ m := div_step_le hgt hge hle
    have hpow1 : C.size ≤ C.size ^ m := by
      simpa only [pow_one] using Nat.pow_le_pow_right C.size_pos hm_pos
    have hpow2 : C.size ^ (1 + m') ≤ C.size ^ m :=
      Nat.pow_le_pow_right C.size_pos (by omega)
    calc C.size + (C.diffAt killed u).decompBuildGates D
        ≤ C.size ^ m + m' * C.size ^ (1 + m') := Nat.add_le_add hpow1 ih
      _ ≤ C.size ^ m + (m - 1) * C.size ^ m :=
          Nat.add_le_add_left (Nat.mul_le_mul (by omega) hpow2) _
      _ = (1 + (m - 1)) * C.size ^ m := by ring
      _ = m * C.size ^ m := by rw [Nat.add_sub_cancel' hm_pos]
  · rw [ite_eq_right (fun h => hgt h.2)]
    exact Nat.zero_le _
termination_by (C.blocks C.root).card
decreasing_by exact (C.diffAt_blocks_root killed hss).2.2

end SMCircuit

end Cslib.Circuits.Arithmetic.SetMultilinearPIT
