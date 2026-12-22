/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Cell
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.LocalKraus

/-!
# Support after a sequence of queries

A table starts in a uniform superposition. A device can query a superposition of
addresses, so there need not be a single set of queried cells. Instead, after `k`
queries the joint vector lies in the span of states that are uniform outside some
set of at most `k` cells. This is the recording argument of [Zhandry2019].

## Main results

* `sparse_allPlus` gives the initial bound.
* `Sparse.onDevice_apply` preserves the bound under device operations.
* `Sparse.ctrl_apply` increases it by at most one per query, for each outcome separately.
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix TableRegister

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {D : Type*} [Fintype D] [DecidableEq D]

/-- `φ` is supported on `S` if it passes the test `uniformAt y` at every address `y ∉ S`. -/
@[expose]
def Supported (S : Finset X) (φ : EuclideanSpace ℂ (D × Table V)) : Prop :=
  ∀ y ∉ S, (uniformAt V D y).toEuclideanLin φ = φ

/-- `φ` is `k`-sparse if it is a sum of vectors each supported on at most `k` addresses. -/
@[expose]
def Sparse (k : ℕ) (φ : EuclideanSpace ℂ (D × Table V)) : Prop :=
  φ ∈ Submodule.span ℂ {ψ | ∃ S : Finset X, S.card ≤ k ∧ Supported S ψ}

/-- The purified state is `0`-sparse. -/
theorem sparse_allPlus (ψ : EuclideanSpace ℂ D) :
    Sparse 0 (allPlus (V := V) ψ) :=
  Submodule.subset_span ⟨∅, by simp, fun y _ => uniformAt_allPlus y ψ⟩

variable {S : Finset X} {k k' : ℕ} {φ : EuclideanSpace ℂ (D × Table V)}

theorem Supported.sparse (h : Supported S φ) (hS : S.card ≤ k) : Sparse k φ :=
  Submodule.subset_span ⟨S, hS, h⟩

theorem Sparse.mono (hk : k ≤ k') (h : Sparse k φ) : Sparse k' φ := by
  unfold Sparse at h ⊢
  refine Submodule.span_mono ?_ h
  rintro ψ ⟨S, hS, hψ⟩
  exact ⟨S, hS.trans hk, hψ⟩

/-- A linear map that sends every vector supported on at most `k` addresses to a `k'`-sparse vector
sends every `k`-sparse vector to a `k'`-sparse vector. -/
theorem Sparse.map_of_supported
    (f : EuclideanSpace ℂ (D × Table V) →ₗ[ℂ] EuclideanSpace ℂ (D × Table V))
    (hf : ∀ (S : Finset X) ψ, S.card ≤ k → Supported S ψ → Sparse k' (f ψ)) (h : Sparse k φ) :
    Sparse k' (f φ) := by
  unfold Sparse at h
  refine (Submodule.span_le (p := (Submodule.span ℂ
    {ψ | ∃ S : Finset X, S.card ≤ k' ∧ Supported S ψ}).comap f)).2 ?_ h
  rintro ψ ⟨S, hS, hψ⟩
  exact hf S ψ hS hψ

/-! ## Closure under the operators of the purified oracle -/

theorem Supported.onDevice_apply (G : Matrix D D ℂ) (h : Supported S φ) :
    Supported S ((onDevice G).toEuclideanLin φ) := fun y hy => by
  have hc : Commute (uniformAt V D y) (onDevice G) :=
    onRegister_commute_onDevice y (plusProj V y) G
  rw [toEuclideanLin_comm_apply hc, h y hy]

/-- A controlled operator that looks only at the registers of `S'` moves the support from `S` to
`S ∪ S'`. -/
theorem Supported.ctrl_apply {K : Table V → Matrix D D ℂ} (S' : Finset X)
    (hK : ∀ T T' : Table V, (∀ x ∈ S', T x = T' x) → K T = K T') (h : Supported S φ) :
    Supported (S ∪ S') ((ctrl K).toEuclideanLin φ) := fun y hy => by
  rw [Finset.mem_union, not_or] at hy
  have hc : Commute (uniformAt V D y) (ctrl K) := by
    rw [uniformAt]
    refine (ctrl_commute_onRegister y ?_ (plusProj V y)).symm
    exact fun T T' hT => hK T T' fun x hx => hT x fun hxy => hy.2 (hxy ▸ hx)
  rw [toEuclideanLin_comm_apply hc, h y hy.1]

theorem Sparse.onDevice_apply (G : Matrix D D ℂ) (h : Sparse k φ) :
    Sparse k ((onDevice G).toEuclideanLin φ) :=
  h.map_of_supported _ fun _ _ hS hψ => (hψ.onDevice_apply G).sparse hS

/-- Each outcome of a local query increases the sparsity bound by at most one. -/
theorem Sparse.ctrl_apply {Rep : Type*} [Fintype Rep] {Q : Rep → Table V → Matrix D D ℂ}
    {A : Option X → Matrix D D ℂ} (hQ : IsLocalKraus Q A) (r : Rep) (h : Sparse k φ) :
    Sparse (k + 1) ((ctrl (Q r)).toEuclideanLin φ) := by
  rw [hQ.ctrl_eq_sum r, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a _ => h.map_of_supported _ fun S ψ hS hψ => ?_
  rcases a with _ | x
  · refine (hψ.ctrl_apply ∅ fun T T' _ => hQ.local_none r T T').sparse ?_
    rw [Finset.union_empty]
    exact hS.trans (Nat.le_succ _)
  · refine (hψ.ctrl_apply {x} fun T T' hT =>
      hQ.local_some r x T T' (hT x (Finset.mem_singleton_self x))).sparse ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_singleton]
    exact Nat.add_le_add_right hS 1

end Cslib.Quantum.PurifiedOracle
