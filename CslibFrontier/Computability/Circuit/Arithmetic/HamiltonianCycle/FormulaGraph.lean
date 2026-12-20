/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.SubstMatrix
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.Data.List.ConsecutivePairs

/-!
# Gated Two-Terminal Series-Parallel DAGs and Hamiltonian Cycle Projection Padding

This module provides two characteristic-free (`[CommSemiring K]`) ingredients for Valiant's
all-characteristic `VNP`-completeness of the directed Hamiltonian cycle polynomial `hcFamily K`:

1. **Hamiltonian cycle specialization matrices and vertex-subdivision padding**
   (`IsSubstMatrix.isProjection_hamiltonianCycleSum`, `subdivideMatrix`,
   `hamiltonianCycleSum_subdivideMatrix`, `IsSubstMatrix.isProjection_hamiltonianCycleSum_of_le`):
   any specialization matrix `M` over `MvPolynomial (Fin n) K` on a nonempty type `α` yields a
   Valiant projection of `(genericMatrix K N).hamiltonianCycleSum` for every dimension
   `N ≥ Fintype.card α`, by subdividing a vertex `v₀` into a forced weight-`1` chain.
2. **Gated two-terminal series-parallel DAG compilation of arithmetic formulas** (`GatedDAG`,
   `GatedDAG.ofFormula`, `GatedDAG.evalPoly_ofFormula`, `GatedDAG.numInternal_ofFormula_le`,
   `GatedDAG.gatedEdgeCount_ofFormula_le`):
   every formula `F : Formula (arithSignature K) (n + m)` compiles inductively into a simple,
   strictly topologically ordered acyclic graph on `k + 2` vertices (`0` = source, `1..k` =
   internal vertices, `k + 1` = sink) with `1 ≤ k ≤ 2 * F.size + 1`, at most `F.size + 1`
   Boolean-gated edges, no direct source-to-sink edge, and exact active-path sum equal to
   `projection (booleanAssignment α) (F.eval ...)`.

## Main definitions

* `Cslib.Circuits.Arithmetic.subdivideMatrix`: vertex subdivision of a matrix at `v₀` inserting a
  forced weight-`1` outgoing step `some v₀ → none`.
* `Cslib.Circuits.Arithmetic.GatedDAG`: simple, topologically ordered two-terminal DAG on `k`
  internal vertices with substitution-entry edge weights and optional Boolean variable gates.
* `Cslib.Circuits.Arithmetic.GatedDAG.ofFormula`: inductive compilation of arithmetic formulas.

## Main results

* `Cslib.Circuits.Arithmetic.hamiltonianCycleSum_subdivideMatrix`: vertex subdivision preserves
  `Matrix.hamiltonianCycleSum` over every commutative semiring.
* `Cslib.Circuits.Arithmetic.IsSubstMatrix.isProjection_hamiltonianCycleSum_of_le`: monotone
  dimension padding for projections of `hcFamily K`.
* `Cslib.Circuits.Arithmetic.GatedDAG.evalPoly_ofFormula`: exact active-path evaluation identity
  for `GatedDAG.ofFormula F`.
* `Cslib.Circuits.Arithmetic.GatedDAG.numInternal_ofFormula_le`,
  `Cslib.Circuits.Arithmetic.GatedDAG.gatedEdgeCount_ofFormula_le`: linear size bounds.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000],
  Chapter 2
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Equiv Cslib.Circuits

universe u

/-! ### 1. Specialization Matrices and Vertex-Subdivision Padding for `hamiltonianCycleSum` -/

section HCPadding

/-- Applying `projection ρ` to `(genericMatrix K m).hamiltonianCycleSum` yields the Hamiltonian
cycle sum of the specialized matrix. -/
private theorem projection_hamiltonianCycleSum_genericMatrix {K : Type u} [CommSemiring K]
    {σ : Type*} {m : ℕ} (ρ : Fin (m * m) → σ ⊕ K) :
    projection ρ (genericMatrix K m).hamiltonianCycleSum =
      (Matrix.of fun i j : Fin m =>
        Sum.elim X (fun a => C a) (ρ (finProdFinEquiv (i, j)))).hamiltonianCycleSum := by
  rw [AlgHom.map_hamiltonianCycleSum]
  exact congrArg Matrix.hamiltonianCycleSum (Matrix.ext fun i j => by
    simp only [genericMatrix, Matrix.map_apply, Matrix.of_apply, projection_X])

/-- The Hamiltonian cycle sum of a square specialization matrix on a finite type `α` is a Valiant
projection of `(genericMatrix K (Fintype.card α)).hamiltonianCycleSum`. -/
theorem IsSubstMatrix.isProjection_hamiltonianCycleSum {K : Type u} [CommSemiring K]
    {α σ : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α (MvPolynomial σ K)}
    (hM : IsSubstMatrix M) :
    IsProjection M.hamiltonianCycleSum
      (genericMatrix K (Fintype.card α)).hamiltonianCycleSum := by
  choose ρ hρ using hM
  let e := (Fintype.equivFin α).symm
  refine ⟨fun idx =>
    let pq := finProdFinEquiv.symm idx
    ρ (e pq.1) (e pq.2), ?_⟩
  rw [projection_hamiltonianCycleSum_genericMatrix, ← M.hamiltonianCycleSum_submatrix_equiv e]
  exact congrArg Matrix.hamiltonianCycleSum (Matrix.ext fun i j => by
    simpa only [Matrix.of_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] using
      hρ (e i) (e j))

/-- Vertex subdivision of `M : Matrix α α R` at `v₀ : α`: replaces outgoing edges of `some v₀` with
a forced weight-`1` step `some v₀ → none` followed by `none → some j` of weight `M v₀ j`. -/
@[expose] def subdivideMatrix {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (M : Matrix α α R) (v₀ : α) : Matrix (Option α) (Option α) R :=
  Matrix.of fun x y =>
    match x, y with
    | some i, none => if i = v₀ then 1 else 0
    | none, some j => M v₀ j
    | some i, some j => if i = v₀ then 0 else M i j
    | none, none => 0

theorem isSubstMatrix_subdivideMatrix {K : Type u} [CommSemiring K] {α σ : Type*} [DecidableEq α]
    {M : Matrix α α (MvPolynomial σ K)} (hM : IsSubstMatrix M) (v₀ : α) :
    IsSubstMatrix (subdivideMatrix M v₀) := by
  rintro (_ | i) (_ | j) <;> dsimp only [subdivideMatrix, Matrix.of_apply]
  · exact .zero
  · exact hM v₀ j
  · split_ifs <;> [exact .one; exact .zero]
  · split_ifs <;> [exact .zero; exact hM i j]

private def liftOptionPerm {α : Type*} [DecidableEq α] (v₀ : α) (σ : Perm α) :
    Perm (Option α) :=
  (Equiv.optionCongr σ : Perm (Option α)) * Equiv.swap (none : Option α) (some v₀)

private theorem liftOptionPerm_none {α : Type*} [DecidableEq α] (v₀ : α) (σ : Perm α) :
    liftOptionPerm v₀ σ none = some (σ v₀) := by
  simp only [liftOptionPerm, Perm.mul_apply, swap_apply_left, optionCongr_apply, Option.map_some]

private theorem liftOptionPerm_some_self {α : Type*} [DecidableEq α] (v₀ : α) (σ : Perm α) :
    liftOptionPerm v₀ σ (some v₀) = none := by
  simp only [liftOptionPerm, Perm.mul_apply, swap_apply_right, optionCongr_apply, Option.map_none]

private theorem liftOptionPerm_some_of_ne {α : Type*} [DecidableEq α] (v₀ : α) (σ : Perm α)
    {i : α} (hi : i ≠ v₀) : liftOptionPerm v₀ σ (some i) = some (σ i) := by
  have hne : (some i : Option α) ≠ some v₀ := fun h => hi (Option.some.inj h)
  simp only [liftOptionPerm, Perm.mul_apply, swap_apply_of_ne_of_ne (Option.some_ne_none i) hne,
    optionCongr_apply, Option.map_some]

private theorem isCycleOn_liftOptionPerm {α : Type*} [Fintype α] [DecidableEq α]
    (v₀ : α) {σ : Perm α} (hσ : σ.IsCycleOn ((univ : Finset α) : Set α)) :
    (liftOptionPerm v₀ σ).IsCycleOn Set.univ := by
  let τ : Perm (Option α) := liftOptionPerm v₀ σ
  have hreach : ∀ x : Option α, τ.SameCycle x (some v₀) := by
    rintro (_ | i)
    · exact ⟨-1, by
        rw [zpow_neg_one, Perm.inv_eq_iff_eq]
        exact (liftOptionPerm_some_self v₀ σ).symm⟩
    · classical
      have hex : ∃ k : ℕ, (σ ^ k) i = v₀ := by
        obtain ⟨k, _, hk⟩ := hσ.exists_pow_eq (mem_univ i) (mem_univ v₀)
        exact ⟨k, hk⟩
      have hpow : ∀ m ≤ Nat.find hex, (τ ^ m) (some i) = some ((σ ^ m) i) := fun m => by
        induction m with
        | zero => exact fun _ => rfl
        | succ m ih =>
          intro hm
          rw [pow_succ', Perm.mul_apply, ih (by omega),
            liftOptionPerm_some_of_ne v₀ σ (Nat.find_min hex (by omega)), pow_succ', Perm.mul_apply]
      exact ⟨(Nat.find hex : ℤ), by rw [zpow_natCast, hpow _ le_rfl, Nat.find_spec hex]⟩
  exact ⟨Set.bijOn_univ.2 τ.bijective, fun x _ y _ => (hreach x).trans (hreach y).symm⟩

private theorem isCycleOn_of_liftOptionPerm {α : Type*} [Fintype α] [DecidableEq α]
    (v₀ : α) {σ : Perm α}
    (hτ : (liftOptionPerm v₀ σ).IsCycleOn ((univ : Finset (Option α)) : Set (Option α))) :
    σ.IsCycleOn Set.univ := by
  have hstep : ∀ (t : ℕ) (i : α),
      (((liftOptionPerm v₀ σ) ^ t) (some i)).elim (σ.SameCycle i v₀) (σ.SameCycle i) := fun t => by
    induction t with
    | zero => exact fun i => Perm.SameCycle.refl σ i
    | succ t ih =>
      intro i
      rw [pow_succ', Perm.mul_apply]
      have hi := ih i
      cases h : ((liftOptionPerm v₀ σ) ^ t) (some i) with
      | none =>
        rw [h] at hi
        rw [liftOptionPerm_none]
        exact hi.trans ⟨1, zpow_one σ ▸ rfl⟩
      | some j =>
        rw [h] at hi
        by_cases hjv : j = v₀
        · subst hjv
          rw [liftOptionPerm_some_self]
          exact hi
        · rw [liftOptionPerm_some_of_ne v₀ σ hjv]
          exact hi.trans ⟨1, zpow_one σ ▸ rfl⟩
  refine ⟨Set.bijOn_univ.2 σ.bijective, fun i _ j _ => ?_⟩
  obtain ⟨t, _, ht⟩ := hτ.exists_pow_eq (mem_univ (some i)) (mem_univ (some j))
  simpa only [ht, Option.elim_some] using hstep t i

/-- **Vertex subdivision preserves `Matrix.hamiltonianCycleSum`**: subdividing `v₀` into
`some v₀ → none` leaves the Hamiltonian cycle sum unchanged over every commutative semiring `R`. -/
theorem hamiltonianCycleSum_subdivideMatrix {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (M : Matrix α α R) (v₀ : α) :
    (subdivideMatrix M v₀).hamiltonianCycleSum = M.hamiltonianCycleSum := by
  classical
  unfold Matrix.hamiltonianCycleSum
  let S_good := univ.filter fun τ : Perm (Option α) => τ.IsCycleOn Set.univ ∧ τ (some v₀) = none
  rw [← Finset.sum_subset (s₁ := S_good)
    (fun τ hτ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hτ).2.1⟩)
    fun τ hτ hnot => by
      simp only [S_good, mem_filter, mem_univ, true_and] at hτ hnot
      refine Finset.prod_eq_zero (mem_univ (some v₀)) ?_
      cases hval : τ (some v₀) with
      | none => exact absurd ⟨hτ, hval⟩ hnot
      | some j => exact ite_eq_left rfl]
  symm
  refine Finset.sum_bij (fun σ _ => liftOptionPerm v₀ σ)
    (fun σ hσ => by
      simp only [S_good, mem_filter, mem_univ, true_and] at hσ ⊢
      exact ⟨isCycleOn_liftOptionPerm v₀ (by simpa only [Finset.coe_univ] using hσ),
        liftOptionPerm_some_self v₀ σ⟩)
    (fun σ₁ _ σ₂ _ heq => Equiv.ext fun i => Option.some.inj <| by
      simpa only [optionCongr_apply, Option.map_some] using
        Equiv.congr_fun (mul_right_cancel heq) (some i))
    (fun τ hτ => by
      simp only [S_good, mem_filter, mem_univ, true_and] at hτ
      let τ' : Perm (Option α) := τ * Equiv.swap none (some v₀)
      have hfix : τ' none = none := by
        simp only [τ', Perm.mul_apply, swap_apply_left, hτ.2]
      have hcong : (Equiv.optionCongr (Equiv.removeNone τ') : Perm (Option α)) = τ' :=
        Equiv.ext fun
        | none => by simp only [optionCongr_apply, Option.map_none, hfix]
        | some i => by
          change some (Equiv.removeNone τ' i) = τ' (some i)
          cases hval : τ' (some i) with
          | none => exact nomatch τ'.injective (hval.trans hfix.symm)
          | some j => exact (Equiv.removeNone_some τ' ⟨j, hval⟩).trans hval
      have hτ_eq : liftOptionPerm v₀ (Equiv.removeNone τ') = τ := by
        simp only [liftOptionPerm, hcong, τ', mul_assoc, swap_mul_self, mul_one]
      exact ⟨Equiv.removeNone τ', mem_filter.2 ⟨mem_univ _, isCycleOn_of_liftOptionPerm v₀
        (by simpa only [Finset.coe_univ, hτ_eq] using hτ.1)⟩, hτ_eq⟩)
    (fun σ _ => ?_)
  rw [Fintype.prod_option, ← Finset.mul_prod_erase univ (fun i => M i (σ i)) (mem_univ v₀),
    ← Finset.mul_prod_erase univ _ (mem_univ v₀), liftOptionPerm_none, liftOptionPerm_some_self]
  simp only [subdivideMatrix, Matrix.of_apply, ↓reduceIte, one_mul]
  refine congrArg (M v₀ (σ v₀) * ·) (Finset.prod_congr rfl fun i hi => ?_)
  have hne : i ≠ v₀ := (mem_erase.1 hi).1
  simp only [liftOptionPerm_some_of_ne v₀ σ hne, hne, ↓reduceIte]

/-- **Monotone dimension padding for specialization-matrix `hamiltonianCycleSum` projections**:
if `M : Matrix α α (MvPolynomial σ K)` satisfies `IsSubstMatrix M` on a nonempty type `α`, then
`M.hamiltonianCycleSum` is a Valiant projection of `(genericMatrix K N).hamiltonianCycleSum` for
every dimension `N ≥ Fintype.card α`. -/
theorem IsSubstMatrix.isProjection_hamiltonianCycleSum_of_le {K : Type u} [CommSemiring K]
    {α σ : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α (MvPolynomial σ K)}
    (hM : IsSubstMatrix M) (v₀ : α) {N : ℕ} (hN : Fintype.card α ≤ N) :
    IsProjection M.hamiltonianCycleSum (genericMatrix K N).hamiltonianCycleSum := by
  have hpad : ∀ (p : ℕ), ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β)
      (B : Matrix β β (MvPolynomial σ K)),
      Fintype.card β = Fintype.card α + p ∧ IsSubstMatrix B ∧
        B.hamiltonianCycleSum = M.hamiltonianCycleSum ∧ Nonempty β := by
    intro p
    induction p with
    | zero =>
      let e := (Fintype.equivFin α).symm
      exact ⟨Fin (Fintype.card α), inferInstance, inferInstance, M.submatrix e e,
        by rw [Fintype.card_fin, add_zero], hM.submatrix e e,
        M.hamiltonianCycleSum_submatrix_equiv e, ⟨e.symm v₀⟩⟩
    | succ p ih =>
      obtain ⟨β, _, _, B, hcard, hB, hsum, ⟨b₀⟩⟩ := ih
      exact ⟨Option β, inferInstance, inferInstance, subdivideMatrix B b₀,
        by
          rw [Fintype.card_option, hcard]
          omega,
        isSubstMatrix_subdivideMatrix hB b₀,
        (hamiltonianCycleSum_subdivideMatrix B b₀).trans hsum, ⟨none⟩⟩
  obtain ⟨β, _, _, B, hcard, hB, hsum, _⟩ := hpad (N - Fintype.card α)
  have hproj := hB.isProjection_hamiltonianCycleSum
  rw [hsum, hcard, Nat.add_sub_of_le hN] at hproj
  exact hproj

end HCPadding

/-! ### 2. Gated Two-Terminal Series-Parallel DAG Compilation of Arithmetic Formulas -/

/-- A simple, strictly topologically ordered two-terminal directed acyclic graph on `k + 2`
vertices (`0` = source, `1..k` = internal vertices, `k + 1` = sink), with `k ≥ 1`, no direct
source-to-sink edge, and each edge labeled by a substitution weight (`Fin n ⊕ K`) and optional
Boolean variable gate (`Option (Fin m)`). -/
structure GatedDAG (K : Type u) (n m k : ℕ) where
  /-- Every compiled formula DAG has at least one internal vertex. -/
  pos : 0 < k
  /-- Partial edge table mapping `(u, v)` to `some (weight, gate)` or `none`. -/
  edge : Fin (k + 2) → Fin (k + 2) → Option ((Fin n ⊕ K) × Option (Fin m))
  /-- Strict topological ordering: every edge increases the vertex index. -/
  acyclic : ∀ u v, (edge u v).isSome → u.val < v.val
  /-- No direct source-to-sink edge (preserves simplicity under parallel addition). -/
  no_st : edge 0 (Fin.last (k + 1)) = none

namespace GatedDAG

variable {K : Type u} {n m k k₁ k₂ : ℕ}

/-- Source vertex `0` of a `GatedDAG`. -/
@[expose] def src (_G : GatedDAG K n m k) : Fin (k + 2) := 0

/-- Internal vertex `i` embedded at index `i + 1`. -/
@[expose] def internal (_G : GatedDAG K n m k) (i : Fin k) : Fin (k + 2) :=
  ⟨i.val + 1, by omega⟩

/-- Sink vertex `k + 1` of a `GatedDAG`. -/
@[expose] def snk (_G : GatedDAG K n m k) : Fin (k + 2) :=
  Fin.last (k + 1)

/-- Whether edge `(u, v)` is syntactically present and enabled under Boolean assignment `α`. -/
@[expose] def IsActiveEdge (G : GatedDAG K n m k) (α : Fin m → Bool)
    (u v : Fin (k + 2)) : Prop :=
  ∃ wt g, G.edge u v = some (wt, g) ∧ ∀ r, g = some r → α r = true

/-- Polynomial weight of edge `(u, v)` under Boolean assignment `α` (`0` if absent or disabled). -/
@[expose] noncomputable def edgeWeight [CommSemiring K] (G : GatedDAG K n m k) (α : Fin m → Bool)
    (u v : Fin (k + 2)) : MvPolynomial (Fin n) K :=
  match G.edge u v with
  | none => 0
  | some (wt, none) => Sum.elim X C wt
  | some (wt, some r) => if α r then Sum.elim X C wt else 0

/-- Vertex sequence `0 < v₁ < ... < vᵣ < k + 1` of the path visiting internal set `S`, in strictly
increasing index order via `List.finRange`. -/
@[expose] def chainNodes (G : GatedDAG K n m k) (S : Finset (Fin k)) : List (Fin (k + 2)) :=
  G.src :: (((List.finRange k).filter fun i => decide (i ∈ S)).map G.internal) ++ [G.snk]

/-- Product of `w a b` over consecutive pairs `(a, b)` of a vertex list. -/
@[expose] def listEdgeProd {α R : Type*} [CommSemiring R] (w : α → α → R) : List α → R
  | a :: b :: rest => w a b * listEdgeProd w (b :: rest)
  | _ => 1

/-- Whether `S` forms a valid active `src → snk` path in `G` under Boolean assignment `α`. -/
@[expose] def IsActivePath (G : GatedDAG K n m k) (α : Fin m → Bool) (S : Finset (Fin k)) : Prop :=
  List.IsChain (G.IsActiveEdge α) (G.chainNodes S)

/-- Polynomial weight of the candidate path `S` under Boolean assignment `α`. -/
@[expose] noncomputable def pathWeight [CommSemiring K] (G : GatedDAG K n m k) (α : Fin m → Bool)
    (S : Finset (Fin k)) : MvPolynomial (Fin n) K :=
  listEdgeProd (G.edgeWeight α) (G.chainNodes S)

/-- Sum of `pathWeight α S` over all internal-vertex subsets `S`. -/
@[expose] noncomputable def evalPoly [CommSemiring K] (G : GatedDAG K n m k) (α : Fin m → Bool) :
    MvPolynomial (Fin n) K :=
  ∑ S : Finset (Fin k), G.pathWeight α S

/-- Total number of Boolean-gated edges in `G`. -/
@[expose] def gatedEdgeCount (G : GatedDAG K n m k) : ℕ :=
  (Finset.univ.filter fun p : Fin (k + 2) × Fin (k + 2) =>
    ((G.edge p.1 p.2).bind Prod.snd).isSome).card

/-- Splitting `listEdgeProd` at an intermediate vertex `mid`. -/
theorem listEdgeProd_append_mid {α R : Type*} [CommSemiring R] (w : α → α → R)
    (l₁ : List α) (mid : α) (l₂ : List α) :
    listEdgeProd w (l₁ ++ mid :: l₂) =
      listEdgeProd w (l₁ ++ [mid]) * listEdgeProd w (mid :: l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, listEdgeProd, one_mul]
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.singleton_append, listEdgeProd, mul_one]
    | cons b rest' =>
      simp only [List.cons_append, listEdgeProd] at ih ⊢
      rw [ih, mul_assoc]

private theorem listEdgeProd_map {α β R : Type*} [CommSemiring R] (f : α → β)
    (w : β → β → R) (l : List α) :
    listEdgeProd w (l.map f) = listEdgeProd (fun a b => w (f a) (f b)) l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [List.map_cons, listEdgeProd] at ih ⊢
      rw [ih]

private theorem listEdgeProd_eq_zero_of_exists_zero {α R : Type*} [CommSemiring R]
    {w : α → α → R} : ∀ {l : List α}, ¬ List.IsChain (fun a b => w a b ≠ 0) l →
      listEdgeProd w l = 0
  | [], h => absurd List.IsChain.nil h
  | [_], h => absurd (List.IsChain.singleton _) h
  | a :: b :: rest, h => by
    rw [List.isChain_cons_cons] at h
    dsimp only [listEdgeProd]
    by_cases hw : w a b = 0
    · rw [hw, zero_mul]
    · have hrest : ¬ List.IsChain (fun a b => w a b ≠ 0) (b :: rest) := fun hr => h ⟨hw, hr⟩
      rw [listEdgeProd_eq_zero_of_exists_zero hrest, mul_zero]

private theorem filter_finRange_add (a b : ℕ) (p : Fin (a + b) → Bool) :
    (List.finRange (a + b)).filter p =
      ((List.finRange a).filter (p ∘ Fin.castAdd b)).map (Fin.castAdd b) ++
        ((List.finRange b).filter (p ∘ Fin.natAdd a)).map (Fin.natAdd a) := by
  have hfr : List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    rw [List.length_finRange] at hi
    by_cases h : i < a
    · rw [List.getElem_append_left (by simpa only [List.length_map, List.length_finRange] using h)]
      simp only [List.getElem_finRange, List.getElem_map, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_cast]
    · rw [List.getElem_append_right (by simp only [List.length_map, List.length_finRange]; omega)]
      simp only [List.getElem_finRange, List.getElem_map, List.length_map, List.length_finRange,
        Fin.ext_iff, Fin.val_natAdd, Fin.val_cast]
      omega
  rw [hfr, List.filter_append, List.filter_map, List.filter_map]

private theorem edge_eq_none_of_le (G : GatedDAG K n m k) {u v : Fin (k + 2)}
    (h : v.val ≤ u.val) : G.edge u v = none := by
  cases he : G.edge u v with
  | none => rfl
  | some _ =>
    have := G.acyclic u v (he ▸ rfl)
    omega

private theorem map_chainNodes_eq {k' : ℕ} (G' : GatedDAG K n m k') (S' : Finset (Fin k'))
    (φ : Fin (k' + 2) → Fin (k + 2)) (f : Fin k' → Fin (k + 2))
    (a b : Fin (k + 2)) (hsrc : φ G'.src = a) (hsnk : φ G'.snk = b)
    (hint : ∀ x, φ (G'.internal x) = f x) :
    (G'.chainNodes S').map φ =
      a :: (((List.finRange k').filter fun i => decide (i ∈ S')).map f) ++ [b] := by
  simp only [chainNodes, List.cons_append, List.map_cons, List.map_nil,
    List.map_append, List.map_map, hsrc, hsnk]
  exact congrArg (a :: · ++ [b]) (List.map_congr_left fun x _ => hint x)

private theorem listEdgeProd_map_eq_pathWeight [CommSemiring K] {k' : ℕ}
    {G : GatedDAG K n m k} {G' : GatedDAG K n m k'} (α : Fin m → Bool)
    (φ : Fin (k' + 2) → Fin (k + 2))
    (hedge : ∀ u v, G.edge (φ u) (φ v) = G'.edge u v) (S' : Finset (Fin k')) :
    listEdgeProd (G.edgeWeight α) ((G'.chainNodes S').map φ) = G'.pathWeight α S' := by
  rw [listEdgeProd_map]
  have hw : ∀ u v, G.edgeWeight α (φ u) (φ v) = G'.edgeWeight α u v := fun u v => by
    dsimp only [edgeWeight]
    rw [hedge]
  simp_rw [hw]
  rfl

private theorem edgeWeight_eq_zero_of_not_isActiveEdge [CommSemiring K] (G : GatedDAG K n m k)
    (α : Fin m → Bool) {u v : Fin (k + 2)} (h : ¬ G.IsActiveEdge α u v) :
    G.edgeWeight α u v = 0 := by
  dsimp only [edgeWeight]
  rcases he : G.edge u v with _ | ⟨wt, _ | r⟩
  · rfl
  · exact absurd ⟨wt, none, he, fun _ hr => by cases hr⟩ h
  · cases hα : α r
    · simp only [hα, Bool.false_eq_true, ↓reduceIte]
    · exact absurd ⟨wt, some r, he, fun _ hr => Option.some.inj hr ▸ hα⟩ h

theorem pathWeight_eq_zero_of_not_isActivePath [CommSemiring K] (G : GatedDAG K n m k)
    (α : Fin m → Bool) {S : Finset (Fin k)} (h : ¬ G.IsActivePath α S) :
    G.pathWeight α S = 0 := by
  refine listEdgeProd_eq_zero_of_exists_zero fun hc => h (hc.imp fun u v hw => ?_)
  by_contra hna
  exact hw (G.edgeWeight_eq_zero_of_not_isActiveEdge α hna)

private theorem pathWeight_empty [CommSemiring K] (G : GatedDAG K n m k) (α : Fin m → Bool) :
    G.pathWeight α ∅ = 0 := by
  have hnil : ((List.finRange k).filter fun i => decide (i ∈ (∅ : Finset _))) = [] :=
    List.filter_eq_nil_iff.2 fun _ _ => by simp
  simp only [pathWeight, chainNodes, hnil, List.map_nil, List.cons_append, List.nil_append,
    listEdgeProd, edgeWeight, src, snk, G.no_st, zero_mul]

/-- Single-leaf gated DAG `0 → 1 → 2` (`k = 1`, weight `wt` and gate `g` on `0 → 1`, weight `1`
and ungated on `1 → 2`). -/
private def leaf [One K] (wt : Fin n ⊕ K) (g : Option (Fin m)) : GatedDAG K n m 1 where
  pos := Nat.zero_lt_one
  edge u v :=
    if u.val = 0 ∧ v.val = 1 then some (wt, g)
    else if u.val = 1 ∧ v.val = 2 then some (.inr 1, none)
    else none
  acyclic u v h := by
    split_ifs at h with h1 h2
    · omega
    · omega
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
  no_st := by
    change (if (0 : Fin 3).val = 0 ∧ (Fin.last 2).val = 1 then some (wt, g)
      else if (0 : Fin 3).val = 1 ∧ (Fin.last 2).val = 2 then some (.inr 1, none) else none) = none
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]

private theorem evalPoly_leaf [CommSemiring K] (wt : Fin n ⊕ K) (g : Option (Fin m))
    (α : Fin m → Bool) :
    (leaf (K := K) wt g).evalPoly α =
      match g with
      | none => Sum.elim X C wt
      | some r => if α r then Sum.elim X C wt else 0 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hflt : ((List.finRange 1).filter fun i => decide (i ∈ ({0} : Finset (Fin 1)))) = [0] := by
    decide
  rw [evalPoly, huniv, Finset.sum_pair (by decide), pathWeight_empty, zero_add]
  simp only [pathWeight, chainNodes, hflt, List.map_singleton, List.cons_append, List.nil_append,
    listEdgeProd, mul_one, edgeWeight, leaf, src, internal, snk, Fin.val_zero, Fin.val_last,
    Nat.zero_add, and_self, ↓reduceIte, one_ne_zero, Nat.reduceEqDiff, Sum.elim_inr, map_one]
  cases g <;> rfl

/-- Map a vertex of `G₁` into `parAdd G₁ G₂` (`0 ↦ 0`, `i+1 ↦ i+1`, `k₁+1 ↦ k₁+k₂+1`). -/
private def parLeftMap (k₁ k₂ : ℕ) (u : Fin (k₁ + 2)) : Fin (k₁ + k₂ + 2) :=
  if h : u.val ≤ k₁ then ⟨u.val, by omega⟩ else ⟨k₁ + k₂ + 1, by omega⟩

/-- Map a vertex of `G₂` into `parAdd G₁ G₂` (`0 ↦ 0`, `j+1 ↦ k₁+j+1`, `k₂+1 ↦ k₁+k₂+1`). -/
private def parRightMap (k₁ k₂ : ℕ) (u : Fin (k₂ + 2)) : Fin (k₁ + k₂ + 2) :=
  if h : u.val = 0 then ⟨0, by omega⟩ else ⟨k₁ + u.val, by omega⟩

/-- Parallel disjoint union of two gated DAGs sharing source `0` and sink `k₁ + k₂ + 1`. -/
private def parAdd (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂) :
    GatedDAG K n m (k₁ + k₂) where
  pos := Nat.add_pos_left G₁.pos _
  edge u v :=
    if h1 : u.val ≤ k₁ ∧ (v.val ≤ k₁ ∨ v.val = k₁ + k₂ + 1) then
      G₁.edge ⟨u.val, by omega⟩ (if hv : v.val ≤ k₁ then ⟨v.val, by omega⟩ else Fin.last (k₁ + 1))
    else if h2 : (u.val = 0 ∨ k₁ + 1 ≤ u.val) ∧ k₁ + 1 ≤ v.val then
      G₂.edge (if u.val = 0 then 0 else ⟨u.val - k₁, by omega⟩) ⟨v.val - k₁, by omega⟩
    else none
  acyclic u v h := by
    split_ifs at h with h1 hv h2 hu0
    · exact G₁.acyclic ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ h
    · omega
    · omega
    · have := G₂.acyclic ⟨u.val - k₁, by omega⟩ ⟨v.val - k₁, by omega⟩ h
      dsimp only at this
      omega
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
  no_st := by
    rw [dite_eq_left ⟨Nat.zero_le k₁, Or.inr (Fin.val_last _)⟩,
      dite_eq_right (by simp only [Fin.val_last]; omega)]
    exact G₁.no_st

private theorem evalPoly_parAdd [CommSemiring K] (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂)
    (α : Fin m → Bool) :
    (parAdd G₁ G₂).evalPoly α = G₁.evalPoly α + G₂.evalPoly α := by
  let embL : Fin k₁ ↪ Fin (k₁ + k₂) := Fin.castAddEmb k₂
  let embR : Fin k₂ ↪ Fin (k₁ + k₂) := Fin.natAddEmb k₁
  let A₁ : Finset (Finset (Fin (k₁ + k₂))) :=
    (univ.erase (∅ : Finset (Fin k₁))).image fun S => S.map embL
  let A₂ : Finset (Finset (Fin (k₁ + k₂))) :=
    (univ.erase (∅ : Finset (Fin k₂))).image fun S => S.map embR
  have hLR_ne : ∀ (x : Fin k₁) (y : Fin k₂), embL x ≠ embR y := fun x y h => by
    have hv := congrArg Fin.val h
    simp only [embL, embR, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd,
      Fin.val_natAdd] at hv
    omega
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.2 fun S hS1 hS2 => by
    obtain ⟨S₁, hS1ne, rfl⟩ := mem_image.1 hS1
    obtain ⟨S₂, _, hEq⟩ := mem_image.1 hS2
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 (mem_erase.1 hS1ne).1
    obtain ⟨y, _, hy⟩ := Finset.mem_map.1 (hEq ▸ Finset.mem_map.2 ⟨x, hx, rfl⟩)
    exact hLR_ne x y hy.symm
  have hzero_out : ∀ S : Finset (Fin (k₁ + k₂)), S ∉ A₁ ∪ A₂ →
      (parAdd G₁ G₂).pathWeight α S = 0 := fun S hnot => by
    by_cases hS0 : S = ∅
    · exact hS0 ▸ (parAdd G₁ G₂).pathWeight_empty α
    · refine (parAdd G₁ G₂).pathWeight_eq_zero_of_not_isActivePath α fun hact => ?_
      have hcover : ∀ {k' : ℕ} (emb : Fin k' ↪ Fin (k₁ + k₂)),
          (∀ z ∈ S, ∃ a, emb a = z) →
          S ∈ (univ.erase (∅ : Finset (Fin k'))).image fun T => T.map emb := fun emb hcov => by
        have hmap : (univ.filter fun a => emb a ∈ S).map emb = S := by
          ext z
          simp only [mem_map, mem_filter, mem_univ, true_and]
          refine ⟨fun ⟨_, ha, h⟩ => h ▸ ha, fun hz => ?_⟩
          obtain ⟨a, ha⟩ := hcov z hz
          exact ⟨a, ha.symm ▸ hz, ha⟩
        exact mem_image.2 ⟨_, mem_erase.2
          ⟨fun h => hS0 (by rw [← hmap, h, Finset.map_empty]), mem_univ _⟩, hmap⟩
      let l₁ := ((List.finRange k₁).filter fun x => decide (embL x ∈ S)).map embL
      let l₂ := ((List.finRange k₂).filter fun y => decide (embR y ∈ S)).map embR
      have hflt : ((List.finRange (k₁ + k₂)).filter fun i => decide (i ∈ S)) = l₁ ++ l₂ :=
        filter_finRange_add k₁ k₂ _
      have hmem : ∀ z ∈ S, z ∈ l₁ ++ l₂ := fun z hz =>
        hflt ▸ List.mem_filter.2 ⟨List.mem_finRange z, decide_eq_true hz⟩
      cases h1 : l₁ with
      | nil =>
        refine hnot (mem_union_right _ (hcover embR fun z hz => ?_))
        obtain ⟨y, _, hy⟩ := List.mem_map.1 (by simpa only [h1, List.nil_append] using hmem z hz)
        exact ⟨y, hy⟩
      | cons a as =>
        cases h2 : l₂ with
        | nil =>
          refine hnot (mem_union_left _ (hcover embL fun z hz => ?_))
          obtain ⟨x, _, hx⟩ := List.mem_map.1 (by simpa only [h2, List.append_nil] using hmem z hz)
          exact ⟨x, hx⟩
        | cons b bs =>
          let x := (a :: as).getLast (List.cons_ne_nil a as)
          have hx : x.val < k₁ := by
            have hxmem : x ∈ l₁ := h1.symm ▸ List.getLast_mem (List.cons_ne_nil a as)
            obtain ⟨x₀, _, hx₀⟩ := List.mem_map.1 hxmem
            rw [← hx₀]
            exact x₀.isLt
          have hb : k₁ ≤ b.val := by
            have hbmem : b ∈ l₂ := h2.symm ▸ List.mem_cons_self
            obtain ⟨y₀, _, hy₀⟩ := List.mem_map.1 hbmem
            rw [← hy₀]
            simp only [embR, Fin.natAddEmb_apply, Fin.val_natAdd]
            omega
          have hch : (parAdd G₁ G₂).chainNodes S =
              ((parAdd G₁ G₂).src :: (parAdd G₁ G₂).internal a ::
                as.map (parAdd G₁ G₂).internal) ++
                ((parAdd G₁ G₂).internal b ::
                  (bs.map (parAdd G₁ G₂).internal ++ [(parAdd G₁ G₂).snk])) := by
            simp only [chainNodes, hflt, h1, h2, List.map_append, List.map_cons, List.cons_append,
              List.append_assoc]
          have hpair : ((parAdd G₁ G₂).internal x, (parAdd G₁ G₂).internal b) ∈
              ((parAdd G₁ G₂).chainNodes S).consecutivePairs := by
            rw [hch, List.consecutivePairs_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]
            have hgl : ((parAdd G₁ G₂).src :: (parAdd G₁ G₂).internal a ::
                as.map (parAdd G₁ G₂).internal).getLast (List.cons_ne_nil _ _) =
                (parAdd G₁ G₂).internal x := by
              rw [List.getLast_cons (List.cons_ne_nil _ _)]
              exact List.getLast_map (f := (parAdd G₁ G₂).internal) (l := a :: as)
                (h := List.cons_ne_nil _ _)
            rw [hgl, List.head_cons]
            exact List.mem_append_right _ List.mem_cons_self
          obtain ⟨_, _, hedge, _⟩ := List.isChain_iff_forall_mem_consecutivePairs.1 hact _ hpair
          dsimp only [parAdd, internal] at hedge
          rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hedge
          cases hedge
  have hL_eq : ∀ S₁ : Finset (Fin k₁),
      (parAdd G₁ G₂).pathWeight α (S₁.map embL) = G₁.pathWeight α S₁ := fun S₁ => by
    have hflt : ((List.finRange (k₁ + k₂)).filter fun i => decide (i ∈ S₁.map embL)) =
        ((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map embL := by
      rw [filter_finRange_add,
        (List.filter_eq_nil_iff (l := List.finRange k₂)).2 fun y _ => by
          simp only [Function.comp_apply, decide_eq_true_eq, mem_map]
          rintro ⟨x, _, h⟩
          exact hLR_ne x y h,
        List.map_nil, List.append_nil]
      exact congrArg (List.map embL) (List.filter_congr fun x _ => by
        simp only [Function.comp_apply, mem_map, embL, Fin.castAddEmb_apply,
          (Fin.castAdd_injective k₁ k₂).eq_iff, exists_eq_right])
    rw [pathWeight, chainNodes, hflt, List.map_map, ← map_chainNodes_eq G₁ S₁ (parLeftMap k₁ k₂)
      ((parAdd G₁ G₂).internal ∘ embL) (parAdd G₁ G₂).src (parAdd G₁ G₂).snk
      (Fin.ext (by simp only [parLeftMap, src, Fin.val_zero, Nat.zero_le, ↓reduceDIte]))
      (Fin.ext (by simp only [parLeftMap, snk, Fin.val_last, show ¬k₁ + 1 ≤ k₁ by omega,
        ↓reduceDIte]))
      (fun x => Fin.ext (by simp only [Function.comp_apply, parLeftMap, internal, embL,
        Fin.castAddEmb_apply, Fin.val_castAdd, Nat.succ_le_of_lt x.isLt, ↓reduceDIte]))]
    refine listEdgeProd_map_eq_pathWeight α (parLeftMap k₁ k₂) (fun u v => ?_) S₁
    by_cases hu : u.val ≤ k₁
    · by_cases hv : v.val ≤ k₁
      · rw [parLeftMap, dite_eq_left hu, parLeftMap, dite_eq_left hv]
        dsimp only [parAdd]
        rw [dite_eq_left ⟨hu, Or.inl hv⟩, dite_eq_left hv]
      · rw [parLeftMap, dite_eq_left hu, parLeftMap, dite_eq_right hv]
        dsimp only [parAdd]
        rw [dite_eq_left ⟨hu, Or.inr rfl⟩, dite_eq_right (by omega)]
        exact congrArg₂ G₁.edge rfl (Fin.ext (by simp only [Fin.val_last]; omega))
    · rw [G₁.edge_eq_none_of_le (by omega), (parAdd G₁ G₂).edge_eq_none_of_le]
      dsimp only [parLeftMap]
      rw [dite_eq_right hu]
      split_ifs <;> dsimp only <;> omega
  have hR_eq : ∀ S₂ : Finset (Fin k₂),
      (parAdd G₁ G₂).pathWeight α (S₂.map embR) = G₂.pathWeight α S₂ := fun S₂ => by
    have hflt : ((List.finRange (k₁ + k₂)).filter fun i => decide (i ∈ S₂.map embR)) =
        ((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map embR := by
      rw [filter_finRange_add,
        List.filter_eq_nil_iff.2 fun x _ => by
          simp only [Function.comp_apply, decide_eq_true_eq, mem_map]
          rintro ⟨y, _, h⟩
          exact hLR_ne x y h.symm,
        List.map_nil, List.nil_append]
      exact congrArg (List.map embR) (List.filter_congr fun y _ => by
        simp only [Function.comp_apply, mem_map, embR, Fin.natAddEmb_apply,
          (Fin.natAdd_injective k₂ k₁).eq_iff, exists_eq_right])
    rw [pathWeight, chainNodes, hflt, List.map_map, ← map_chainNodes_eq G₂ S₂ (parRightMap k₁ k₂)
      ((parAdd G₁ G₂).internal ∘ embR) (parAdd G₁ G₂).src (parAdd G₁ G₂).snk
      (Fin.ext (by simp only [parRightMap, src, Fin.val_zero, ↓reduceDIte]))
      (Fin.ext (by simp only [parRightMap, snk, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte, Nat.add_assoc]))
      (fun y => Fin.ext (by simp only [Function.comp_apply, parRightMap, internal, embR,
        Fin.natAddEmb_apply, Fin.val_natAdd, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_assoc]))]
    refine listEdgeProd_map_eq_pathWeight α (parRightMap k₁ k₂) (fun u v => ?_) S₂
    by_cases hv0 : v.val = 0
    · rw [G₂.edge_eq_none_of_le (by omega), (parAdd G₁ G₂).edge_eq_none_of_le]
      rw [parRightMap, dite_eq_left hv0]
      exact Nat.zero_le _
    · have hRv : parRightMap k₁ k₂ v = ⟨k₁ + v.val, by omega⟩ := dite_eq_right hv0
      by_cases hu0 : u.val = 0
      · rw [show parRightMap k₁ k₂ u = ⟨0, by omega⟩ from dite_eq_left hu0, hRv]
        by_cases hvT : v.val = k₂ + 1
        · rw [show (⟨0, by omega⟩ : Fin (k₁ + k₂ + 2)) = 0 from rfl,
            show (⟨k₁ + v.val, by omega⟩ : Fin (k₁ + k₂ + 2)) = Fin.last (k₁ + k₂ + 1) from
              Fin.ext (by simp only [Fin.val_last]; omega),
            (parAdd G₁ G₂).no_st, show u = 0 from Fin.ext hu0,
            show v = Fin.last (k₂ + 1) from Fin.ext (by simp only [Fin.val_last]; omega), G₂.no_st]
        · dsimp only [parAdd]
          rw [dite_eq_right (by omega), dite_eq_left ⟨Or.inl rfl, by omega⟩, ite_eq_left rfl]
          exact congrArg₂ G₂.edge (Fin.ext hu0.symm) (Fin.ext (by dsimp only; omega))
      · rw [show parRightMap k₁ k₂ u = ⟨k₁ + u.val, by omega⟩ from dite_eq_right hu0, hRv]
        dsimp only [parAdd]
        rw [dite_eq_right (by omega), dite_eq_left ⟨Or.inr (by omega), by omega⟩,
          ite_eq_right (by omega)]
        exact congrArg₂ G₂.edge (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  have hsum_emb : ∀ {k' : ℕ} (G' : GatedDAG K n m k') (emb : Fin k' ↪ Fin (k₁ + k₂)),
      (∀ S', (parAdd G₁ G₂).pathWeight α (S'.map emb) = G'.pathWeight α S') →
      ∑ S ∈ (univ.erase (∅ : Finset (Fin k'))).image (fun S' => S'.map emb),
        (parAdd G₁ G₂).pathWeight α S = G'.evalPoly α := fun G' emb hEq => by
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.map_injective emb h)]
    simp_rw [hEq]
    rw [evalPoly, ← Finset.sum_erase_add _ _ (mem_univ (∅ : Finset _)),
      G'.pathWeight_empty α, add_zero]
  rw [evalPoly, ← Finset.sum_subset (Finset.subset_univ (A₁ ∪ A₂)) (fun S _ h => hzero_out S h),
    Finset.sum_union hdisj, hsum_emb G₁ embL hL_eq, hsum_emb G₂ embR hR_eq]

/-- Map a vertex of `G₁` into `serMul G₁ G₂` (`0..k₁+1 ↦ 0..k₁+1`, sending `G₁.snk` to `mid`). -/
private def serLeftMap (k₁ k₂ : ℕ) (u : Fin (k₁ + 2)) : Fin (k₁ + 1 + k₂ + 2) :=
  ⟨u.val, by omega⟩

/-- Map a vertex of `G₂` into `serMul G₁ G₂` (`0..k₂+1 ↦ (k₁+1)..(k₁+1+k₂+1)`). -/
private def serRightMap (k₁ k₂ : ℕ) (u : Fin (k₂ + 2)) : Fin (k₁ + 1 + k₂ + 2) :=
  ⟨k₁ + 1 + u.val, by omega⟩

/-- Series composition of two gated DAGs identifying `G₁.snk` with `G₂.src` at internal junction
vertex `mid = k₁`. -/
private def serMul (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂) :
    GatedDAG K n m (k₁ + 1 + k₂) where
  pos := by omega
  edge u v :=
    if h1 : u.val ≤ k₁ ∧ v.val ≤ k₁ + 1 then
      G₁.edge ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
    else if h2 : k₁ + 1 ≤ u.val ∧ k₁ + 1 ≤ v.val then
      G₂.edge ⟨u.val - (k₁ + 1), by omega⟩ ⟨v.val - (k₁ + 1), by omega⟩
    else none
  acyclic u v h := by
    split_ifs at h with h1 h2
    · exact G₁.acyclic ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ h
    · have := G₂.acyclic ⟨u.val - (k₁ + 1), by omega⟩ ⟨v.val - (k₁ + 1), by omega⟩ h
      dsimp only at this
      omega
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
  no_st := by
    have h1 : ¬((0 : Fin (k₁ + 1 + k₂ + 2)).val ≤ k₁ ∧
        (Fin.last (k₁ + 1 + k₂ + 1)).val ≤ k₁ + 1) := by
      simp only [Fin.val_last]
      have := G₂.pos
      omega
    have h2 : ¬(k₁ + 1 ≤ (0 : Fin (k₁ + 1 + k₂ + 2)).val ∧
        k₁ + 1 ≤ (Fin.last (k₁ + 1 + k₂ + 1)).val) := by
      change ¬(k₁ + 1 ≤ 0 ∧ _)
      omega
    rw [dite_eq_right h1, dite_eq_right h2]

private theorem evalPoly_serMul [CommSemiring K] (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂)
    (α : Fin m → Bool) :
    (serMul G₁ G₂).evalPoly α = G₁.evalPoly α * G₂.evalPoly α := by
  let mid : Fin (k₁ + 1 + k₂) := ⟨k₁, by omega⟩
  let embL : Fin k₁ ↪ Fin (k₁ + 1 + k₂) := (Fin.castAddEmb 1).trans (Fin.castAddEmb k₂)
  let embR : Fin k₂ ↪ Fin (k₁ + 1 + k₂) := Fin.natAddEmb (k₁ + 1)
  let comb (p : Finset (Fin k₁) × Finset (Fin k₂)) : Finset (Fin (k₁ + 1 + k₂)) :=
    insert mid (p.1.map embL ∪ p.2.map embR)
  have hmemL : ∀ p x, embL x ∈ comb p ↔ x ∈ p.1 := fun p x => by
    simp only [comb, mem_insert, mem_union, mem_map, embL.injective.eq_iff, exists_eq_right]
    refine ⟨?_, fun h => Or.inr (Or.inl h)⟩
    rintro (h | h | ⟨y, _, hy⟩)
    · exact absurd (congrArg Fin.val h) (by
        simp only [embL, mid, Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.val_castAdd]
        omega)
    · exact h
    · exact absurd (congrArg Fin.val hy) (by
        simp only [embL, embR, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
          Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd]
        omega)
  have hmemR : ∀ p y, embR y ∈ comb p ↔ y ∈ p.2 := fun p y => by
    simp only [comb, mem_insert, mem_union, mem_map, embR.injective.eq_iff, exists_eq_right]
    refine ⟨?_, fun h => Or.inr (Or.inr h)⟩
    rintro (h | ⟨x, _, hx⟩ | h)
    · exact absurd (congrArg Fin.val h) (by
        simp only [embR, mid, Fin.natAddEmb_apply, Fin.val_natAdd]
        omega)
    · exact absurd (congrArg Fin.val hx) (by
        simp only [embL, embR, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
          Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd]
        omega)
    · exact h
  have hcomb_inj : Function.Injective comb := fun p₁ p₂ h =>
    Prod.ext
      (Finset.ext fun x => by simpa only [hmemL] using Finset.ext_iff.1 h (embL x))
      (Finset.ext fun y => by simpa only [hmemR] using Finset.ext_iff.1 h (embR y))
  have hzero_no_mid : ∀ S : Finset (Fin (k₁ + 1 + k₂)), mid ∉ S →
      (serMul G₁ G₂).pathWeight α S = 0 := fun S hnomid => by
    refine (serMul G₁ G₂).pathWeight_eq_zero_of_not_isActivePath α fun hact => ?_
    have hhead : ((serMul G₁ G₂).chainNodes S).head? = some (serMul G₁ G₂).src := rfl
    have hlast : ((serMul G₁ G₂).chainNodes S).getLast? = some (serMul G₁ G₂).snk := by
      dsimp only [chainNodes]
      exact List.getLast?_concat
    obtain ⟨⟨u, v⟩, he, hu, hv⟩ := List.exists_mem_consecutivePairs_boundary
      (fun w : Fin (k₁ + 1 + k₂ + 2) => w.val ≤ k₁) hhead hlast (Nat.zero_le k₁)
      (by
        have := G₂.pos
        simp only [snk, Fin.val_last]
        omega)
    dsimp only at hu hv
    have hv_ne : v.val ≠ k₁ + 1 := fun hv_eq => by
      have hv_mem := List.snd_mem_of_mem_consecutivePairs he
      simp only [chainNodes, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.not_mem_nil,
        or_false] at hv_mem
      rcases hv_mem with rfl | ⟨x, hxS, rfl⟩ | rfl
      · exact absurd hv_eq (by simp [src])
      · exact hnomid ((Fin.ext (by dsimp only [internal, mid] at hv_eq ⊢; omega) : x = mid) ▸ hxS)
      · have := G₂.pos
        simp only [snk, Fin.val_last] at hv_eq
        omega
    obtain ⟨_, _, hedge, _⟩ := List.isChain_iff_forall_mem_consecutivePairs.1 hact _ he
    dsimp only [serMul] at hedge
    rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hedge
    cases hedge
  have hcomb_eq : ∀ p : Finset (Fin k₁) × Finset (Fin k₂),
      (serMul G₁ G₂).pathWeight α (comb p) = G₁.pathWeight α p.1 * G₂.pathWeight α p.2 := by
    rintro ⟨S₁, S₂⟩
    have hflt : ((List.finRange (k₁ + 1 + k₂)).filter fun i => decide (i ∈ comb (S₁, S₂))) =
        ((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map embL ++
          mid :: ((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map embR := by
      rw [filter_finRange_add (k₁ + 1) k₂, filter_finRange_add k₁ 1, List.map_append,
        List.append_assoc, List.map_map]
      have h0eq : Fin.castAdd k₂ (Fin.natAdd k₁ (0 : Fin 1)) = mid := Fin.ext (by simp [mid])
      refine congrArg₂ List.append ?_ ?_
      · rw [show (Fin.castAdd k₂ ∘ Fin.castAdd 1 : Fin k₁ → Fin (k₁ + 1 + k₂)) = embL from
          funext fun _ => Fin.ext rfl]
        exact congrArg (List.map embL) (List.filter_congr fun x _ => by
          simpa only [Function.comp_apply, decide_eq_decide, embL, Function.Embedding.trans_apply,
            Fin.castAddEmb_apply] using hmemL (S₁, S₂) x)
      · rw [show List.finRange 1 = [0] from rfl, List.filter_cons, List.filter_nil,
          Function.comp_apply, Function.comp_apply, h0eq,
          decide_eq_true (mem_insert_self mid _), ite_eq_left rfl,
          List.map_singleton, List.map_singleton, List.singleton_append]
        exact congrArg (List.cons mid) (congrArg (List.map embR) (List.filter_congr fun y _ => by
          simpa only [Function.comp_apply, decide_eq_decide, embR, Fin.natAddEmb_apply] using
            hmemR (S₁, S₂) y))
    have hsplit : (serMul G₁ G₂).chainNodes (comb (S₁, S₂)) =
        ((serMul G₁ G₂).src ::
          ((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map
            ((serMul G₁ G₂).internal ∘ embL)) ++
          (serMul G₁ G₂).internal mid ::
          (((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map
            ((serMul G₁ G₂).internal ∘ embR) ++ [(serMul G₁ G₂).snk]) := by
      dsimp only [chainNodes]
      rw [hflt, List.map_append, List.map_cons, List.map_map, List.map_map, List.cons_append,
        List.append_assoc]
      rfl
    have hmapL := (map_chainNodes_eq G₁ S₁ (serLeftMap k₁ k₂)
      ((serMul G₁ G₂).internal ∘ embL) (serMul G₁ G₂).src ((serMul G₁ G₂).internal mid)
      (Fin.ext rfl) (Fin.ext rfl) fun _ => Fin.ext rfl).symm
    have hmapR := (map_chainNodes_eq G₂ S₂ (serRightMap k₁ k₂)
      ((serMul G₁ G₂).internal ∘ embR) ((serMul G₁ G₂).internal mid) (serMul G₁ G₂).snk
      (Fin.ext (by simp only [internal, mid, serRightMap, src, Fin.val_zero, add_zero]))
      (Fin.ext (by dsimp only [snk, serRightMap, Fin.last]; omega))
      fun _ => Fin.ext (by
        simp only [Function.comp_apply, internal, serRightMap, embR, Fin.natAddEmb_apply,
          Fin.val_natAdd]
        omega)).symm
    rw [pathWeight, hsplit, listEdgeProd_append_mid, hmapL, ← List.cons_append, hmapR]
    refine congrArg₂ (· * ·)
      (listEdgeProd_map_eq_pathWeight α (serLeftMap k₁ k₂) (fun u v => ?_) S₁)
      (listEdgeProd_map_eq_pathWeight α (serRightMap k₁ k₂) (fun u v => ?_) S₂)
    · dsimp only [serMul, serLeftMap]
      split_ifs with h1 h2
      · rfl
      · rw [G₂.edge_eq_none_of_le (by dsimp only; omega), G₁.edge_eq_none_of_le (by omega)]
      · exact (G₁.edge_eq_none_of_le (by omega)).symm
    · dsimp only [serMul, serRightMap]
      rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
      congr 1 <;> exact Fin.ext (by dsimp only; omega)
  have himg : Finset.univ.image comb =
      univ.filter fun S : Finset (Fin (k₁ + 1 + k₂)) => mid ∈ S := by
    ext S
    simp only [mem_image, mem_univ, true_and, mem_filter]
    refine ⟨fun ⟨_, h⟩ => h ▸ mem_insert_self mid _, fun hmid => ?_⟩
    refine ⟨(univ.filter fun x => embL x ∈ S, univ.filter fun y => embR y ∈ S),
      Finset.ext fun z => ?_⟩
    simp only [comb, mem_insert, mem_union, mem_map, mem_filter, mem_univ, true_and]
    refine ⟨by rintro (rfl | ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) <;> assumption, fun hz => ?_⟩
    by_cases hlt : z.val < k₁
    · have heqL : embL ⟨z.val, hlt⟩ = z := Fin.ext rfl
      exact Or.inr (Or.inl ⟨⟨z.val, hlt⟩, heqL.symm ▸ hz, heqL⟩)
    · by_cases heq : z.val = k₁
      · exact Or.inl (Fin.ext heq)
      · have heqR : embR ⟨z.val - (k₁ + 1), by omega⟩ = z :=
          Fin.ext (by simp only [embR, Fin.natAddEmb_apply, Fin.val_natAdd]; omega)
        exact Or.inr (Or.inr ⟨⟨z.val - (k₁ + 1), by omega⟩, heqR.symm ▸ hz, heqR⟩)
  rw [evalPoly,
    ← Finset.sum_subset (Finset.subset_univ (univ.filter fun S => mid ∈ S))
      (fun S _ h => hzero_no_mid S (by simpa only [mem_filter, mem_univ, true_and] using h)),
    ← himg, Finset.sum_image (fun _ _ _ _ h => hcomb_inj h)]
  simp_rw [hcomb_eq]
  rw [Fintype.sum_prod_type, evalPoly, evalPoly, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S₁ _ => by rw [Finset.mul_sum]

/-- Compiled formula DAG carrying its internal vertex count `numInternal` alongside `dag`. -/
structure CompiledDAG (K : Type u) (n m : ℕ) where
  /-- Number of internal DAG vertices (`≥ 1`). -/
  numInternal : ℕ
  /-- Underlying `GatedDAG` on `numInternal` internal vertices. -/
  dag : GatedDAG K n m numInternal

/-- Compile any arithmetic formula `F : Formula (arithSignature K) (n + m)` into a simple,
topologically ordered `CompiledDAG K n m`. -/
def ofFormula [One K] : Formula (arithSignature K) (n + m) → CompiledDAG K n m
  | .input i =>
    if h : i.val < n then ⟨1, leaf (.inl ⟨i.val, h⟩) none⟩
    else ⟨1, leaf (.inr 1) (some ⟨i.val - n, by omega⟩)⟩
  | .gate op args =>
    match op with
    | .const c => ⟨1, leaf (.inr c) none⟩
    | .add =>
      let G₁ := ofFormula (args 0)
      let G₂ := ofFormula (args 1)
      ⟨G₁.numInternal + G₂.numInternal, parAdd G₁.dag G₂.dag⟩
    | .mul =>
      let G₁ := ofFormula (args 0)
      let G₂ := ofFormula (args 1)
      ⟨G₁.numInternal + 1 + G₂.numInternal, serMul G₁.dag G₂.dag⟩

/-- **Exact evaluation identity for `GatedDAG.ofFormula`**: for every Boolean assignment `α`,
the active-path sum of `(ofFormula F).dag` equals the projected formula evaluation. -/
theorem evalPoly_ofFormula [CommSemiring K] (F : Formula (arithSignature K) (n + m))
    (α : Fin m → Bool) :
    (ofFormula F).dag.evalPoly α =
      projection (booleanAssignment α) (F.eval (arithInterpretationWith K C) X) := by
  induction F with
  | input i =>
    simp only [ofFormula, Formula.eval_input, projection_X]
    by_cases h : i.val < n
    · rw [dite_eq_left h]
      dsimp only
      rw [evalPoly_leaf]
      conv_rhs => rw [show i = Fin.castAdd m ⟨i.val, h⟩ from Fin.ext rfl]
      simp only [booleanAssignment, Fin.append_left, Sum.elim_inl]
    · rw [dite_eq_right h]
      dsimp only
      rw [evalPoly_leaf]
      conv_rhs => rw [show i = Fin.natAdd n ⟨i.val - n, by omega⟩ from
        Fin.ext (by simp only [Fin.val_natAdd]; omega)]
      simp only [booleanAssignment, Fin.append_right, Sum.elim_inr]
      cases α ⟨i.val - n, by omega⟩ <;> simp
  | gate op args ih =>
    cases op with
    | const c =>
      simp only [ofFormula, Formula.eval_gate, arithInterpretationWith, evalPoly_leaf,
        Sum.elim_inr, projection_C]
    | add =>
      simp only [ofFormula, evalPoly_parAdd, Formula.eval_gate, arithInterpretationWith,
        map_add, ih 0, ih 1]
    | mul =>
      simp only [ofFormula, evalPoly_serMul, Formula.eval_gate, arithInterpretationWith,
        map_mul, ih 0, ih 1]

/-- Linear internal-vertex bound: `(ofFormula F).numInternal ≤ 2 * F.size + 1`. -/
theorem numInternal_ofFormula_le [One K] (F : Formula (arithSignature K) (n + m)) :
    (ofFormula F).numInternal ≤ 2 * F.size + 1 := by
  induction F with
  | input i =>
    dsimp only [ofFormula]
    split_ifs <;> simp only [Formula.size_input] <;> omega
  | gate op args ih =>
    cases op with
    | const c =>
      simp only [ofFormula, Formula.size_gate]
      omega
    | add | mul =>
      dsimp only [ofFormula]
      have h0 := ih 0
      have h1 := ih 1
      simp only [Formula.size_gate, Fin.sum_univ_two]
      omega

private theorem gatedEdgeCount_leaf_le [One K] (wt : Fin n ⊕ K) (g : Option (Fin m)) :
    (leaf (K := K) wt g).gatedEdgeCount ≤ 1 := by
  refine (Finset.card_le_card (t := {((0 : Fin 3), (1 : Fin 3))}) fun ⟨u, v⟩ hp => ?_).trans
    (by rw [Finset.card_singleton])
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.ext_iff, Fin.ext_iff] at hp ⊢
  dsimp only [leaf] at hp
  split_ifs at hp with h1 h2
  · exact h1
  · cases hp
  · cases hp

private theorem gatedEdgeCount_le_add {G : GatedDAG K n m k} {G₁ : GatedDAG K n m k₁}
    {G₂ : GatedDAG K n m k₂} (φ₁ : Fin (k₁ + 2) → Fin (k + 2))
    (φ₂ : Fin (k₂ + 2) → Fin (k + 2))
    (hcov : ∀ u v, ((G.edge u v).bind Prod.snd).isSome →
      (∃ u₁ v₁, ((G₁.edge u₁ v₁).bind Prod.snd).isSome ∧ φ₁ u₁ = u ∧ φ₁ v₁ = v) ∨
      (∃ u₂ v₂, ((G₂.edge u₂ v₂).bind Prod.snd).isSome ∧ φ₂ u₂ = u ∧ φ₂ v₂ = v)) :
    G.gatedEdgeCount ≤ G₁.gatedEdgeCount + G₂.gatedEdgeCount := by
  dsimp only [gatedEdgeCount]
  refine (Finset.card_le_card_add_card
    (t₁ := (univ.filter fun p => ((G₁.edge p.1 p.2).bind Prod.snd).isSome).image (Prod.map φ₁ φ₁))
    (t₂ := (univ.filter fun p => ((G₂.edge p.1 p.2).bind Prod.snd).isSome).image (Prod.map φ₂ φ₂))
    fun ⟨u, v⟩ hp => ?_).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  rcases hcov u v (mem_filter.1 hp).2 with ⟨u₁, v₁, h₁, rfl, rfl⟩ | ⟨u₂, v₂, h₂, rfl, rfl⟩
  · exact Or.inl (mem_image.2 ⟨(u₁, v₁), mem_filter.2 ⟨mem_univ _, h₁⟩, rfl⟩)
  · exact Or.inr (mem_image.2 ⟨(u₂, v₂), mem_filter.2 ⟨mem_univ _, h₂⟩, rfl⟩)

private theorem gatedEdgeCount_parAdd_le (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂) :
    (parAdd G₁ G₂).gatedEdgeCount ≤ G₁.gatedEdgeCount + G₂.gatedEdgeCount := by
  have hR (w : Fin (k₁ + k₂ + 2)) (hw : k₁ + 1 ≤ w.val) :
      parRightMap k₁ k₂ ⟨w.val - k₁, by omega⟩ = w := by
    rw [parRightMap, dite_eq_right (by dsimp only; omega)]
    exact Fin.ext (by dsimp only; omega)
  refine gatedEdgeCount_le_add (parLeftMap k₁ k₂) (parRightMap k₁ k₂) fun u v hp => ?_
  dsimp only [parAdd] at hp
  split_ifs at hp with h1 hv h2 hu0
  · exact Or.inl ⟨⟨u.val, by omega⟩, ⟨v.val, by omega⟩, hp,
      Fin.ext (by rw [parLeftMap, dite_eq_left h1.1]),
      Fin.ext (by rw [parLeftMap, dite_eq_left hv])⟩
  · exact Or.inl ⟨⟨u.val, by omega⟩, Fin.last (k₁ + 1), hp,
      Fin.ext (by rw [parLeftMap, dite_eq_left h1.1]),
      by
        rw [parLeftMap, dite_eq_right (by simp only [Fin.val_last]; omega)]
        exact Fin.ext (by dsimp only; omega)⟩
  · exact Or.inr ⟨0, ⟨v.val - k₁, by omega⟩, hp,
      by
        rw [parRightMap, dite_eq_left (Fin.val_zero _)]
        exact Fin.ext hu0.symm,
      hR v h2.2⟩
  · exact Or.inr ⟨⟨u.val - k₁, by omega⟩, ⟨v.val - k₁, by omega⟩, hp,
      hR u (by omega), hR v h2.2⟩
  · cases hp

private theorem gatedEdgeCount_serMul_le (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂) :
    (serMul G₁ G₂).gatedEdgeCount ≤ G₁.gatedEdgeCount + G₂.gatedEdgeCount := by
  refine gatedEdgeCount_le_add (serLeftMap k₁ k₂) (serRightMap k₁ k₂) fun u v hp => ?_
  dsimp only [serMul] at hp
  split_ifs at hp with h1 h2
  · exact Or.inl ⟨⟨u.val, by omega⟩, ⟨v.val, by omega⟩, hp, Fin.ext rfl, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨u.val - (k₁ + 1), by omega⟩, ⟨v.val - (k₁ + 1), by omega⟩, hp,
      Fin.ext (by dsimp only [serRightMap]; omega),
      Fin.ext (by dsimp only [serRightMap]; omega)⟩
  · cases hp

/-- Linear gated-edge bound: `(ofFormula F).dag.gatedEdgeCount ≤ F.size + 1`. -/
theorem gatedEdgeCount_ofFormula_le [One K] (F : Formula (arithSignature K) (n + m)) :
    (ofFormula F).dag.gatedEdgeCount ≤ F.size + 1 := by
  induction F with
  | input i =>
    dsimp only [ofFormula, Formula.size_input]
    by_cases h : i.val < n
    · rw [dite_eq_left h]
      exact (gatedEdgeCount_leaf_le (K := K) _ _).trans (by omega)
    · rw [dite_eq_right h]
      exact (gatedEdgeCount_leaf_le (K := K) _ _).trans (by omega)
  | gate op args ih =>
    cases op with
    | const c =>
      exact (gatedEdgeCount_leaf_le (K := K) _ _).trans (by simp [Formula.size_gate])
    | add =>
      exact (gatedEdgeCount_parAdd_le _ _).trans ((Nat.add_le_add (ih 0) (ih 1)).trans (by
        simp only [Formula.size_gate, Fin.sum_univ_two]
        omega))
    | mul =>
      exact (gatedEdgeCount_serMul_le _ _).trans ((Nat.add_le_add (ih 0) (ih 1)).trans (by
        simp only [Formula.size_gate, Fin.sum_univ_two]
        omega))

end GatedDAG

end Cslib.Circuits.Arithmetic
