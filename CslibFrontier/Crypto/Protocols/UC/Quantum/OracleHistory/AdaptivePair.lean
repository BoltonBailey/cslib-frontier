/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory.Pair
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Pair
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Occupation
import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
import Mathlib.Algebra.Order.Chebyshev

/-!
# Scores of adaptively selected pairs

A closed program can query a uniform table coherently or read individual cells.
Its output selects a pair of distinct addresses. Which pair matters can depend on
all previous replies. Bounding each pair separately and summing the bounds would
introduce a factor depending on the address space.

## Main definitions

* `pairLoss` counts the loss for a given call budget.
* `TableLocal` bounds the number of queries and reads on each branch.

## Main results

* `TableLocal.expect_le_of_pair` bounds the expected score in the ordinary closed
  handler. It suffices to bound the score for each ordered pair on sparse inputs
  that are uniform at the first cell.
* `TableLocal.expect_le_of_outerCell` discharges this premise when the first cell
  selects a cell to average over by an injective map.

## Proof

Track the projection onto joint occupation of the two cells. It vanishes initially.
With at most `k` calls so far, moving the projection across one more query introduces
two pieces per ordering. Each is uniform at one cell just before or just after the
query. The squared norms of their inputs sum to at most `2k` times the squared norm
of the current state. The first call therefore contributes nothing. Over `q` calls
the total cost is `q(q - 1)`.

At a leaf only the pieces for the selected pair matter. The part outside joint
occupation splits into two orthogonal components, each uniform at one of the
cells. These contribute one more unit of weight. Cauchy–Schwarz costs a factor of
at most `4(q - 1) + 2` for positive `q`. With no calls one uniform component suffices.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleHistory

open Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle Matrix Finset

section TableLocal

variable {X : Type} [Fintype X] {Val : X → Type}
variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

variable (Ref) in
/-- A family of programs with at most `q` local queries and classical reads in total
on each branch. A free step uses the same operation for all tables. Its continuation
can depend on the outcome. Only `query` and `read` inspect the table. The reference
register `Ref` is included when testing locality of the placed gates. -/
inductive TableLocal : ℕ → (Table Val → ProbOracleComp (ClosedPorts V) α) → Prop
  /-- The same value for every table. -/
  | pure {q : ℕ} (a : α) : TableLocal q fun _ => PFunctor.FreeM.pure a
  /-- A larger budget permits the same family. -/
  | mono {q q' : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q')
      (h : TableLocal q Y) : TableLocal q' Y
  /-- Sample a uniform index. -/
  | sample {q : ℕ} (k : ℕ) (cont : Table Val → Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, TableLocal q fun T => cont T i) :
      TableLocal q fun T => PFunctor.FreeM.liftBind (Sum.inl k) (cont T)
  /-- Measure the same wires on every table. -/
  | measure {q k : ℕ} (w : Fin k ↪ V)
      (cont : Table Val → (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, TableLocal q fun T => cont T x) :
      TableLocal q fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (cont T)
  /-- Apply a table-independent unitary. -/
  | same {q k : ℕ} (w : Fin k ↪ V) (U : Gate k)
      (cont : Table Val → Unit → ProbOracleComp (ClosedPorts V) α)
      (h : TableLocal q fun T => cont T ()) :
      TableLocal q fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (cont T)
  /-- A local query, of cost 1. -/
  | query {q k : ℕ} (w : Fin k ↪ V) (U : Table Val → Gate k)
      (A : Option X → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
      (hU : IsLocalKraus (fun (_ : Unit) T => placedGate Ref w (U T)) A)
      (cont : Table Val → Unit → ProbOracleComp (ClosedPorts V) α)
      (h : TableLocal q fun T => cont T ()) :
      TableLocal (q + 1) fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (U T)⟩)) (cont T)
  /-- A classical read of the table at `x`, of cost 1. -/
  | read {q : ℕ} (x : X) (cont : Val x → Table Val → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ v, TableLocal q (cont v)) : TableLocal (q + 1) fun T => cont (T x) T

/-- Charge a query by checking the operation just on its own wires, before placement
in the device and extension by the identity on the reference register. -/
theorem TableLocal.queryGate {q k : ℕ} (w : Fin k ↪ V) (U : Table Val → Gate k)
    {A : Option X → Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hU : IsLocalKraus (fun (_ : Unit) T => (U T : Matrix (Fin k → Bool) _ ℂ)) A)
    {cont : Table Val → Unit → ProbOracleComp (ClosedPorts V) α}
    (h : TableLocal Ref q fun T => cont T ()) :
    TableLocal Ref (q + 1) fun T =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (U T)⟩)) (cont T) :=
  let e := splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding)
  let f := (reindexStarAlgEquiv ℂ ℂ e.symm).toStarAlgHom.comp kroneckerOne
  .query w U _ (hU.map (kroneckerOne.comp f)) cont h

end TableLocal

section Accounting

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, DecidableEq (Val x)]
variable {D : Type} [Fintype D] [DecidableEq D]

private noncomputable def project (Val : X → Type) [∀ x, Fintype (Val x)]
    [∀ x, DecidableEq (Val x)] (D : Type) [Fintype D] [DecidableEq D] (p : X × X) :=
  occupiedAt Val D p.1 * occupiedAt Val D p.2

private theorem keep_uniform {k : ℕ} {φ : EuclideanSpace ℂ (D × Table Val)}
    (x : X) (h : Sparse k φ) : Sparse k ((uniformAt Val _ x).toEuclideanLin φ) :=
  h.map_of_supported _ fun _ _ hS hψ => (hψ.uniformAt_apply x).sparse hS

private theorem keep_occupied {k : ℕ} {φ : EuclideanSpace ℂ (D × Table Val)}
    (x : X) (h : Sparse k φ) : Sparse k ((occupiedAt Val _ x).toEuclideanLin φ) :=
  h.map_of_supported _ fun _ _ hS hψ => (hψ.occupiedAt_apply x).sparse hS

private theorem zero_occupied {φ : EuclideanSpace ℂ (D × Table Val)}
    (h : Sparse 0 φ) (x : X) : (occupiedAt Val _ x).toEuclideanLin φ = 0 := by
  have hs := sum_norm_sq_occupiedAt_le h
  simp only [Nat.cast_zero, zero_mul] at hs
  have hx := (Finset.single_le_sum (fun z _ => sq_nonneg
    ‖(occupiedAt Val _ z).toEuclideanLin φ‖) (mem_univ x)).trans hs
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((occupiedAt Val _ x).toEuclideanLin φ)])

private theorem uniform_twice (x : X) (φ : EuclideanSpace ℂ (D × Table Val)) :
    (uniformAt Val D x).toEuclideanLin ((uniformAt Val D x).toEuclideanLin φ) =
      (uniformAt Val D x).toEuclideanLin φ := by
  rw [← toEuclideanLin_mul_apply, uniformAt_mul_self]

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

omit [∀ x, DecidableEq (Val x)] in
private theorem pathMass_smul (Y : Table Val → ProbOracleComp (ClosedPorts V) α) (c : ℂ)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass Y (c • φ) s = ‖c‖ ^ 2 * pathMass Y φ s := by
  have slice_smul (T : Table Val) : slice (c • φ) T = c • slice φ T := by ext; rfl
  simp only [pathMass, slice_smul, histMass_smul, Finset.mul_sum]

omit [∀ x, DecidableEq (Val x)] in
private theorem pathMass_neg (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass Y (-φ) s = pathMass Y φ s := by
  rw [← neg_one_smul ℂ φ, pathMass_smul, norm_neg, norm_one, one_pow, one_mul]

omit [∀ x, DecidableEq (Val x)] in
private theorem pathMass_nonneg (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) {s : α → Table Val → ℝ}
    (hs : ∀ a T, 0 ≤ s a T) : 0 ≤ pathMass Y φ s := by
  have h := pathMass_mono Y φ (s := fun _ _ => 0) hs
  simpa only [pathMass_const, zero_mul, Finset.sum_const_zero] using h

omit [∀ x, DecidableEq (Val x)] in
private theorem pathMass_one (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) :
    pathMass Y φ (fun _ _ => 1) = ‖φ‖ ^ 2 := by
  rw [pathMass_const, norm_sq_eq_sum_slice]
  simp

/-- `Matches i p`: the ordered pair `i` is `p` or its swap. -/
private abbrev Matches (i p : X × X) : Prop := s(p.1, p.2) = s(i.1, i.2)

private def pieces (q : ℕ) : ℕ := if q = 0 then 1 else 4 * q - 2

private noncomputable def weight (q k : ℕ) : ℝ :=
  1 + q * ((q : ℝ) - 1) - k * ((k : ℝ) - 1)

private theorem weight_succ (q k : ℕ) : weight q k = 2 * k + weight q (k + 1) := by
  unfold weight
  push_cast
  ring

private theorem one_le_weight {K k : ℕ} (hk : k ≤ K) : 1 ≤ weight K k := by
  induction hk using Nat.decreasingInduction with
  | self => simp [weight]
  | of_succ k _ ih =>
    rw [weight_succ]
    exact le_add_of_nonneg_of_le (by positivity) ih

/-- Loss for an adaptively selected pair. With no calls only a single uniform
component contributes. The first call introduces no new occupied-pair pieces. -/
@[expose]
noncomputable def pairLoss (q : ℕ) : ℝ :=
  if q = 0 then 1 else (4 * (q : ℝ) - 2) * (1 + (q : ℝ) * ((q : ℝ) - 1))

/-- The final score restricted to the outputs whose target pair matches `i`. -/
private noncomputable def restrict (t : α → X × X) (G : α → Table Val → ℝ) (i : X × X) (a : α)
    (T : Table Val) : ℝ :=
  if Matches i (t a) then G a T else 0

private structure Score (V Ref : Type) [Wires V] [Fintype Ref] [DecidableEq Ref] (K : ℕ)
    (t : α → X × X) (G : α → Table Val → ℝ) (β : ℝ) : Prop where
  pair_ne : ∀ a, (t a).1 ≠ (t a).2
  G_nonneg : ∀ a T, 0 ≤ G a T
  split : ∀ (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (ξ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (i : X × X),
    (∃ a, Matches i (t a)) → Sparse K ξ → (uniformAt Val _ i.1).toEuclideanLin ξ = ξ →
    pathMass Y ξ (restrict t G i) ≤ β ^ 2 * ‖ξ‖ ^ 2

/-- After at most `k` calls, each ordered pair has two pieces per call after the first.
For a distinct pair, summing the pieces in both orders reconstructs the projection
onto joint occupation. Only the pieces for the output pair accrue score. -/
private def Invariant (V Ref : Type) [Wires V] [Fintype Ref] [DecidableEq Ref] (K : ℕ)
    (t : α → X × X) (G : α → Table Val → ℝ) (β : ℝ) (q : ℕ)
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α) : Prop :=
  ∀ k : ℕ, k + q ≤ K → ∀ φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val), Sparse k φ →
    ∀ (ι : Type) [Fintype ι] (π : (X × X) × ι → EuclideanSpace ℂ (ClosedDev V Ref × Table Val)),
      Fintype.card ι ≤ 2 * (k - 1) →
      (∀ p : X × X, p.1 ≠ p.2 → (project Val _ p).toEuclideanLin φ =
        ∑ i ∈ ({p, p.swap} : Finset (X × X)) ×ˢ univ, π i) →
      pathMass Y φ G ≤ pieces K *
        (∑ i, pathMass Y (π i) (restrict t G i.1) + β ^ 2 * weight K k * ‖φ‖ ^ 2)

variable {K : ℕ}
  {t : α → X × X} {G : α → Table Val → ℝ} {β : ℝ}

private theorem Score.restrict_nonneg (hS : Score V Ref K t G β) (i : X × X) (a : α)
    (T : Table Val) : 0 ≤ restrict t G i a T := by
  by_cases h : Matches i (t a)
  · rw [restrict, ite_eq_left h]
    exact hS.G_nonneg a T
  · simp only [restrict, h, ↓reduceIte, le_refl]

/-- A pair that no output selects has zero restricted score. -/
private theorem Score.project_le (hS : Score V Ref K t G β)
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α) (i : X × X)
    {ξ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)} (hξ : Sparse K ξ) :
    pathMass Y ((uniformAt Val _ i.1).toEuclideanLin ξ) (restrict t G i) ≤
      β ^ 2 * ‖ξ‖ ^ 2 := by
  by_cases hi : ∃ a, Matches i (t a)
  · exact (hS.split Y _ i hi (keep_uniform _ hξ) (uniform_twice _ _)).trans
      (mul_le_mul_of_nonneg_left (norm_sq_uniformAt_le _ _) (sq_nonneg β))
  have hz : restrict t G i = fun _ _ => 0 :=
    funext fun a => funext fun _ => ite_eq_right (fun ha => hi ⟨a, ha⟩)
  rw [hz, pathMass_const]
  simp only [zero_mul, Finset.sum_const_zero]
  positivity

private theorem sq_add_sum_le {ι : Type*} (F : Finset ι) (x : ℝ) (f : ι → ℝ) :
    (x + ∑ i ∈ F, f i) ^ 2 ≤ (1 + #F) * (x ^ 2 + ∑ i ∈ F, f i ^ 2) := by
  classical
  have h := sq_sum_le_card_mul_sum_sq (s := insert none (F.map Function.Embedding.some))
    (f := fun o : Option ι => o.elim x f)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.sum_map, Finset.sum_map, Finset.card_map] at h
  simp only [Option.elim, Function.Embedding.some_apply] at h
  simpa only [Nat.cast_add, Nat.cast_one, add_comm (#F : ℝ) 1] using h

private theorem sq_add_add_sum_le {ι : Type*} (F : Finset ι) (x x' : ℝ) (f : ι → ℝ) :
    (x + x' + ∑ i ∈ F, f i) ^ 2 ≤ (2 + #F) * (x ^ 2 + x' ^ 2 + ∑ i ∈ F, f i ^ 2) := by
  classical
  have h := sq_add_sum_le (insert none (F.map Function.Embedding.some)) x
    (fun o : Option ι => o.elim x' f)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.sum_map, Finset.sum_map, Finset.card_map] at h
  simp only [Option.elim, Function.Embedding.some_apply] at h
  push_cast at h
  calc (x + x' + ∑ i ∈ F, f i) ^ 2 = (x + (x' + ∑ i ∈ F, f i)) ^ 2 := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- At a leaf, split off the part uniform at the first cell, then the part uniform
at the second. The remainder is exactly the sum of the pieces for the output pair. -/
private theorem invariant_pure (hS : Score V Ref K t G β) (q : ℕ) (a : α) :
    Invariant V Ref K t G β q fun _ => PFunctor.FreeM.pure a := by
  intro k hk φ hφ ι _ π hcount hrem
  set p := t a with hpdef
  have hp : p.1 ≠ p.2 := hS.pair_ne a
  set F := ({p, p.swap} : Finset (X × X)) ×ˢ (univ : Finset ι)
  set S := scoreOp (D := ClosedDev V Ref) (V := Val) (G a) with hSdef
  have hSnorm : ∀ ψ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val),
      ‖S.toEuclideanLin ψ‖ ^ 2 = ∑ T, G a T * ‖slice ψ T‖ ^ 2 :=
    fun ψ => norm_sq_scoreOp (G a) (hS.G_nonneg a) ψ
  set v1 := (uniformAt Val _ p.1).toEuclideanLin φ with hv1
  set v2 := (occupiedAt Val _ p.1).toEuclideanLin ((uniformAt Val _ p.2).toEuclideanLin φ) with hv2
  have hdec : φ = v1 + v2 + ∑ i ∈ F, π i := by
    rw [← hrem p hp, project, toEuclideanLin_mul_apply, add_assoc, hv2, ← map_add,
      ← LinearMap.add_apply, ← map_add, uniformAt_add_occupiedAt, Matrix.toLpLin_one,
      LinearMap.id_apply, hv1,
      ← LinearMap.add_apply, ← map_add, uniformAt_add_occupiedAt, Matrix.toLpLin_one,
      LinearMap.id_apply]
  -- the norm bound before squaring
  have hn : ‖S.toEuclideanLin φ‖ ≤ ‖S.toEuclideanLin v1‖ + ‖S.toEuclideanLin v2‖ +
      ∑ i ∈ F, ‖S.toEuclideanLin (π i)‖ := by
    conv_lhs => rw [hdec]
    rw [map_add, map_add, map_sum]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
  -- Bound the two uniform components in opposite orders.
  have leaf (i : X × X) (hi : Matches i p)
      (v : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (hv : Sparse k v)
      (hu : (uniformAt Val _ i.1).toEuclideanLin v = v) :
      ‖S.toEuclideanLin v‖ ^ 2 ≤ β ^ 2 * ‖v‖ ^ 2 := by
    have h := hS.split (fun _ => PFunctor.FreeM.pure a) v i ⟨a, hi⟩ (Sparse.mono (by omega) hv) hu
    rw [hSnorm]
    rw [pathMass_pure] at h
    change Matches i (t a) at hi
    simpa only [restrict, ite_eq_left hi] using h
  have hx1 := leaf p rfl v1 (keep_uniform _ hφ) (uniform_twice _ _)
  have hx2 := leaf p.swap Sym2.eq_swap v2
    (keep_occupied _ (keep_uniform _ hφ)) (by
      rw [Prod.fst_swap, hv2, toEuclideanLin_comm_apply (uniformAt_commute_occupiedAt _ _),
        uniform_twice])
  have hv12 : ‖v1‖ ^ 2 + ‖v2‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    have h1 := norm_sq_uniformAt_add_norm_sq_occupiedAt p.1 φ
    have h2 : ‖v2‖ ^ 2 ≤ ‖(occupiedAt Val _ p.1).toEuclideanLin φ‖ ^ 2 := by
      rw [hv2, toEuclideanLin_comm_apply (uniformAt_commute_occupiedAt _ _).symm]
      exact norm_sq_uniformAt_le _ _
    linarith
  -- Only the pieces matching the selected pair contribute.
  have hy : ∀ i ∈ F, ‖S.toEuclideanLin (π i)‖ ^ 2 =
      pathMass (fun _ => (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α)) (π i)
        (restrict t G i.1) := by
    intro i hi
    rw [pathMass_pure, hSnorm]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hm : Matches i.1 (t a) := by
      apply Eq.symm
      exact Sym2.mk_eq_mk_iff.mpr (by
        simpa only [mem_insert, mem_singleton] using (mem_product.mp hi).1)
    rw [restrict, ite_eq_left hm]
  have hyF : ∑ i ∈ F, ‖S.toEuclideanLin (π i)‖ ^ 2 ≤
      ∑ i, pathMass (fun _ => (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α)) (π i)
        (restrict t G i.1) := by
    rw [Finset.sum_congr rfl hy]
    exact Finset.sum_le_univ_sum_of_nonneg fun i =>
      pathMass_nonneg _ _ (hS.restrict_nonneg _)
  -- Cauchy–Schwarz
  have hcs : ‖S.toEuclideanLin φ‖ ^ 2 ≤ (((if k = 0 then 1 else 2 : ℕ) : ℝ) + #F) *
      (‖S.toEuclideanLin v1‖ ^ 2 + ‖S.toEuclideanLin v2‖ ^ 2 +
        ∑ i ∈ F, ‖S.toEuclideanLin (π i)‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    by_cases hk0 : k = 0
    · subst hk0
      have hv2z : v2 = 0 := by
        rw [hv2, toEuclideanLin_comm_apply (uniformAt_commute_occupiedAt _ _).symm,
          zero_occupied hφ _, map_zero]
      rw [hv2z, map_zero, norm_zero, add_zero]
      simpa using sq_add_sum_le F _ fun i => ‖S.toEuclideanLin (π i)‖
    · simpa [hk0] using sq_add_add_sum_le F _ _ fun i => ‖S.toEuclideanLin (π i)‖
  rw [pathMass_pure, ← hSnorm]
  refine hcs.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · have hF : #F ≤ 2 * Fintype.card ι := by
      rw [Finset.card_product, Finset.card_univ]
      exact Nat.mul_le_mul_right _ Finset.card_le_two
    have h : (if k = 0 then 1 else 2) + #F ≤ pieces K := by
      unfold pieces
      split_ifs <;> omega
    exact_mod_cast h
  · have hW : 1 ≤ weight K k := by
      exact one_le_weight (show k ≤ K by omega)
    have hβ : β ^ 2 * (‖v1‖ ^ 2 + ‖v2‖ ^ 2) ≤ β ^ 2 * weight K k * ‖φ‖ ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv12.trans (le_mul_of_one_le_left (sq_nonneg _) hW))
        (sq_nonneg β)
    linarith

/-- Sampling, measurement and fixed gates act on the device alone. They commute
with the joint occupation projection and preserve sparsity. -/
private theorem invariant_device {Rep : Type} [Fintype Rep]
    (Gd : Rep → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts V) α}
    {Y' : Rep → Table Val → ProbOracleComp (ClosedPorts V) α}
    (hY : ∀ φ s, pathMass Y φ s = ∑ r, pathMass (Y' r) ((onDevice (Gd r)).toEuclideanLin φ) s)
    (ih : ∀ r, Invariant V Ref K t G β q (Y' r)) : Invariant V Ref K t G β q Y := by
  intro k hk φ hφ ι _ π hcount hrem
  have key : ∀ r, pathMass (Y' r) ((onDevice (Gd r)).toEuclideanLin φ) G ≤
      pieces K * (∑ i, pathMass (Y' r) ((onDevice (Gd r)).toEuclideanLin (π i))
        (restrict t G i.1) + β ^ 2 * weight K k *
          ‖(onDevice (Gd r)).toEuclideanLin φ‖ ^ 2) := by
    intro r
    refine ih r k hk _ (Sparse.onDevice_apply _ hφ) ι _ hcount (fun p hp => ?_)
    have hc : Commute (project Val (ClosedDev V Ref) p) (onDevice (Gd r)) :=
      (occupiedAt_commute_onDevice p.1 _).mul_left (occupiedAt_commute_onDevice p.2 _)
    rw [toEuclideanLin_comm_apply hc, hrem p hp, map_sum]
  have hn := hY φ (fun _ _ => 1)
  simp only [pathMass_one] at hn
  rw [hY φ G]
  refine (Finset.sum_le_sum fun r _ => key r).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← hn, Finset.sum_comm]
  simp only [← hY]

/-- Each ordering contributes a uniformity test before the query and one after.
Together they cost at most twice the squared norm of their input times `β²`. -/
private theorem invariant_kraus (hS : Score V Ref K t G β) {Rep : Type} [Fintype Rep]
    {Q : Rep → Table Val → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    {A : Option X → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ} (hQ : IsLocalKraus Q A)
    {q : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts V) α}
    {Y' : Rep → Table Val → ProbOracleComp (ClosedPorts V) α}
    (hY : ∀ φ s, pathMass Y φ s = ∑ r, pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin φ) s)
    (ih : ∀ r, Invariant V Ref K t G β q (Y' r)) : Invariant V Ref K t G β (q + 1) Y := by
  intro k hk φ hφ ι _ π hcount hrem
  have hnorm : ∀ ψ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val),
      ∑ r, ‖(ctrl (Q r)).toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 :=
    fun ψ => by simpa only [pathMass_one] using (hY ψ (fun _ _ => 1)).symm
  -- the split vectors before the query
  set η : X × X → EuclideanSpace ℂ (ClosedDev V Ref × Table Val) := fun j =>
    (occupiedAt Val _ j.2).toEuclideanLin ((onDevice (A (some j.1))).toEuclideanLin φ) with hη
  -- Apply the two-cell commutator to the current vector.
  have hcomm : ∀ r p, p.1 ≠ p.2 →
      (project Val _ p).toEuclideanLin ((ctrl (Q r)).toEuclideanLin φ) =
        (ctrl (Q r)).toEuclideanLin ((project Val _ p).toEuclideanLin φ) +
          ∑ j ∈ ({p, p.swap} : Finset (X × X)),
            ((ctrl (Q r)).toEuclideanLin ((uniformAt Val _ j.1).toEuclideanLin (η j)) -
              (uniformAt Val _ j.1).toEuclideanLin ((ctrl (Q r)).toEuclideanLin (η j))) := by
    intro r p hp
    have h := congrArg (fun M => M.toEuclideanLin φ)
      (eq_add_of_sub_eq' (hQ.occupiedAt_mul_ctrl_sub r hp)).symm
    simp only [toEuclideanLin_mul_apply, map_add, map_sub, map_sum, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.sum_apply] at h
    simpa only [project, toEuclideanLin_mul_apply] using h.symm
  have hrest : ∀ (ψ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ), ∑ r,
      pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin ψ) s = pathMass Y ψ s :=
    fun ψ s => (hY ψ s).symm
  by_cases hk0 : k = 0
  · subst hk0
    have hη0 : ∀ j, η j = 0 := fun j => by
      rw [hη]
      simp only
      rw [toEuclideanLin_comm_apply (occupiedAt_commute_onDevice _ _), zero_occupied hφ _, map_zero]
    have key : ∀ r, pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin φ) G ≤
        pieces K * (∑ i, pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin (π i))
          (restrict t G i.1) + β ^ 2 * weight K 1 *
            ‖(ctrl (Q r)).toEuclideanLin φ‖ ^ 2) := by
      intro r
      refine ih r 1 (by omega) _ (Sparse.ctrl_apply hQ r hφ) ι _ hcount (fun p hp => ?_)
      rw [hcomm r p hp, hrem p hp, map_sum]
      simp only [hη0, map_zero, sub_self, Finset.sum_const_zero, add_zero]
    rw [hY φ G, weight_succ K 0, Nat.cast_zero, mul_zero, zero_add]
    refine (Finset.sum_le_sum fun r _ => key r).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm, Finset.sum_comm]
    simp only [hrest]
  · let π' (r : Rep) (i : (X × X) × (ι ⊕ Bool)) :=
      Sum.elim (fun b => (ctrl (Q r)).toEuclideanLin (π (i.1, b))) (fun b : Bool =>
        if b then (ctrl (Q r)).toEuclideanLin ((uniformAt Val _ i.1.1).toEuclideanLin (η i.1))
        else -(uniformAt Val _ i.1.1).toEuclideanLin ((ctrl (Q r)).toEuclideanLin (η i.1))) i.2
    have key : ∀ r, pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin φ) G ≤
        pieces K * (∑ i, pathMass (Y' r) (π' r i) (restrict t G i.1) +
          β ^ 2 * weight K (k + 1) * ‖(ctrl (Q r)).toEuclideanLin φ‖ ^ 2) := by
      intro r
      refine ih r (k + 1) (by omega) _ (Sparse.ctrl_apply hQ r hφ) _ _ ?_ ?_
      · rw [Fintype.card_sum, Fintype.card_bool]
        omega
      intro p hp
      rw [hcomm r p hp, hrem p hp, Finset.sum_product, Finset.sum_product, map_sum]
      simp only [Fintype.sum_sum_type, π', Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool,
        ↓reduceIte, Bool.false_eq_true, sub_eq_add_neg, map_sum, Finset.sum_add_distrib]
    -- the new pieces cost `2 β² ‖η j‖²` per pair
    have hnew : ∀ j : X × X, ∑ b : Bool, ∑ r, pathMass (Y' r) (π' r (j, .inr b))
        (restrict t G j) ≤ 2 * (β ^ 2 * ‖η j‖ ^ 2) := by
      intro j
      rw [Finset.sum_comm]
      simp only [π', Sum.elim_inr, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
        pathMass_neg, Finset.sum_add_distrib, hrest]
      have hη : Sparse k (η j) := keep_occupied _ (Sparse.onDevice_apply _ hφ)
      rw [two_mul]
      refine add_le_add (hS.project_le Y j (Sparse.mono (by omega) hη)) ?_
      rw [← hnorm (η j), Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ =>
        hS.project_le _ j (Sparse.mono (by omega) (Sparse.ctrl_apply hQ r hη))
    -- Sum over addresses only after bounding the two pieces for each ordering.
    have hsum_η : ∑ j : X × X, ‖η j‖ ^ 2 ≤ k * ‖φ‖ ^ 2 :=
      hQ.sum_norm_sq_occupiedAt_onDevice_le hφ
    rw [hY φ G, weight_succ K k]
    refine (Finset.sum_le_sum fun r _ => key r).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, π', Sum.elim_inl, Finset.sum_add_distrib]
    simp only [hrest]
    have hnew' := Finset.sum_le_sum (s := univ) fun j _ => hnew j
    simp only [π', ← Finset.mul_sum] at hnew'
    linarith [hnew'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_η (sq_nonneg β)) (by norm_num))]

/-- The invariant holds for every family with the stated call budget. -/
private theorem invariant_of_tableLocal (hS : Score V Ref K t G β) {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts V) α} (h : TableLocal Ref q Y) :
    Invariant V Ref K t G β q Y := by
  induction h with
  | pure a => exact invariant_pure hS _ a
  | mono hq _ ih => exact fun k hk => ih k (by omega)
  | sample k cont _ ih =>
    refine invariant_device (fun _ : Fin (k + 1) =>
      ((((√((k : ℝ) + 1))⁻¹ : ℝ) : ℂ) • (1 : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)))
      (fun φ s => ?_) ih
    · rw [pathMass_sample]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      rw [onDevice, Matrix.smul_kronecker, one_kronecker_one,
        map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, pathMass_smul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk]
  | measure w cont _ ih =>
    exact invariant_device (placedOutcome Ref w)
      (fun φ s => pathMass_measure w cont φ s) ih
  | same w U cont _ ih =>
    refine invariant_device (fun _ : Unit => placedGate Ref w U)
      (fun φ s => ?_) fun _ => ih
    rw [pathMass_same, Fintype.sum_unique]
  | query w U A hU cont _ ih =>
    refine invariant_kraus hS hU (fun φ s => ?_) fun _ => ih
    rw [pathMass_query, Fintype.sum_unique]
  | read x cont _ ih =>
    exact invariant_kraus hS (isLocalKraus_read x)
      (fun φ s => pathMass_read (fun T => T x) cont φ s) ih

variable [Nonempty (Table Val)]

private theorem expect_score_le [Fintype α] (hS : Score V Ref K t G β)
    {Y : Table Val → ProbOracleComp (ClosedPorts V) α} (h : TableLocal Ref K Y)
    (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ1 : ‖ψ‖ = 1) :
    (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ b, G b T *
      ((ProbOracleComp.runWith (closedHandler V) (Y T) (pureDeviceState ψ hψ1)).map Prod.fst
        b).toReal ≤ pairLoss K * β ^ 2 := by
  rw [← pathMass_allPlus_eq_expect]
  have key := invariant_of_tableLocal hS h 0 (by omega) _ (sparse_allPlus ψ)
    Empty (fun i => Empty.elim i.2) (by simp)
    (fun p _ => by rw [project, toEuclideanLin_mul_apply, occupiedAt_allPlus, map_zero]; simp)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, norm_allPlus, hψ1, one_pow,
    mul_one] at key
  refine key.trans_eq ?_
  cases K with
  | zero => simp [pairLoss, pieces, weight]
  | succ k =>
    simp only [pairLoss, pieces, weight, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_sub
      (show 2 ≤ 4 * (k + 1) by omega)]
    push_cast
    ring

/-- Bound the expected score of a pair selected by the output, under either ordering.
The table is nonempty so the normalized sum is the expectation under a uniform law.
Only pairs selected by some output need an envelope bound. -/
theorem TableLocal.expect_le_of_pair [Fintype α]
    {q : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts V) α}
    (h : TableLocal Ref q Y) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ : ‖ψ‖ = 1)
    (ht : ∀ a, (t a).1 ≠ (t a).2) (hG : ∀ a T, 0 ≤ G a T)
    {Γ : X → X → Table Val → ℝ}
    (hle : ∀ z w a, s((t a).1, (t a).2) = s(z, w) → ∀ T, G a T ≤ Γ z w T)
    (hs : ∀ z w, (∃ a, s((t a).1, (t a).2) = s(z, w)) →
      ∀ ξ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val), Sparse q ξ →
      (uniformAt Val _ z).toEuclideanLin ξ = ξ →
        ∑ T, Γ z w T * ‖slice ξ T‖ ^ 2 ≤ β ^ 2 * ‖ξ‖ ^ 2) :
    (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ b, G b T *
      ((ProbOracleComp.runWith (closedHandler V) (Y T) (pureDeviceState ψ hψ)).map Prod.fst
        b).toReal ≤ pairLoss q * β ^ 2 := by
  refine expect_score_le ⟨ht, hG, ?_⟩ h ψ hψ
  intro Z ξ i hi hk hz
  refine (pathMass_le_of_le Z ξ ?_).trans (hs _ _ hi ξ hk hz)
  intro a T
  unfold restrict
  split
  · next h => exact hle _ _ a h T
  · obtain ⟨b, hb⟩ := hi
    exact (hG b T).trans (hle _ _ b hb T)

omit [∀ x, DecidableEq (Val x)] in
/-- Apply the pair estimate when the value of the first address selects a cell injectively.
As above, the table is nonempty so that uniform sampling is defined. -/
theorem TableLocal.expect_le_of_outerCell [Fintype α]
    {q : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts V) α}
    (h : TableLocal Ref q Y) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ : ‖ψ‖ = 1)
    (ht : ∀ a, (t a).1 ≠ (t a).2) (hG : ∀ a T, 0 ≤ G a T)
    {Γ : X → X → Table Val → ℝ}
    (hle : ∀ z w a, s((t a).1, (t a).2) = s(z, w) → ∀ T, G a T ≤ Γ z w T)
    (hu : ∀ z w, (∃ a, s((t a).1, (t a).2) = s(z, w)) → ∀ T, Γ z w T ≤ 1)
    (hs : ∀ z w, (∃ a, s((t a).1, (t a).2) = s(z, w)) →
      ∃ (c : Val z → X) (ε : ℝ), Function.Injective c ∧
      (∀ T, (Fintype.card (Val (c (T z))) : ℝ)⁻¹ *
        ∑ v, Γ z w (Function.update T (c (T z)) v) ≤ ε) ∧
      (Real.sqrt ε + Real.sqrt (q / Fintype.card (Val z) : ℝ)) ^ 2 ≤ β ^ 2) :
    (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ b, G b T *
      ((ProbOracleComp.runWith (closedHandler V) (Y T) (pureDeviceState ψ hψ)).map Prod.fst
        b).toReal ≤ pairLoss q * β ^ 2 := by
  classical
  refine expect_score_le ⟨ht, hG, ?_⟩ h ψ hψ
  intro Z ξ i hi hk hz
  obtain ⟨c, ε, hinj, havg, hβ⟩ := hs _ _ hi
  obtain ⟨a, ha⟩ := hi
  exact (pathMass_pair_le_of_outerCell Z ξ (fun a => s((t a).1, (t a).2)) G _ _ hinj
    (hle _ _) (fun T => (hG a T).trans (hle _ _ a ha T)) (hu _ _ ⟨a, ha⟩) havg hz hk).trans
      (mul_le_mul_of_nonneg_right hβ (sq_nonneg _))

end Accounting

end Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
