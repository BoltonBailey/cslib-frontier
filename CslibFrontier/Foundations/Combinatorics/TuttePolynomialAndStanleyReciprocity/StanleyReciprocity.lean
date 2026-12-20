/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.ChromaticAndNBC
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Acyclic orientations and Stanley's chromatic reciprocity theorem

Establishes Stanley's (1973) chromatic reciprocity theorem on finite edge-indexed multigraphs
`EdgeGraph V E` and its specialization to acyclic orientations:

* Acyclic orientations `IsAcyclicOrient` and weakly compatible `(orientation, k-coloring)` pairs
  `IsStanleyCompatible`, represented as documented `Prop`-valued structures with computable
  `Decidable` instances.
* **Stanley's (1973) chromatic reciprocity theorem** (`stanley_chromatic_reciprocity`):
  for every `k : ℕ`, `(-1) ^ |V| * χ_G(-k)` equals the number of weakly compatible pairs `(D, c)`
  of an acyclic orientation `D` and a `k`-coloring `c`.
* **Acyclic orientation count** (`card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte`):
  specializing at `k = 1`, `#AcyclicOrientations(G) = (-1) ^ |V| * χ_G(-1) = T_G(2, 0)`.

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.IsAcyclicOrient`: acyclic orientation `D : V → V → Bool` of
  a multigraph (`Prop`-valued structure with `orient_edge`, `edge_adj`, and `acyclic`).
* `Cslib.Combinatorics.TuttePolynomial.IsStanleyCompatible`: weakly compatible pair `(D, c)` of an
  acyclic orientation `D` and a `k`-coloring `c` (`Prop`-valued structure with `acyclicOrient` and
  `monotone`).

## Main results

* `Cslib.Combinatorics.TuttePolynomial.stanley_chromatic_reciprocity`: Stanley's chromatic
  reciprocity theorem.
* `Cslib.Combinatorics.TuttePolynomial.card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte`:
  evaluation `#AcyclicOrientations(G) = (-1) ^ |V| * χ_G(-1) = T_G(2, 0)`.

## Implementation notes

* Computable decidability of `IsAcyclicOrient` bounds directed path lengths in `[1, |V|]` via
  private `DirWalkSteps` and the pigeonhole principle.
* Chromatic polynomial deletion–contraction and the matching Stanley-compatible recurrences are
  kept private; for a non-loop edge `e = (u, v)` without parallel edges, compatible pairs on `G`
  decompose into fibers over `G \ e` (contributing `1` extension ordinarily, and `2` precisely on
  the doubly-extendable subset `stanleyExtra`), and `stanleyExtra` bijects with compatible pairs
  on `G / e`.
* No `Real` or `Complex` imports are used (`assert_not_exists Real`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* R. P. Stanley (1973)
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u

variable {V E : Type u}

/-- Acyclic orientation `D : V → V → Bool` of the multigraph adjacency relation. -/
structure IsAcyclicOrient [Fintype E] (G : EdgeGraph V E) (D : V → V → Bool) : Prop where
  /-- Every edge of `G` is oriented in at least one direction. -/
  orient_edge :
    ∀ e : E, D (G.ends e).fst (G.ends e).snd = true ∨ D (G.ends e).snd (G.ends e).fst = true
  /-- Every directed arc comes from an edge of `G`. -/
  edge_adj : ∀ u v : V, D u v = true → EdgeAdj G univ u v
  /-- The directed relation contains no directed cycle. -/
  acyclic : ∀ v : V, ¬ Relation.TransGen (fun a b => D a b = true) v v

/-- Existence of a directed walk of exact length `k` in a Boolean adjacency relation `D`. -/
private def DirWalkSteps (D : V → V → Bool) : ℕ → V → V → Prop :=
  Nat.rec (fun u v => u = v) (fun _ ih u v => ∃ w : V, ih u w ∧ D w v = true)

section DirectedWalkDecidability

private theorem dirWalkSteps_trans {D : V → V → Bool} {k₁ k₂ : ℕ} {a b c : V}
    (h₁ : DirWalkSteps D k₁ a b) (h₂ : DirWalkSteps D k₂ b c) :
    DirWalkSteps D (k₁ + k₂) a c := by
  induction k₂ generalizing c with
  | zero => exact (show b = c from h₂) ▸ h₁
  | succ _ ih =>
    rcases h₂ with ⟨z, hz, hzc⟩
    exact ⟨z, ih hz, hzc⟩

private theorem dirWalkSteps_to_fin_path {D : V → V → Bool} {k : ℕ} {a b : V}
    (hw : DirWalkSteps D k a b) :
    ∃ f : Fin (k + 1) → V, f 0 = a ∧ f (Fin.last k) = b ∧
      ∀ i : Fin k, D (f i.castSucc) (f i.succ) = true := by
  induction k generalizing b with
  | zero => exact ⟨fun _ => a, rfl, hw, fun i => i.elim0⟩
  | succ k ih =>
    rcases hw with ⟨w, hw, hwb⟩
    obtain ⟨f, h0, hlast, hstep⟩ := ih hw
    refine ⟨Fin.snoc f b, by simp [Fin.snoc, h0], by simp [Fin.snoc], fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa [Fin.snoc, hlast] using hwb
    | cast j =>
      rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      exact hstep j

private theorem dirWalkSteps_of_fin_path {D : V → V → Bool} {k : ℕ}
    (f : Fin (k + 1) → V) (hstep : ∀ i : Fin k, D (f i.castSucc) (f i.succ) = true) :
    DirWalkSteps D k (f 0) (f (Fin.last k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact ⟨f (Fin.last k).castSucc,
      ih (fun i => f i.castSucc) (fun i => hstep i.castSucc),
      hstep (Fin.last k)⟩

/-- On a finite vertex set, `TransGen` for `D` holds iff a directed walk of length in
`[1, |V|]` exists. -/
private theorem transGen_bool_iff_exists_dirWalkSteps [Fintype V] (D : V → V → Bool) (u v : V) :
    Relation.TransGen (fun a b => D a b = true) u v ↔
      ∃ k ∈ Icc 1 (Fintype.card V), DirWalkSteps D k u v := by
  constructor
  · intro h
    have hex : ∃ k, 1 ≤ k ∧ DirWalkSteps D k u v := by
      induction h with
      | single hab => exact ⟨1, le_rfl, u, rfl, hab⟩
      | tail _ hbc ih =>
        obtain ⟨k, _, hk⟩ := ih
        exact ⟨k + 1, by omega, _, hk, hbc⟩
    obtain ⟨k, hk1, hk⟩ := hex
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hle : k ≤ Fintype.card V
      · exact ⟨k, mem_Icc.mpr ⟨hk1, hle⟩, hk⟩
      · obtain ⟨f, h0, hlast, hstep⟩ := dirWalkSteps_to_fin_path hk
        obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun t : Fin k => f t.castSucc) (by rw [Fintype.card_fin]; omega)
        wlog hij : i < j generalizing i j
        · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
        have : i.val < j.val := hij
        have : j.val < k := j.isLt
        have hw1 : DirWalkSteps D i.val u (f i.castSucc) := by
          let f1 : Fin (i.val + 1) → V := fun t => f ⟨t.val, by omega⟩
          have hs1 := dirWalkSteps_of_fin_path f1 fun t => hstep ⟨t.val, by omega⟩
          rwa [show f1 0 = u from h0,
            show f1 (Fin.last i.val) = f i.castSucc from congrArg f (Fin.ext rfl)] at hs1
        have hw2 : DirWalkSteps D (k - j.val) (f j.castSucc) v := by
          let f2 : Fin (k - j.val + 1) → V := fun t => f ⟨j.val + t.val, by omega⟩
          have hs2 := dirWalkSteps_of_fin_path f2 fun t => by
            have hst := hstep ⟨j.val + t.val, by omega⟩
            simpa [f2, Nat.add_assoc] using hst
          have hf2_last : f2 (Fin.last (k - j.val)) = v :=
            (congrArg f (Fin.ext (by simp only [Fin.val_last]; omega))).trans hlast
          rwa [show f2 0 = f j.castSucc from congrArg f (Fin.ext (by simp)), hf2_last] at hs2
        exact ih (i.val + (k - j.val)) (by omega) (by omega)
          (dirWalkSteps_trans hw1 (hfij ▸ hw2))
  · rintro ⟨k, hk, hwalk⟩
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    clear hk
    induction k generalizing v with
    | zero => omega
    | succ k ih =>
      rcases hwalk with ⟨w, hw, hwv⟩
      by_cases hk0 : k = 0
      · subst hk0
        exact Relation.TransGen.single ((show u = w from hw) ▸ hwv)
      · exact Relation.TransGen.tail (ih w hw (by omega)) hwv

end DirectedWalkDecidability

instance instDecidableIsAcyclicOrient [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (D : V → V → Bool) : Decidable (IsAcyclicOrient G D) := by
  let dirStep : ℕ → V → V → Prop :=
    Nat.rec (fun u v => u = v) (fun _ ih u v => ∃ w : V, ih u w ∧ D w v = true)
  let hdec : ∀ k u v, Decidable (dirStep k u v) :=
    Nat.rec (motive := fun k => ∀ u v, Decidable (dirStep k u v))
      (fun u v => inferInstanceAs (Decidable (u = v)))
      (fun _ ih u v => letI := ih; Fintype.decidableExistsFintype)
  letI : ∀ u v : V, Decidable (Relation.TransGen (fun a b => D a b = true) u v) := fun u v =>
    letI : Decidable (∃ k ∈ Icc 1 (Fintype.card V), dirStep k u v) :=
      @Finset.decidableExistsAndFinset _ (Icc 1 (Fintype.card V)) (fun k => dirStep k u v)
        (fun k => hdec k u v)
    decidable_of_iff (∃ k ∈ Icc 1 (Fintype.card V), dirStep k u v)
      (by exact (transGen_bool_iff_exists_dirWalkSteps D u v).symm)
  exact decidable_of_iff
    ((∀ e : E, D (G.ends e).fst (G.ends e).snd = true ∨ D (G.ends e).snd (G.ends e).fst = true) ∧
      (∀ u v : V, D u v = true → EdgeAdj G univ u v) ∧
      ∀ v : V, ¬ Relation.TransGen (fun a b => D a b = true) v v)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Weakly compatible `(D, c)` pair of an acyclic orientation `D` and a `k`-coloring `c`. -/
structure IsStanleyCompatible [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (p : (V → V → Bool) × (V → Fin k)) : Prop where
  /-- The first component is an acyclic orientation of `G`. -/
  acyclicOrient : IsAcyclicOrient G p.fst
  /-- The coloring is weakly increasing along every directed arc of `D`. -/
  monotone : ∀ u v : V, p.fst u v = true → p.snd u ≤ p.snd v

instance instDecidableIsStanleyCompatible [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (p : (V → V → Bool) × (V → Fin k)) :
    Decidable (IsStanleyCompatible G p) :=
  decidable_of_iff
    (IsAcyclicOrient G p.fst ∧ ∀ u v : V, p.fst u v = true → p.snd u ≤ p.snd v)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-! ### Chromatic Polynomial Deletion–Contraction -/

section ChromaticDeletionContraction

private theorem poly_eq_of_nat_eval_eq {p q : Polynomial ℤ}
    (h : ∀ k : ℕ, p.eval (k : ℤ) = q.eval (k : ℤ)) : p = q :=
  p.eq_of_infinite_eval_eq q <|
    (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono <| by
      rintro _ ⟨k, rfl⟩
      exact h k

/-- A multigraph with a self-loop has chromatic polynomial `0`. -/
private theorem chromPoly_of_isLoop [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {e : E} (he : IsLoop G e) : chromPoly G = 0 := by
  classical
  refine poly_eq_of_nat_eval_eq fun k => ?_
  rw [(eval_chromPoly_nat_and_tutte G k 0).1, Polynomial.eval_zero,
    show univ.filter (IsProperEdgeColoring G (k := k)) = ∅ from
      eq_empty_iff_forall_notMem.mpr fun c hc => (mem_filter.mp hc).2 e (congrArg c he),
    card_empty, Nat.cast_zero]

/-- Deleting an edge that has a parallel edge leaves `chromPoly G` unchanged. -/
private theorem chromPoly_of_parallel [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E}
    (hpar : EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd) :
    chromPoly G = chromPoly (deleteEdge G e) := by
  refine poly_eq_of_nat_eval_eq fun k => ?_
  rw [(eval_chromPoly_nat_and_tutte G k 0).1,
    (eval_chromPoly_nat_and_tutte (deleteEdge G e) k 0).1]
  congr 2
  refine Finset.filter_congr fun c _ => ⟨fun h x => h x.val, fun h x => ?_⟩
  by_cases hx : x = e
  · subst hx
    rcases hpar with ⟨f, _, h1 | h2⟩
    · have hf := h f
      rwa [show (deleteEdge G x).ends f = _ from h1] at hf
    · have hf := h f
      rw [show (deleteEdge G x).ends f = _ from h2] at hf
      exact hf.symm
  · exact h ⟨x, hx⟩

/-- Deletion–contraction for the chromatic polynomial at any non-loop edge `e`. -/
private theorem chromPoly_deletion_contraction [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (_hnl : ¬ IsLoop G e) :
    chromPoly G = chromPoly (deleteEdge G e) - chromPoly (contractEdge G e) := by
  refine poly_eq_of_nat_eval_eq fun k => ?_
  rw [Polynomial.eval_sub, (eval_chromPoly_nat_and_tutte G k 0).1,
    (eval_chromPoly_nat_and_tutte (deleteEdge G e) k 0).1,
    (eval_chromPoly_nat_and_tutte (contractEdge G e) k 0).1]
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have heconn_sing := edgeConn_singleton_iff G e
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (univ.filter (IsProperEdgeColoring (deleteEdge G e) (k := k))) (fun c => c u = c v) (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_filter] at hsplit
  have hG_eq : (univ.filter fun c : V → Fin k =>
      IsProperEdgeColoring (deleteEdge G e) c ∧ c u ≠ c v) =
      univ.filter (IsProperEdgeColoring G (k := k)) :=
    Finset.filter_congr fun c _ =>
      ⟨fun ⟨h1, h2⟩ x => if hx : x = e then hx ▸ h2 else h1 ⟨x, hx⟩,
        fun h => ⟨fun x => h x.val, h e⟩⟩
  have hcon_card : (univ.filter fun c : V → Fin k =>
      IsProperEdgeColoring (deleteEdge G e) c ∧ c u = c v).card =
      (univ.filter (IsProperEdgeColoring (contractEdge G e) (k := k))).card :=
    Finset.card_bij
      (fun c hc => Quotient.lift c fun a b hab => by
        rcases (heconn_sing a b).mp hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (mem_filter.mp hc).2.2
        · exact (mem_filter.mp hc).2.2.symm)
      (fun _ hc => mem_filter.mpr ⟨mem_univ _, fun x => (mem_filter.mp hc).2.1 x⟩)
      (fun _ _ _ _ h => funext fun w => congrFun h (Quotient.mk _ w))
      (fun cq hcq => ⟨fun w => cq (Quotient.mk _ w), mem_filter.mpr ⟨mem_univ _,
        fun x => (mem_filter.mp hcq).2 x,
        congrArg cq (Quotient.sound ((heconn_sing u v).mpr (.inr (.inl ⟨rfl, rfl⟩))))⟩,
        funext fun q => Quotient.inductionOn q fun _ => rfl⟩)
  rw [hG_eq, hcon_card] at hsplit
  omega

end ChromaticDeletionContraction

/-! ### Stanley's Chromatic Reciprocity Theorem -/

section StanleyReciprocity

/-- Add a single directed arc `a → b` to a Boolean orientation `D`. -/
private def addDir [DecidableEq V] (a b : V) (D : V → V → Bool) : V → V → Bool :=
  fun x y => if x = a ∧ y = b then true else D x y

/-- Remove both directed arcs between `u` and `v` from a Boolean orientation `D`. -/
private def dropEdgeDir [DecidableEq V] (u v : V) (D : V → V → Bool) : V → V → Bool :=
  fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then false else D x y

private theorem transGen_le_of_compatible {k : ℕ} {D : V → V → Bool} {c : V → Fin k}
    (hcomp : ∀ u v : V, D u v = true → c u ≤ c v) {a b : V}
    (h : Relation.TransGen (fun x y => D x y = true) a b) : c a ≤ c b := by
  induction h with
  | single hxy => exact hcomp _ _ hxy
  | tail _ hyz ih => exact ih.trans (hcomp _ _ hyz)

private theorem transGen_addDir_iff [DecidableEq V] (D : V → V → Bool) (a b u v : V) :
    Relation.TransGen (fun x y => addDir a b D x y = true) u v ↔
      Relation.TransGen (fun x y => D x y = true) u v ∨
      (Relation.ReflTransGen (fun x y => D x y = true) u a ∧
       Relation.ReflTransGen (fun x y => D x y = true) b v) := by
  constructor
  · intro h
    induction h with
    | single hxy =>
      unfold addDir at hxy
      split_ifs at hxy with hab
      · exact .inr ⟨hab.1 ▸ .refl, hab.2 ▸ .refl⟩
      · exact .inl (.single hxy)
    | tail _ hbc ih =>
      unfold addDir at hbc
      split_ifs at hbc with hab
      · exact .inr ⟨ih.elim (fun h1 => hab.1 ▸ h1.to_reflTransGen) And.left, hab.2 ▸ .refl⟩
      · exact ih.imp (fun h1 => .tail h1 hbc) fun ⟨h1, h2⟩ => ⟨h1, .tail h2 hbc⟩
  · have hle : ∀ x y, D x y = true → addDir a b D x y = true := fun _ _ h => by
      unfold addDir; split_ifs <;> simp [h]
    rintro (h | ⟨h1, h2⟩)
    · exact Relation.TransGen.mono hle u v h
    · have hstep : Relation.TransGen (fun p q => addDir a b D p q = true) a v :=
        Relation.TransGen.head' (by simp [addDir]) (Relation.ReflTransGen.mono hle b v h2)
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp
          (Relation.ReflTransGen.mono hle u a h1) with rfl | h1'
      · exact hstep
      · exact h1'.trans hstep

private theorem acyclic_addDir [DecidableEq V] {D : V → V → Bool}
    (hacyc : ∀ w : V, ¬ Relation.TransGen (fun x y => D x y = true) w w)
    {a b : V} (hab : a ≠ b) (hnot : ¬ Relation.TransGen (fun x y => D x y = true) b a) :
    ∀ w : V, ¬ Relation.TransGen (fun x y => addDir a b D x y = true) w w := fun w hw =>
  ((transGen_addDir_iff D a b w w).mp hw).elim (hacyc w) fun ⟨h1, h2⟩ =>
    (Relation.reflTransGen_iff_eq_or_transGen.mp (h2.trans h1)).elim hab hnot

/-- On an edgeless graph, there are `k ^ |V|` Stanley-compatible pairs. -/
private theorem card_stanleyCompatible_of_isEmpty [Fintype V] [DecidableEq V] [Fintype E]
    [IsEmpty E] (G : EdgeGraph V E) (k : ℕ) :
    (univ.filter (IsStanleyCompatible G (k := k))).card = k ^ Fintype.card V := by
  classical
  have hcard_eq : (univ.filter (IsStanleyCompatible G (k := k))).card =
      (univ : Finset (V → Fin k)).card :=
    Finset.card_bij (fun p _ => p.snd) (fun _ _ => mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ hc => Prod.ext (funext fun u => funext fun v => by
        have hfalse : ∀ p ∈ univ.filter (IsStanleyCompatible G (k := k)), p.fst u v = false :=
          fun p hp => Bool.eq_false_iff.mpr fun h =>
            let ⟨e, _, _⟩ := (mem_filter.mp hp).2.acyclicOrient.edge_adj u v h; isEmptyElim e
        rw [hfalse p₁ hp₁, hfalse p₂ hp₂]) hc)
      (fun c _ => ⟨(fun _ _ => false, c), mem_filter.mpr ⟨mem_univ _,
        ⟨⟨fun e => isEmptyElim e, (fun _ _ h => by cases h),
          (fun _ hv => by cases hv <;> contradiction)⟩,
        fun _ _ h => by cases h⟩⟩, rfl⟩)
  rw [hcard_eq, card_univ, Fintype.card_fun, Fintype.card_fin]

/-- A multigraph with a self-loop has no Stanley-compatible pairs. -/
private theorem card_stanleyCompatible_of_isLoop [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {e : E} (he : IsLoop G e) (k : ℕ) :
    (univ.filter (IsStanleyCompatible G (k := k))).card = 0 := by
  classical
  rw [show univ.filter (IsStanleyCompatible G (k := k)) = ∅ from
    eq_empty_iff_forall_notMem.mpr fun ⟨D, c⟩ hp => by
      have hao := (mem_filter.mp hp).2.acyclicOrient
      refine hao.acyclic (G.ends e).1 (.single ?_)
      rcases hao.orient_edge e with h | h <;>
        simpa [show (G.ends e).1 = (G.ends e).2 from he] using h, card_empty]

/-- Deleting an edge with a parallel edge leaves the number of Stanley-compatible pairs
unchanged. -/
private theorem card_stanleyCompatible_of_parallel [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E}
    (hpar : EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd) (k : ℕ) :
    (univ.filter (IsStanleyCompatible G (k := k))).card =
      (univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))).card := by
  classical
  have hadj_iff : ∀ a b : V, EdgeAdj G univ a b ↔ EdgeAdj (deleteEdge G e) univ a b := fun a b => by
    refine ⟨fun ⟨x, _, hx⟩ => ?_, fun ⟨x, _, hx⟩ => ⟨x.val, mem_univ _, hx⟩⟩
    by_cases hxe : x = e
    · subst hxe
      rcases hpar with ⟨f, hf, hpf⟩
      rcases hx with h | h
      · exact ⟨f, hf, by simpa only [deleteEdge, h] using hpf⟩
      · exact ⟨f, hf, (by simpa only [deleteEdge, h] using hpf : _ ∨ _).symm⟩
    · exact ⟨⟨x, hxe⟩, mem_univ _, hx⟩
  refine congrArg card (Finset.filter_congr fun ⟨D, c⟩ _ => ⟨fun hp =>
    ⟨⟨fun x => hp.acyclicOrient.orient_edge x.val,
      fun a b h => (hadj_iff a b).mp (hp.acyclicOrient.edge_adj a b h),
      hp.acyclicOrient.acyclic⟩, hp.monotone⟩, fun hp =>
    ⟨⟨fun x => ?_, fun a b h => (hadj_iff a b).mpr (hp.acyclicOrient.edge_adj a b h),
      hp.acyclicOrient.acyclic⟩, hp.monotone⟩⟩)
  by_cases hxe : x = e
  · subst hxe
    rcases hpar with ⟨f, _, h1 | h2⟩
    · have hf := hp.acyclicOrient.orient_edge f
      rwa [show (deleteEdge G x).ends f = _ from h1] at hf
    · have hf := hp.acyclicOrient.orient_edge f
      rw [show (deleteEdge G x).ends f = _ from h2] at hf
      exact hf.symm
  · exact hp.acyclicOrient.orient_edge ⟨x, hxe⟩

/-- Doubly-extendable Stanley-compatible pairs on `G \ e`: pairs whose coloring agrees on the
endpoints of `e` and whose orientation has no directed path between them in either direction. -/
private noncomputable def stanleyExtra [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) (e : E) (k : ℕ) :
    Finset ((V → V → Bool) × (V → Fin k)) :=
  open Classical in
  (univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))).filter fun p =>
    p.snd (G.ends e).fst = p.snd (G.ends e).snd ∧
    ¬ Relation.TransGen (fun a b => p.fst a b = true) (G.ends e).fst (G.ends e).snd ∧
    ¬ Relation.TransGen (fun a b => p.fst a b = true) (G.ends e).snd (G.ends e).fst

private theorem isStanleyCompatible_addDir_iff [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} {k : ℕ} {a₀ b₀ : V} (hab₀ : a₀ ≠ b₀)
    (he_ends : G.ends e = (a₀, b₀) ∨ G.ends e = (b₀, a₀))
    {p : (V → V → Bool) × (V → Fin k)} (hp : IsStanleyCompatible (deleteEdge G e) p) :
    IsStanleyCompatible G (addDir a₀ b₀ p.fst, p.snd) ↔
      ¬ Relation.TransGen (fun a b => p.fst a b = true) b₀ a₀ ∧ p.snd a₀ ≤ p.snd b₀ := by
  have hao := hp.acyclicOrient
  refine ⟨fun hp' => ⟨fun hba => hp'.acyclicOrient.acyclic a₀ <|
      (transGen_addDir_iff p.fst a₀ b₀ a₀ a₀).mpr (.inr ⟨.refl, hba.to_reflTransGen⟩),
      hp'.monotone a₀ b₀ (by simp [addDir])⟩, fun ⟨hnot, hle⟩ =>
    ⟨⟨fun x => ?_, fun a b h => ?_, acyclic_addDir hao.acyclic hab₀ hnot⟩, fun a b h => ?_⟩⟩
  · by_cases hxe : x = e
    · subst hxe
      exact he_ends.imp (fun h => by simp [addDir, h]) (fun h => by simp [addDir, h])
    · exact (hao.orient_edge ⟨x, hxe⟩).imp
        (fun h => by dsimp only [addDir]; split_ifs <;> first | rfl | exact h)
        (fun h => by dsimp only [addDir]; split_ifs <;> first | rfl | exact h)
  · dsimp only [addDir] at h
    split_ifs at h with hab
    · exact ⟨e, mem_univ e, hab.1 ▸ hab.2 ▸ he_ends⟩
    · rcases hao.edge_adj a b h with ⟨x, _, hx⟩
      exact ⟨x.val, mem_univ _, hx⟩
  · dsimp only [addDir] at h
    split_ifs at h with hab
    · rwa [hab.1, hab.2]
    · exact hp.monotone a b h

/-- Quotient orientation induced on `G / e` by an orientation `D` of `G \ e`. -/
private noncomputable def contractOrient
    (G : EdgeGraph V E) (e : E) (D : V → V → Bool) :
    Quotient (connSetoid G {e}) → Quotient (connSetoid G {e}) → Bool :=
  open Classical in
  fun q₁ q₂ => decide (∃ a b : V, Quotient.mk _ a = q₁ ∧ Quotient.mk _ b = q₂ ∧ D a b = true)

private theorem transGen_contractOrient_cases
    (G : EdgeGraph V E) (e : E) (D : V → V → Bool)
    (q₁ q₂ : Quotient (connSetoid G {e}))
    (htr : Relation.TransGen (fun x y => contractOrient G e D x y = true) q₁ q₂) :
    (∃ a b : V, Quotient.mk _ a = q₁ ∧ Quotient.mk _ b = q₂ ∧
      Relation.TransGen (fun x y => D x y = true) a b) ∨
    ((∃ a w : V, Quotient.mk _ a = q₁ ∧ (w = (G.ends e).fst ∨ w = (G.ends e).snd) ∧
      Relation.TransGen (fun x y => D x y = true) a w) ∧
     (∃ b w : V, Quotient.mk _ b = q₂ ∧ (w = (G.ends e).fst ∨ w = (G.ends e).snd) ∧
      Relation.TransGen (fun x y => D x y = true) w b)) := by
  classical
  have heconn_sing := edgeConn_singleton_iff G e
  induction htr with
  | single h12 =>
    obtain ⟨a, b, ha, hb, hab⟩ := of_decide_eq_true h12
    exact .inl ⟨a, b, ha, hb, .single hab⟩
  | @tail qm q₂ _ hm2 ih =>
    obtain ⟨c, d, hc, hd, hcd⟩ := of_decide_eq_true hm2
    rcases ih with ⟨a, b, ha, hb, hab⟩ | ⟨hstart, ⟨b, w, hb, hw, hwb⟩⟩ <;>
      rcases (heconn_sing b c).mp (Quotient.exact (hb.trans hc.symm)) with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨a, d, ha, hd, .tail hab hcd⟩
    · exact .inr ⟨⟨a, _, ha, .inl rfl, hab⟩, ⟨d, _, hd, .inr rfl, .single hcd⟩⟩
    · exact .inr ⟨⟨a, _, ha, .inr rfl, hab⟩, ⟨d, _, hd, .inl rfl, .single hcd⟩⟩
    · exact .inr ⟨hstart, ⟨d, w, hd, hw, .tail hwb hcd⟩⟩
    · exact .inr ⟨hstart, ⟨d, _, hd, .inr rfl, .single hcd⟩⟩
    · exact .inr ⟨hstart, ⟨d, _, hd, .inl rfl, .single hcd⟩⟩

/-- Fiber decomposition for a simple non-loop edge `e`: every Stanley-compatible pair on `G \ e`
extends to `1` pair on `G` ordinarily, and to `2` pairs precisely on `stanleyExtra G e k`. -/
private theorem card_stanleyCompatible_eq_del_add_extra [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e)
    (hpar : ¬ EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd) (k : ℕ) :
    (univ.filter (IsStanleyCompatible G (k := k))).card =
      (univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))).card +
        (stanleyExtra G e k).card := by
  classical
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have huv : u ≠ v := hnl
  let Del := univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))
  let Extra := stanleyExtra G e k
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := univ.filter (IsStanleyCompatible G (k := k))) (t := Del)
    (f := fun p => (dropEdgeDir u v p.fst, p.snd)) fun p hp => by
      have hp_sc := (mem_filter.mp hp).2
      have hao := hp_sc.acyclicOrient
      have hdrop_imp {a b : V} (h : dropEdgeDir u v p.fst a b = true) :
          p.fst a b = true ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
        by_cases h1 : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        · exact absurd (by simpa only [dropEdgeDir, h1, ↓reduceIte] using h) Bool.false_ne_true
        · exact ⟨by simpa only [dropEdgeDir, h1, ↓reduceIte] using h, h1⟩
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ⟨⟨fun x => ?_, fun a b h => ?_,
        fun w hw => hao.acyclic w (Relation.TransGen.mono (fun _ _ h => (hdrop_imp h).1) w w hw)⟩,
        fun _ _ h => hp_sc.monotone _ _ (hdrop_imp h).1⟩⟩)
      · have hnot : ¬ (((G.ends x.val).1 = u ∧ (G.ends x.val).2 = v) ∨
            ((G.ends x.val).1 = v ∧ (G.ends x.val).2 = u)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            exact hpar ⟨x, mem_univ x, by simp [deleteEdge, Prod.ext_iff, h1, h2, u, v]⟩
        exact (hao.orient_edge x.val).imp
          (fun h => by simpa only [dropEdgeDir, deleteEdge, hnot, ↓reduceIte] using h)
          (fun h => by
            have hnot' : ¬ (((G.ends x.val).2 = u ∧ (G.ends x.val).1 = v) ∨
                ((G.ends x.val).2 = v ∧ (G.ends x.val).1 = u)) := by tauto
            simpa only [dropEdgeDir, deleteEdge, hnot', ↓reduceIte] using h)
      · obtain ⟨h', h1⟩ := hdrop_imp h
        obtain ⟨x, _, hx⟩ := hao.edge_adj a b h'
        refine ⟨⟨x, ?_⟩, mem_univ _, hx⟩
        rintro rfl
        rcases hx with h2 | h2 <;> exact h1 (by rw [Prod.ext_iff] at h2; tauto)
  rw [hfiber]
  have hfiber_card : ∀ p ∈ Del,
      ((univ.filter (IsStanleyCompatible G (k := k))).filter
        (fun q => (dropEdgeDir u v q.fst, q.snd) = p)).card =
        1 + if p ∈ Extra then 1 else 0 := by
    intro p hp
    have hp_sc : IsStanleyCompatible (deleteEdge G e) p := (mem_filter.mp hp).2
    have hnouv : p.fst u v = false ∧ p.fst v u = false :=
      ⟨Bool.eq_false_iff.mpr fun h => hpar (hp_sc.acyclicOrient.edge_adj u v h),
       Bool.eq_false_iff.mpr fun h =>
         let ⟨f, hf, he⟩ := hp_sc.acyclicOrient.edge_adj v u h; hpar ⟨f, hf, he.symm⟩⟩
    let p_uv := (addDir u v p.fst, p.snd)
    let p_vu := (addDir v u p.fst, p.snd)
    have hdrop_add : dropEdgeDir u v p_uv.fst = p.fst ∧ dropEdgeDir u v p_vu.fst = p.fst := by
      constructor <;> funext a b <;> dsimp only [p_uv, p_vu, dropEdgeDir, addDir] <;>
        split_ifs <;> grind
    have hsub_fiber :
        (univ.filter (IsStanleyCompatible G (k := k))).filter
          (fun q => (dropEdgeDir u v q.fst, q.snd) = p) =
        ({p_uv, p_vu} : Finset _).filter (IsStanleyCompatible G (k := k)) := by
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun ⟨hq, hdrop⟩ => ⟨?_, hq⟩, fun ⟨hq_eq, hq⟩ =>
        ⟨hq, hq_eq.elim (· ▸ Prod.ext hdrop_add.1 rfl) (· ▸ Prod.ext hdrop_add.2 rfl)⟩⟩
      obtain ⟨hD_eq, hc_eq⟩ := Prod.ext_iff.mp hdrop
      have hnb : ¬ (q.fst u v = true ∧ q.fst v u = true) := fun ⟨h1, h2⟩ =>
        hq.acyclicOrient.acyclic u (.tail (.single h1) h2)
      have hrec : ∀ {a₀ b₀ : V}, (a₀ = u ∧ b₀ = v ∨ a₀ = v ∧ b₀ = u) → q.fst a₀ b₀ = true →
          q = (addDir a₀ b₀ p.fst, p.snd) := fun {a₀ b₀} hpair ht =>
        Prod.ext (funext fun a => funext fun b => by
          have hd := congrFun (congrFun hD_eq a) b
          dsimp only [dropEdgeDir, addDir] at hd ⊢
          split_ifs at hd ⊢ <;> grind) hc_eq
      exact (hq.acyclicOrient.orient_edge e).imp
        (hrec (.inl ⟨rfl, rfl⟩)) (hrec (.inr ⟨rfl, rfl⟩))
    have hne_pair : p_uv ≠ p_vu := fun h => by
      have h1 := congrFun (congrFun (Prod.ext_iff.mp h).1 u) v
      simp [p_uv, p_vu, addDir, huv, hnouv.1] at h1
    rw [hsub_fiber, card_filter, sum_pair hne_pair]
    have h1_iff := isStanleyCompatible_addDir_iff G huv (.inl Prod.mk.eta.symm) hp_sc
    have h2_iff := isStanleyCompatible_addDir_iff G huv.symm (.inr Prod.mk.eta.symm) hp_sc
    have hEx_iff : p ∈ Extra ↔
        (¬ Relation.TransGen (fun a b => p.fst a b = true) v u ∧ p.snd u ≤ p.snd v) ∧
        (¬ Relation.TransGen (fun a b => p.fst a b = true) u v ∧ p.snd v ≤ p.snd u) := by
      simp only [Extra, stanleyExtra, mem_filter, mem_univ, true_and, hp_sc, le_antisymm_iff]
      tauto
    have hor : (¬ Relation.TransGen (fun a b => p.fst a b = true) v u ∧ p.snd u ≤ p.snd v) ∨
        (¬ Relation.TransGen (fun a b => p.fst a b = true) u v ∧ p.snd v ≤ p.snd u) := by
      by_cases hvu : Relation.TransGen (fun a b => p.fst a b = true) v u
      · exact .inr ⟨fun h => hp_sc.acyclicOrient.acyclic u (h.trans hvu),
          transGen_le_of_compatible hp_sc.monotone hvu⟩
      · by_cases huv' : Relation.TransGen (fun a b => p.fst a b = true) u v
        · exact .inl ⟨hvu, transGen_le_of_compatible hp_sc.monotone huv'⟩
        · exact (le_total (p.snd u) (p.snd v)).imp (And.intro hvu) (And.intro huv')
    simp only [p_uv, p_vu, h1_iff, h2_iff, hEx_iff]
    split_ifs <;> grind
  rw [Finset.sum_congr rfl hfiber_card, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one, ← Finset.card_filter, Finset.filter_mem_eq_inter]
  dsimp only [Extra, stanleyExtra]
  rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]

/-- Bijection between doubly-extendable pairs `stanleyExtra G e k` on `G \ e` and
Stanley-compatible pairs on `G / e`. -/
private theorem card_stanleyExtra_eq_contract [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) (e : E) (k : ℕ) :
    (stanleyExtra G e k).card =
      (univ.filter (IsStanleyCompatible (contractEdge G e) (k := k))).card := by
  classical
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have heconn_sing := edgeConn_singleton_iff G e
  have hquv : Quotient.mk (connSetoid G {e}) u = Quotient.mk (connSetoid G {e}) v :=
    Quotient.sound ((heconn_sing u v).mpr (.inr (.inl ⟨rfl, rfl⟩)))
  let toQ (p : (V → V → Bool) × (V → Fin k)) (hp : p ∈ stanleyExtra G e k) :
      (Quotient (connSetoid G {e}) → Quotient (connSetoid G {e}) → Bool) ×
      (Quotient (connSetoid G {e}) → Fin k) :=
    (contractOrient G e p.fst,
     Quotient.lift p.snd fun a b hab => by
       rcases (heconn_sing a b).mp hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
         simp [(mem_filter.mp hp).2.1])
  have hco (D : V → V → Bool) (q₁ q₂ : Quotient (connSetoid G {e})) :
      contractOrient G e D q₁ q₂ = true ↔
        ∃ a b : V, Quotient.mk _ a = q₁ ∧ Quotient.mk _ b = q₂ ∧ D a b = true := by
    simp only [contractOrient, decide_eq_true_eq]
  have hDq_acyc (p : (V → V → Bool) × (V → Fin k)) (hp : p ∈ stanleyExtra G e k) :
      ∀ q : Quotient (connSetoid G {e}),
        ¬ Relation.TransGen (fun x y => contractOrient G e p.fst x y = true) q q := by
    intro q hq
    obtain ⟨hDel, _, hno_uv, hno_vu⟩ := mem_filter.mp hp
    have hacyc := (mem_filter.mp hDel).2.acyclicOrient.acyclic
    have hno_pair : ∀ x y : V, (x = u ∨ x = v) → (y = u ∨ y = v) →
        ¬ Relation.TransGen (fun a b => p.fst a b = true) x y := by
      rintro x y (rfl | rfl) (rfl | rfl) <;> first | exact hacyc _ | exact hno_uv | exact hno_vu
    rcases transGen_contractOrient_cases G e p.fst q q hq with
      ⟨a, b, ha, hb, hab⟩ | ⟨⟨a, w₂, ha, hw₂, haw₂⟩, ⟨b, w₁, hb, hw₁, hw₁b⟩⟩ <;>
      rcases (heconn_sing a b).mp (Quotient.exact (ha.trans hb.symm)) with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hacyc a hab
    · exact hno_uv hab
    · exact hno_vu hab
    · exact hno_pair w₁ w₂ hw₁ hw₂ (hw₁b.trans haw₂)
    · exact hno_pair w₁ v hw₁ (.inr rfl) hw₁b
    · exact hno_pair w₁ u hw₁ (.inl rfl) hw₁b
  refine Finset.card_bij toQ ?_ ?_ ?_
  · intro p hp
    have hp_sc := (mem_filter.mp (mem_filter.mp hp).1).2
    have hao := hp_sc.acyclicOrient
    refine mem_filter.mpr ⟨mem_univ _, ⟨⟨fun x => (hao.orient_edge x).imp
        (fun h => (hco _ _ _).mpr ⟨_, _, rfl, rfl, h⟩)
        (fun h => (hco _ _ _).mpr ⟨_, _, rfl, rfl, h⟩),
      fun q₁ q₂ h => ?_, hDq_acyc p hp⟩,
      fun q₁ q₂ h =>
        let ⟨a, b, ha, hb, hab⟩ := (hco _ _ _).mp h
        ha ▸ hb ▸ hp_sc.monotone a b hab⟩⟩
    obtain ⟨a, b, rfl, rfl, hab⟩ := (hco _ _ _).mp h
    obtain ⟨x, _, hx⟩ := hao.edge_adj a b hab
    exact ⟨x, mem_univ x, hx.imp (fun h1 => by simp [contractEdge, show G.ends x.val = _ from h1])
      (fun h2 => by simp [contractEdge, show G.ends x.val = _ from h2])⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hD_eq, hc_eq⟩ := Prod.ext_iff.mp heq
    have himp {q₁ q₂} (hq₁ : q₁ ∈ stanleyExtra G e k) (hq₂ : q₂ ∈ stanleyExtra G e k)
        (hD : contractOrient G e q₁.fst = contractOrient G e q₂.fst) {a b}
        (h1ab : q₁.fst a b = true) : q₂.fst a b = true := by
      have h2 := (mem_filter.mp (mem_filter.mp hq₂).1).2.acyclicOrient
      have hor : q₂.fst a b = true ∨ q₂.fst b a = true := by
        rcases (mem_filter.mp (mem_filter.mp hq₁).1).2.acyclicOrient.edge_adj a b h1ab with
          ⟨x, _, h | h⟩ <;> have hx' := h2.orient_edge x
        · rwa [show (deleteEdge G e).ends x = _ from h] at hx'
        · rw [show (deleteEdge G e).ends x = _ from h] at hx'
          exact hx'.symm
      exact hor.resolve_right fun h2ba => hDq_acyc q₂ hq₂ (Quotient.mk _ a)
        (.tail (.single (hD ▸ (hco _ _ _).mpr ⟨a, b, rfl, rfl, h1ab⟩))
          ((hco _ _ _).mpr ⟨b, a, rfl, rfl, h2ba⟩))
    exact Prod.ext (funext fun a => funext fun b => Bool.eq_iff_iff.mpr
        ⟨himp hp₁ hp₂ hD_eq, himp hp₂ hp₁ hD_eq.symm⟩)
      (funext fun w => congrFun hc_eq (Quotient.mk _ w))
  · rintro ⟨Dq, cq⟩ hq_mem
    have hq_sc := (mem_filter.mp hq_mem).2
    have hao_q := hq_sc.acyclicOrient
    let D0 : V → V → Bool := fun a b =>
      decide (EdgeAdj (deleteEdge G e) univ a b ∧
        Dq (Quotient.mk (connSetoid G {e}) a) (Quotient.mk (connSetoid G {e}) b) = true)
    have hlift {a b} (h : Relation.TransGen (fun x y => D0 x y = true) a b) :
        Relation.TransGen (fun x y => Dq x y = true) (Quotient.mk _ a) (Quotient.mk _ b) :=
      h.lift (Quotient.mk (connSetoid G {e})) fun _ _ h => (of_decide_eq_true h).2
    refine ⟨(D0, fun w => cq (Quotient.mk _ w)), ?_,
      Prod.ext (funext fun q₁ => funext fun q₂ => Bool.eq_iff_iff.mpr ?_)
        (funext fun q => Quotient.inductionOn q fun _ => rfl)⟩
    · simp only [stanleyExtra, mem_filter, mem_univ, true_and]
      exact ⟨⟨⟨fun x => (hao_q.orient_edge x).imp
          (fun h => decide_eq_true ⟨⟨x, mem_univ x, .inl rfl⟩, h⟩)
          (fun h => decide_eq_true ⟨⟨x, mem_univ x, .inr rfl⟩, h⟩),
        fun _ _ h => (of_decide_eq_true h).1, fun w hw => hao_q.acyclic _ (hlift hw)⟩,
        fun _ _ h => hq_sc.monotone _ _ (of_decide_eq_true h).2⟩, congrArg cq hquv,
        fun huv_tr => hao_q.acyclic _ (hquv ▸ hlift huv_tr),
        fun hvu_tr => hao_q.acyclic _ (hquv.symm ▸ hlift hvu_tr)⟩
    · simp only [toQ, hco]
      refine ⟨fun ⟨_, _, ha, hb, hab⟩ => ha ▸ hb ▸ (of_decide_eq_true hab).2, fun hq12 => ?_⟩
      rcases hao_q.edge_adj q₁ q₂ hq12 with ⟨x, _, h1 | h2⟩
      · obtain ⟨hq1, hq2⟩ := Prod.ext_iff.mp h1
        dsimp only [contractEdge] at hq1 hq2
        exact ⟨_, _, hq1, hq2,
          decide_eq_true ⟨⟨x, mem_univ x, .inl rfl⟩, hq1.symm ▸ hq2.symm ▸ hq12⟩⟩
      · obtain ⟨hq2, hq1⟩ := Prod.ext_iff.mp h2
        dsimp only [contractEdge] at hq1 hq2
        exact ⟨_, _, hq1, hq2,
          decide_eq_true ⟨⟨x, mem_univ x, .inr rfl⟩, hq1.symm ▸ hq2.symm ▸ hq12⟩⟩

end StanleyReciprocity

/-- **Stanley's (1973) chromatic reciprocity theorem**: for every `k : ℕ`,
`(-1) ^ |V| * χ_G(-k)` counts weakly compatible pairs `(D, c)` of an acyclic orientation and a
`k`-coloring. -/
theorem stanley_chromatic_reciprocity [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} :
    (-1 : ℤ) ^ Fintype.card V * (chromPoly G).eval (-(k : ℤ)) =
      ((univ.filter (IsStanleyCompatible G (k := k))).card : ℤ) := by
  classical
  suffices ∀ n : ℕ, ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F),
      (-1 : ℤ) ^ Fintype.card W * (chromPoly G).eval (-(k : ℤ)) =
        ((univ.filter (IsStanleyCompatible G (k := k))).card : ℤ) from
    this (Fintype.card E) rfl G
  intro n
  induction n with
  | zero =>
    intro W F _ _ _ _ hcard G
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    have huniv : (univ : Finset (Finset F)) = {∅} := by ext A; simp [eq_empty_of_isEmpty]
    rw [chromPoly, huniv, Finset.sum_singleton, card_empty, compCount_empty, pow_zero, one_mul,
      Polynomial.eval_pow, Polynomial.eval_X, ← mul_pow, neg_mul_neg, one_mul,
      card_stanleyCompatible_of_isEmpty G k]
    norm_cast
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by have := card_subtype_ne e; omega
    by_cases hloop : IsLoop G e
    · rw [chromPoly_of_isLoop G hloop, Polynomial.eval_zero, mul_zero,
        card_stanleyCompatible_of_isLoop G hloop k, Nat.cast_zero]
    · by_cases hpar : EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd
      · rw [chromPoly_of_parallel G hpar, ih hcard' (deleteEdge G e),
          card_stanleyCompatible_of_parallel G hpar k]
      · have hsign : (-1 : ℤ) ^ Fintype.card W =
            -((-1 : ℤ) ^ Fintype.card (Quotient (connSetoid G {e}))) := by
          rw [← card_contractEdge_vertices G hloop, pow_succ]
          ring
        rw [chromPoly_deletion_contraction G hloop, Polynomial.eval_sub, mul_sub,
          ih hcard' (deleteEdge G e), hsign, neg_mul, sub_neg_eq_add,
          ih hcard' (contractEdge G e), card_stanleyCompatible_eq_del_add_extra G hloop hpar k,
          card_stanleyExtra_eq_contract G e k, Nat.cast_add]

/-- Specialization of Stanley's reciprocity theorem at `k = 1`: the number of acyclic orientations
of `G` equals `(-1) ^ |V| * χ_G(-1) = T_G(2, 0)`. -/
theorem card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte
    [Fintype V] [DecidableEq V] [Fintype E] (G : EdgeGraph V E) :
    ((univ.filter (IsAcyclicOrient G)).card : ℤ) =
      (-1 : ℤ) ^ Fintype.card V * (chromPoly G).eval (-1) ∧
    ((univ.filter (IsAcyclicOrient G)).card : ℤ) = MvPolynomial.eval ![2, 0] (tuttePoly G) := by
  classical
  have hcard : (univ.filter (IsAcyclicOrient G)).card =
      (univ.filter (IsStanleyCompatible G (k := 1))).card :=
    Finset.card_bij (fun D _ => (D, fun _ => (0 : Fin 1)))
      (fun _ hD => mem_filter.mpr ⟨mem_univ _, ⟨(mem_filter.mp hD).2, fun _ _ _ => le_rfl⟩⟩)
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).1)
      (fun ⟨D, _⟩ hp => ⟨D, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.acyclicOrient⟩,
        Prod.ext rfl (funext fun _ => Subsingleton.elim _ _)⟩)
  have hAO_chi : ((univ.filter (IsAcyclicOrient G)).card : ℤ) =
      (-1 : ℤ) ^ Fintype.card V * (chromPoly G).eval (-1) := by
    rw [hcard]
    simpa using (stanley_chromatic_reciprocity G (k := 1)).symm
  refine ⟨hAO_chi, ?_⟩
  rw [hAO_chi, (eval_chromPoly_nat_and_tutte G 0 (-1)).2]
  have hexp : Fintype.card V + edgeRank G univ + compCount G univ = 2 * Fintype.card V := by
    have := compCount_le_card G univ
    unfold edgeRank
    omega
  rw [show (1 : ℤ) - (-1) = 2 by decide, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
    hexp, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, one_mul]

end Cslib.Combinatorics.TuttePolynomial
