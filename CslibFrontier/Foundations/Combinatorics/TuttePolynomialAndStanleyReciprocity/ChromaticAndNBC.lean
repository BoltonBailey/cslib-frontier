/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.TuttePoly
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Chromatic polynomial and Whitney's no-broken-circuit theorem

Defines the chromatic polynomial `chromPoly G : Polynomial ℤ` of a finite edge-indexed multigraph
and proves its combinatorial evaluation, Tutte specialization, and Whitney no-broken-circuit
expansion:

* `eval_chromPoly_nat_and_tutte`: for every `k : ℕ`, `(chromPoly G).eval k` counts proper
  `k`-colorings of `G`, and for every `z : ℤ`,
  `(chromPoly G).eval z = (-1) ^ r(G) * z ^ c(G) * T_G(1 - z, 0)`.
* **Whitney's (1932) no-broken-circuit theorem** (`chromPoly_eq_sum_nbcCount`): for any linear
  order on `E`,
  `chromPoly G = ∑ j ∈ range (edgeRank G univ + 1), (-1) ^ j * nbcCount G j * X ^ (|V| - j)`,
  proved via the Blass–Sagan (1997) largest-`min'` sign-reversing involution on broken circuits.

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.chromPoly`: chromatic polynomial
  `∑ A : Finset E, (-1) ^ |A| * X ^ compCount G A`.
* `Cslib.Combinatorics.TuttePolynomial.IsProperEdgeColoring`: proper vertex `k`-coloring.
* `Cslib.Combinatorics.TuttePolynomial.IsCircuit`: minimal dependent edge subset (`Prop`-valued
  structure).
* `Cslib.Combinatorics.TuttePolynomial.IsNBC`, `nbcCount`: no-broken-circuit subsets and their
  cardinality counts.

## Main results

* `Cslib.Combinatorics.TuttePolynomial.eval_chromPoly_nat_and_tutte`: proper coloring count and
  Tutte specialization of `chromPoly`.
* `Cslib.Combinatorics.TuttePolynomial.chromPoly_eq_sum_nbcCount`: Whitney's no-broken-circuit
  theorem.

## Implementation notes

* `IsCircuit` is represented as a `Prop`-valued structure with named fields `not_forest` and
  `erase_forest`.
* The Blass–Sagan involution toggles the maximum minimum element among all circuits whose broken
  circuit is contained in a non-NBC subset `A`, preserving `compCount G A` while flipping
  `(-1) ^ A.card`.
* No `Real` or `Complex` imports are used (`assert_not_exists Real`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* H. Whitney (1932); A. Blass and B. E. Sagan (1997)
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u

variable {V E : Type u}

/-- Chromatic polynomial `χ_G(X) = ∑ A, (-1) ^ |A| * X ^ compCount G A`. -/
@[expose] noncomputable def chromPoly [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) : Polynomial ℤ :=
  ∑ A : Finset E, (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A

/-- A vertex `k`-coloring is proper when no edge connects identically colored endpoints. -/
@[expose] def IsProperEdgeColoring (G : EdgeGraph V E) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ e : E, c (G.ends e).fst ≠ c (G.ends e).snd

instance instDecidableIsProperEdgeColoring [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (c : V → Fin k) : Decidable (IsProperEdgeColoring G c) :=
  Fintype.decidableForallFintype

section ChromaticEval

/-- An edgeless multigraph has chromatic polynomial `X ^ |V|`. -/
theorem chromPoly_of_isEmpty [Fintype V] [DecidableEq V] [Fintype E]
    [IsEmpty E] (G : EdgeGraph V E) :
    chromPoly G = Polynomial.X ^ Fintype.card V := by
  classical
  let : Unique (Finset E) := ⟨⟨∅⟩, eq_empty_of_isEmpty⟩
  rw [chromPoly, Fintype.sum_unique]
  change (-1 : Polynomial ℤ) ^ (∅ : Finset E).card * Polynomial.X ^ compCount G ∅ = _
  simp

private theorem card_constant_colorings_eq_pow_compCount [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) (k : ℕ) :
    ((univ.filter fun c : V → Fin k => ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd).card : ℤ) =
      (k : ℤ) ^ compCount G A := by
  have hconst_conn (c : V → Fin k)
      (hc : ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd) :
      ∀ u v : V, EdgeConn G A u v → c u = c v :=
    Relation.eqvGen_le (r := EdgeAdj G A) (r' := fun a b => c a = c b) (by
      rintro a b ⟨e, he, h1 | h2⟩
      · simp only [Prod.ext_iff] at h1
        exact h1.1 ▸ h1.2 ▸ hc e he
      · simp only [Prod.ext_iff] at h2
        exact (h2.1 ▸ h2.2 ▸ hc e he).symm)
  let eqv : {c : V → Fin k // ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd} ≃
      (Quotient (connSetoid G A) → Fin k) :=
    { toFun := fun s => Quotient.lift s.val (hconst_conn s.val s.property)
      invFun := fun f => ⟨fun v => f (Quotient.mk _ v), fun e he =>
        congrArg f (Quotient.sound (edgeConn_of_mem he))⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
      right_inv := fun _ => funext fun q => Quotient.inductionOn q fun _ => rfl }
  have hc : (univ.filter fun c : V → Fin k =>
        ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd).card = k ^ compCount G A := by
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fin]
    rfl
  exact_mod_cast hc

/-- Evaluation of `chromPoly G` at natural `k` counts proper `k`-colorings, and at every `z : ℤ`
equals `(-1) ^ r(G) * z ^ c(G) * T_G(1 - z, 0)`. -/
theorem eval_chromPoly_nat_and_tutte [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (k : ℕ) (z : ℤ) :
    (chromPoly G).eval (k : ℤ) = ((univ.filter (IsProperEdgeColoring G (k := k))).card : ℤ) ∧
      (chromPoly G).eval z = (-1 : ℤ) ^ edgeRank G univ * z ^ compCount G univ *
        MvPolynomial.eval ![1 - z, 0] (tuttePoly G) := by
  constructor
  · have hprod_ind (c : V → Fin k) :
        (if IsProperEdgeColoring G c then (1 : ℤ) else 0) =
          ∏ e : E, ((1 : ℤ) + if c (G.ends e).fst = c (G.ends e).snd then -1 else 0) := by
      have hterm : ∀ e : E,
          ((1 : ℤ) + if c (G.ends e).fst = c (G.ends e).snd then -1 else 0) =
            if c (G.ends e).fst ≠ c (G.ends e).snd then 1 else 0 := fun e => by
        split_ifs <;> simp_all
      simp_rw [hterm]
      rw [Finset.prod_boole]
      simp [IsProperEdgeColoring]
    calc (chromPoly G).eval (k : ℤ)
        = ∑ A : Finset E, (-1 : ℤ) ^ A.card * (k : ℤ) ^ compCount G A := by
            rw [chromPoly, ← Polynomial.coe_evalRingHom, map_sum]
            refine Finset.sum_congr rfl fun A _ => by simp
      _ = ∑ A : Finset E, ∑ c : V → Fin k,
            ∏ e ∈ A, (if c (G.ends e).fst = c (G.ends e).snd then (-1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [← card_constant_colorings_eq_pow_compCount G A k, Finset.card_filter, Nat.cast_sum,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            split_ifs with hc
            · rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℤ)) fun e he => by simp [hc e he]]
              simp
            · push Not at hc
              obtain ⟨e, heA, hne⟩ := hc
              simpa using (Finset.prod_eq_zero heA (by simp [hne])).symm
      _ = ∑ c : V → Fin k, ∑ A : Finset E,
            ∏ e ∈ A, (if c (G.ends e).fst = c (G.ends e).snd then (-1 : ℤ) else 0) :=
            Finset.sum_comm
      _ = ∑ c : V → Fin k,
            ∏ e : E, ((1 : ℤ) + if c (G.ends e).fst = c (G.ends e).snd then -1 else 0) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            classical
            simp_rw [add_comm (1 : ℤ)]
            rw [Finset.prod_add, Finset.powerset_univ]
            refine Finset.sum_congr rfl fun A _ => by simp
      _ = ((univ.filter (IsProperEdgeColoring G (k := k))).card : ℤ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun c _ => by
              rw [← hprod_ind c]
              split_ifs <;> simp
  · rw [chromPoly, tuttePoly, ← Polynomial.coe_evalRingHom, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_X, map_mul, map_pow, map_sub, MvPolynomial.eval_X, map_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub]
    rw [show (1 : ℤ) - z - 1 = (-1 : ℤ) * z by ring, mul_pow]
    have hcomp_eq : compCount G univ + (edgeRank G univ - edgeRank G A) = compCount G A := by grind
    have hsign_eq :
        (-1 : ℤ) ^ edgeRank G univ * (-1 : ℤ) ^ (edgeRank G univ - edgeRank G A) *
          (-1 : ℤ) ^ edgeNullity G A = (-1 : ℤ) ^ A.card := by
      rw [← pow_add, ← pow_add,
        show edgeRank G univ + (edgeRank G univ - edgeRank G A) + edgeNullity G A =
          2 * (edgeRank G univ - edgeRank G A) + A.card by grind,
        pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, one_mul]
    rw [← hcomp_eq, pow_add, ← hsign_eq]
    ring

end ChromaticEval

/-! ### Graphic Circuits and Whitney's No-Broken-Circuit Theorem -/

/-- A graphic circuit is a minimal dependent edge subset. -/
structure IsCircuit [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (C : Finset E) : Prop where
  /-- The edge subset is dependent (not an acyclic forest). -/
  not_forest : ¬ IsEdgeForest G C
  /-- Removing any edge from `C` leaves an acyclic forest. -/
  erase_forest : ∀ e ∈ C, IsEdgeForest G (C.erase e)

/-- An edge subset `A` contains no broken circuit with respect to a linear order on `E`. -/
@[expose] def IsNBC [Fintype V] [DecidableEq V] [LinearOrder E]
    (G : EdgeGraph V E) (A : Finset E) : Prop :=
  ∀ C : Finset E, IsCircuit G C → ∀ hC : C.Nonempty, ¬ (C.erase (C.min' hC) ⊆ A)

instance instDecidableIsNBC [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (A : Finset E) : Decidable (IsNBC G A) := by
  letI : ∀ C : Finset E, Decidable (IsCircuit G C) := fun C =>
    decidable_of_iff (¬ IsEdgeForest G C ∧ ∀ e ∈ C, IsEdgeForest G (C.erase e))
      ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  exact Fintype.decidableForallFintype

/-- Number of no-broken-circuit subsets of `G` of exact cardinality `j`. -/
@[expose] def nbcCount [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (j : ℕ) : ℕ :=
  (univ.filter fun A : Finset E => IsNBC G A ∧ A.card = j).card

section WhitneyNBC

variable [Fintype V] [DecidableEq V]

private theorem edgeConn_of_isCircuit_erase [DecidableEq E]
    {G : EdgeGraph V E} {C : Finset E} (hC : IsCircuit G C) {e : E} (he : e ∈ C) :
    EdgeConn G (C.erase e) (G.ends e).fst (G.ends e).snd := by
  by_contra hnot
  have h1 := edgeRank_insert G (C.erase e) e
  rw [insert_erase he] at h1
  have hfor := hC.erase_forest e he
  have hcard := card_erase_add_one he
  exact hC.not_forest (by grind)

private theorem isEdgeForest_of_isNBC [LinearOrder E]
    {G : EdgeGraph V E} {A : Finset E} (hA : IsNBC G A) : IsEdgeForest G A := by
  by_contra hnot
  obtain ⟨C, hC_mem, hC_min⟩ :=
    Finset.exists_min_image (A.powerset.filter fun C => ¬ IsEdgeForest G C) Finset.card
      ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hnot⟩⟩
  obtain ⟨hCA_pow, hC_not⟩ := mem_filter.mp hC_mem
  have hCA : C ⊆ A := mem_powerset.mp hCA_pow
  have hC_ne : C.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hC_not (by grind)
  have hcirc : IsCircuit G C := ⟨hC_not, fun e he => by
    by_contra hnot_er
    have hle := hC_min (C.erase e) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset e C).trans hCA), hnot_er⟩)
    have hlt := card_erase_lt_of_mem he
    omega⟩
  exact hA C hcirc hC_ne ((erase_subset _ C).trans hCA)

/-- Toggle membership of an element `e` in a finite set `A`. -/
private def toggleEdge [DecidableEq E] (e : E) (A : Finset E) : Finset E :=
  if e ∈ A then A.erase e else insert e A

private theorem toggleEdge_involutive [DecidableEq E]
    (e : E) (A : Finset E) : toggleEdge e (toggleEdge e A) = A := by
  rw [toggleEdge, toggleEdge]
  split_ifs with h1 h2 h3
  · exact absurd h2 (notMem_erase e A)
  · exact insert_erase h1
  · exact erase_insert h1
  · exact absurd (mem_insert_self e A) h3

private theorem toggleEdge_ne [DecidableEq E] (e : E) (A : Finset E) :
    toggleEdge e A ≠ A := by
  intro h
  have hmem := Finset.ext_iff.mp h e
  rw [toggleEdge] at hmem
  split_ifs at hmem with hin
  · exact (notMem_erase e A) (hmem.mpr hin)
  · exact hin (hmem.mp (mem_insert_self e A))

private theorem subset_toggleEdge_iff [DecidableEq E] (e : E) (A S : Finset E) (heS : e ∉ S) :
    S ⊆ toggleEdge e A ↔ S ⊆ A := by
  rw [toggleEdge]
  split_ifs with h1
  · exact ⟨fun h => h.trans (erase_subset e A),
      fun h x hx => mem_erase.mpr ⟨fun hxe => heS (hxe ▸ hx), h hx⟩⟩
  · exact ⟨fun h x hx => (mem_insert.mp (h hx)).resolve_left (fun hxe => heS (hxe ▸ hx)),
      fun h => h.trans (subset_insert e A)⟩

/-- **Whitney's (1932) no-broken-circuit theorem**: the coefficients of `chromPoly G` count
no-broken-circuit subsets of each cardinality `j ≤ edgeRank G univ`. -/
theorem chromPoly_eq_sum_nbcCount [Fintype E] [LinearOrder E] (G : EdgeGraph V E) :
    chromPoly G = ∑ j ∈ range (edgeRank G univ + 1),
      (-1 : Polynomial ℤ) ^ j * Polynomial.C (nbcCount G j : ℤ) *
        Polynomial.X ^ (Fintype.card V - j) := by
  classical
  rw [chromPoly, ← Finset.sum_filter_add_sum_filter_not univ (IsNBC G)]
  let isBCMin (A : Finset E) (e : E) : Prop :=
    ∃ C : Finset E, IsCircuit G C ∧ ∃ hC : C.Nonempty, C.min' hC = e ∧ C.erase e ⊆ A
  let bcMins (A : Finset E) : Finset E := univ.filter (isBCMin A)
  have hbc_ne (A : Finset E) : ¬ IsNBC G A ↔ (bcMins A).Nonempty := by
    rw [IsNBC]
    push Not
    exact ⟨fun ⟨C, hcirc, hC, hsub⟩ =>
        ⟨C.min' hC, mem_filter.mpr ⟨mem_univ _, C, hcirc, hC, rfl, hsub⟩⟩,
      fun ⟨_, he⟩ => by
        rcases (mem_filter.mp he).2 with ⟨C, hcirc, hC, rfl, hsub⟩
        exact ⟨C, hcirc, hC, hsub⟩⟩
  let τ (A : Finset E) : Finset E :=
    if h : (bcMins A).Nonempty then toggleEdge ((bcMins A).max' h) A else A
  have hτ (A : Finset E) (hA : ¬ IsNBC G A) :
      ¬ IsNBC G (τ A) ∧ τ (τ A) = A ∧ τ A ≠ A ∧
        (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A +
          (-1 : Polynomial ℤ) ^ (τ A).card * Polynomial.X ^ compCount G (τ A) = 0 := by
    have hne : (bcMins A).Nonempty := (hbc_ne A).mp hA
    let e₀ := (bcMins A).max' hne
    have hτA : τ A = toggleEdge e₀ A := by simp only [τ, hne, ↓reduceDIte, e₀]
    obtain ⟨C₀, hC₀_circ, hC₀_ne, hC₀_min, hC₀_sub⟩ := (mem_filter.mp (max'_mem _ hne)).right
    have he₀_in_τ : e₀ ∈ bcMins (τ A) :=
      mem_filter.mpr ⟨mem_univ _, C₀, hC₀_circ, hC₀_ne, hC₀_min,
        hτA ▸ (subset_toggleEdge_iff e₀ A (C₀.erase e₀) (notMem_erase e₀ C₀)).mpr hC₀_sub⟩
    have hne' : (bcMins (τ A)).Nonempty := ⟨e₀, he₀_in_τ⟩
    have hmax' : (bcMins (τ A)).max' hne' = e₀ := by
      refine le_antisymm (max'_le _ _ _ fun e₁ he₁ => by_contra fun hgt => ?_)
        (le_max' (bcMins (τ A)) e₀ he₀_in_τ)
      have hlt : e₀ < e₁ := lt_of_not_ge hgt
      obtain ⟨C₁, hC₁_circ, hC₁_ne, hC₁_min, hC₁_sub⟩ := (mem_filter.mp he₁).right
      have he₀_not_C₁ : e₀ ∉ C₁.erase e₁ := fun hm =>
        not_lt_of_ge (hC₁_min ▸ min'_le C₁ e₀ (mem_of_mem_erase hm)) hlt
      rw [hτA, subset_toggleEdge_iff e₀ A (C₁.erase e₁) he₀_not_C₁] at hC₁_sub
      exact not_lt_of_ge (le_max' (bcMins A) e₁
        (mem_filter.mpr ⟨mem_univ _, C₁, hC₁_circ, hC₁_ne, hC₁_min, hC₁_sub⟩)) hlt
    have hconn_e₀ := edgeConn_of_isCircuit_erase hC₀_circ (hC₀_min ▸ min'_mem C₀ hC₀_ne)
    have hcomp : compCount G (τ A) = compCount G A := by
      rw [hτA, toggleEdge]
      split_ifs with hin
      · have hc := edgeConn_mono (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, hC₀_sub hx⟩)
          hconn_e₀
        have hins := compCount_insert_of_conn G (A.erase e₀) e₀ hc
        rw [insert_erase hin] at hins
        exact hins.symm
      · exact compCount_insert_of_conn G A e₀ (edgeConn_mono hC₀_sub hconn_e₀)
    have hsign : (-1 : Polynomial ℤ) ^ (τ A).card = -((-1 : Polynomial ℤ) ^ A.card) := by
      rw [hτA, toggleEdge]
      split_ifs with hin
      · rw [← card_erase_add_one hin, pow_succ]
        ring
      · rw [card_insert_of_notMem hin, pow_succ]
        ring
    have hinv : τ (τ A) = A := by
      have hstep : τ (τ A) = toggleEdge ((bcMins (τ A)).max' hne') (τ A) :=
        dite_eq_left_of_eq_true (eq_true hne')
      rw [hstep, hmax', hτA, toggleEdge_involutive]
    refine ⟨(hbc_ne (τ A)).mpr hne', hinv, hτA ▸ toggleEdge_ne e₀ A, ?_⟩
    rw [hcomp, hsign]
    ring
  have hnon_nbc_zero :
      ∑ A ∈ univ.filter (fun A : Finset E => ¬ IsNBC G A),
        (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A = 0 :=
    Finset.sum_involution (fun A _ => τ A)
      (fun A hA => (hτ A (mem_filter.mp hA).2).2.2.2)
      (fun A hA _ => (hτ A (mem_filter.mp hA).2).2.2.1)
      (fun A hA => mem_filter.mpr ⟨mem_univ _, (hτ A (mem_filter.mp hA).2).1⟩)
      (fun A hA => (hτ A (mem_filter.mp hA).2).2.1)
  rw [hnon_nbc_zero, add_zero]
  have hmaps : ∀ A ∈ univ.filter (IsNBC G), A.card ∈ range (edgeRank G univ + 1) := by
    intro A hA
    have := isEdgeForest_of_isNBC (mem_filter.mp hA).right
    rw [mem_range]
    grind
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [filter_filter]
  have hterm : ∀ A ∈ univ.filter (fun A : Finset E => IsNBC G A ∧ A.card = j),
      (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A =
        (-1 : Polynomial ℤ) ^ j * Polynomial.X ^ (Fintype.card V - j) := by
    intro A hA
    obtain ⟨hnbc, hcard⟩ := (mem_filter.mp hA).right
    have hfor : edgeRank G A = A.card := isEdgeForest_of_isNBC hnbc
    have hle := compCount_le_card G A
    rw [edgeRank] at hfor
    rw [hcard, show compCount G A = Fintype.card V - j by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, nbcCount, map_natCast]
  ring

end WhitneyNBC

end Cslib.Combinatorics.TuttePolynomial
