/-
Copyright (c) 2026 Samuel Schlesinger, Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TSP.Christofides
public import CslibFrontier.Computability.Complexity.Problems.TSP.Approximation
import CslibFrontier.Computability.Complexity.Problems.Matching.Blossom
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Christofides' polynomial-time 3/2-approximation for metric `TSP`

This module wraps Christofides' `3/2`-approximation algorithm
(`Cslib.Algorithms.Lean.TSP.christofides`, using Kruskal's minimum spanning tree, Edmonds'
polynomial-time weighted blossom matching `edmondsMinPerfectMatchingOn`, Hierholzer's Euler
circuit `eulerCircuit`, and shortcutting `List.dedup`) on the distance-matrix representation of
`Cslib.Complexity.TSP`, and certifies that it is computable in polynomial time on a multi-tape
Turing machine ([Christofides1976]; [WilliamsonShmoys2011], Section 2.4, Theorem 2.13).

## Model

The cities, distances, tour lengths and the metric condition are those of `Cslib.Complexity.TSP`
and of the 2-approximation `Cslib.Complexity.TSP.approxTour`: the cities are the row indices
`0, …, D.length - 1`, `TSP.tourLength D p` is the length of the closed tour `p`, and
`TSP.IsMetric D` asks for symmetric distances satisfying the triangle inequality for all triples of
cities. Diagonal entries need not be zero. Distance matrices use `encDistMatrix` and
tours use `encList encNat`.

## Main definitions

* `Cslib.Complexity.TSP.christofidesTour`: Christofides' `3/2`-approximation tour of the cities.

## Main results

* `christofidesTour_perm`: the tour visits every city exactly once.
* `two_mul_tourLength_christofidesTour_le_three_mul`: on metric matrices, twice the length of
  `christofidesTour D` is at most three times the length of any tour, in particular an optimal one.
* `two_mul_tourLength_christofidesTour_le_three_mul_of_mem`: if `x ∈ TSP` with `x.dist` metric,
  twice the length of `christofidesTour x.dist` is at most `3 * x.bound`.
* `computableInPolyTime_christofidesTour`: `christofidesTour` is computable in polynomial time on
  binary distance matrices.

## References

* [N. Christofides, *Worst-case analysis of a new heuristic for the travelling salesman
  problem*][Christofides1976]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation
  Algorithms*][WilliamsonShmoys2011], Section 2.4, Theorem 2.13.
* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [C. Hierholzer, *Ueber die Möglichkeit, einen Linienzug ohne Wiederholung und ohne Unterbrechung
  zu umfahren*][Hierholzer1873]
-/

public section

namespace Cslib.Complexity.TSP

open Cslib.Algorithms.Lean.TSP

/-- **Christofides' tour** of the cities of `D` ([Christofides1976]; [WilliamsonShmoys2011],
Theorem 2.13): shortcuts Hierholzer's Euler circuit of Kruskal's minimum spanning tree together
with a minimum-weight perfect matching on its odd-degree vertices computed by Edmonds' weighted
blossom algorithm (`edmondsMinPerfectMatchingOn`). -/
@[expose] def christofidesTour (D : List (List ℕ)) : List ℕ :=
  (christofides (finDist D)).map Fin.val

/-- **Feasibility.** `christofidesTour D` visits every city exactly once. -/
theorem christofidesTour_perm (D : List (List ℕ)) :
    (christofidesTour D).Perm (List.range D.length) := by
  rw [christofidesTour, ← List.map_coe_finRange_eq_range]
  exact (christofides_perm _).map Fin.val

/-- **Christofides' `3/2`-approximation for metric TSP** ([Christofides1976];
[WilliamsonShmoys2011], Theorem 2.13): on a metric matrix, twice the length of
`christofidesTour D` is at most three times the length of any tour, in particular an optimal one. -/
theorem two_mul_tourLength_christofidesTour_le_three_mul {D : List (List ℕ)}
    (hD : IsMetric D) {p : List ℕ} (hp : p.Perm (List.range D.length)) :
    2 * tourLength D (christofidesTour D) ≤ 3 * tourLength D p := by
  obtain ⟨q, rfl, hq, hcov⟩ := exists_map_val_eq_of_perm_range hp
  rw [christofidesTour, tourLength_map_val, tourLength_map_val]
  exact two_mul_cycleCost_christofides_le_three_mul
    (fun x y => hD.symm x x.isLt y y.isLt)
    (fun x y z => hD.triangle x x.isLt y y.isLt z z.isLt) hq hcov

/-- **Christofides' `3/2`-approximation against the `TSP` decision problem**: if a metric instance
`x` belongs to `TSP`, twice the length of `christofidesTour x.dist` is at most `3 * x.bound`. -/
theorem two_mul_tourLength_christofidesTour_le_three_mul_of_mem {x : TSPInstance}
    (hx : IsMetric x.dist) (h : x ∈ TSP) :
    2 * tourLength x.dist (christofidesTour x.dist) ≤ 3 * x.bound := by
  obtain ⟨p, hp, hb⟩ := h
  exact (two_mul_tourLength_christofidesTour_le_three_mul hx hp).trans
    (Nat.mul_le_mul_left 3 hb)

/-! ### Polynomial-time computability of Hierholzer's algorithm and `christofidesTour` -/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Algorithms.Lean.Euler
  Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.Matching Cslib.Complexity.Matching

private abbrev encEdgeU : (ℕ × ℕ) ↪ List Bool := encProd encUnary encUnary

/-! #### Polynomial-time `Euler.splice` -/

private theorem splice_eq_takeWhile (x : ℕ) (c w : List ℕ) :
    splice x c w =
      w.takeWhile (· != x) ++ if x ∈ w then c ++ (w.dropWhile (· != x)).tail else [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a = x
    · subst h
      simp [splice]
    · have hne : (a != x) = true := bne_iff_ne.mpr h
      simp [splice, h, Ne.symm h, hne, ih]

@[local fun_prop]
private theorem computableInPolyTime_splice_unary {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → ℕ} {c w : γ → List ℕ}
    (hx : ComputableInPolyTime x encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList encUnary))
    (hw : ComputableInPolyTime w encIn (encList encUnary)) :
    ComputableInPolyTime (fun g => splice (x g) (c g) (w g)) encIn (encList encUnary) := by
  have heq : (fun g => splice (x g) (c g) (w g)) = fun g =>
      (w g).takeWhile (· != x g) ++
        if x g ∈ w g then c g ++ ((w g).dropWhile (· != x g)).tail else [] :=
    funext fun g => splice_eq_takeWhile (x g) (c g) (w g)
  rw [heq]
  polytime

/-! #### Polynomial-time `Euler.walkFrom` and `Euler.eulerLoop` -/

/-- State of the iterative Hierholzer walk step: reversed prefix, remaining edges, and current
vertex. -/
private structure WalkState where
  /-- Reversed list of vertices visited before `curr`. -/
  acc : List ℕ
  /-- Remaining unused multigraph edges. -/
  rem : List (ℕ × ℕ)
  /-- Current vertex. -/
  curr : ℕ

/-- Framed unary walk-state encoding (`acc`, `rem`, `curr`). -/
private enc_structure encWalkState : WalkState where
  acc : (encList encUnary), rem : (encList encEdgeU), curr : encUnary

private def flatWalkStep (s : WalkState) : WalkState :=
  match s.rem.find? (touches s.curr) with
  | none => s
  | some e => ⟨s.curr :: s.acc, s.rem.erase e, other s.curr e⟩

private theorem iterate_flatWalkStep_eq :
    ∀ (fuel : ℕ) (acc : List ℕ) (H : List (ℕ × ℕ)) (u : ℕ),
      let r := flatWalkStep^[fuel] ⟨acc, H, u⟩
      r.acc.reverse ++ [r.curr] = acc.reverse ++ (walkFrom fuel H u).1 ∧
        r.rem = (walkFrom fuel H u).2
  | 0, acc, H, u => by simp [walkFrom]
  | fuel + 1, acc, H, u => by
    rw [Function.iterate_succ_apply, flatWalkStep, walkFrom]
    cases hf : H.find? (touches u) with
    | none =>
      have hfix : flatWalkStep ⟨acc, H, u⟩ = ⟨acc, H, u⟩ := by simp [flatWalkStep, hf]
      rw [Function.iterate_fixed hfix]
      simp
    | some e =>
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
        iterate_flatWalkStep_eq fuel (u :: acc) (H.erase e) (other u e)

private theorem length_flatWalkStep_le (s : WalkState) :
    (encWalkState (flatWalkStep s)).length ≤ (encWalkState s).length := by
  rcases s with ⟨acc, H, u⟩
  unfold flatWalkStep
  cases hf : H.find? (touches u) with
  | none => exact le_rfl
  | some e =>
    have heH : e ∈ H := List.mem_of_find?_eq_some hf
    have ht : touches u e = true := List.find?_some hf
    have herase := length_encList_erase_of_mem encEdgeU heH
    simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at ht
    simp only [other]
    rcases eq_or_ne u e.1 with rfl | hne
    · simp only [↓reduceIte]
      enc_len [encWalkState_apply, encEdgeU, herase]
    · have hu2 : u = e.2 := ht.resolve_left hne
      subst hu2
      simp only [hne, ↓reduceIte]
      enc_len [encWalkState_apply, encEdgeU, herase]

@[local fun_prop]
private theorem computableInPolyTime_flatWalkStep :
    ComputableInPolyTime flatWalkStep encWalkState encWalkState := by
  have heq : flatWalkStep = fun s =>
      (s.rem.find? (touches s.curr)).elim s
        (fun e => ⟨s.curr :: s.acc, s.rem.erase e, other s.curr e⟩) := by
    funext ⟨acc, H, u⟩
    unfold flatWalkStep
    cases H.find? (touches u) <;> rfl
  rw [heq]
  polytime [touches, other]

@[local fun_prop]
private theorem computableInPolyTime_walkFrom_unary {γ : Type} {encIn : γ ↪ List Bool}
    {H : γ → List (ℕ × ℕ)} {u : γ → ℕ}
    (hH : ComputableInPolyTime H encIn (encList encEdgeU))
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun g => walkFrom (H g).length (H g) (u g))
      encIn (encProd (encList encUnary) (encList encEdgeU)) := by
  have hbase : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => walkFrom p.1.length p.1 p.2)
      (encProd (encList encEdgeU) encUnary)
      (encProd (encList encUnary) (encList encEdgeU)) := by
    have hiter : ComputableInPolyTime
        (fun p : List (ℕ × ℕ) × ℕ => flatWalkStep^[p.1.length] ⟨[], p.1, p.2⟩)
        (encProd (encList encEdgeU) encUnary) encWalkState := by
      refine iterateWith_of_bounded_growth (encPar := encBool) (par := fun _ => false)
        (step := fun _ s => flatWalkStep s) (by polytime) (by polytime) (by polytime)
        (by polytime) (growth := fun _ => 0) (by growth_poly) fun _ s => ?_
      simpa only [Nat.add_zero] using length_flatWalkStep_le s
    have heq : (fun p : List (ℕ × ℕ) × ℕ => walkFrom p.1.length p.1 p.2) = fun p =>
        let r := flatWalkStep^[p.1.length] ⟨[], p.1, p.2⟩
        (r.acc.reverse ++ [r.curr], r.rem) := by
      funext ⟨H, u⟩
      have h := iterate_flatWalkStep_eq H.length [] H u
      exact Prod.ext (by simpa using h.1.symm) h.2.symm
    rw [heq]
    polytime
  exact hbase.comp (pair hH hu)

private theorem walkFrom_head_cons :
    ∀ (fuel : ℕ) (H : List (ℕ × ℕ)) (u : ℕ),
      (walkFrom fuel H u).1 = u :: (walkFrom fuel H u).1.tail
  | 0, _, _ => rfl
  | fuel + 1, H, u => by
    unfold walkFrom
    cases H.find? (touches u) <;> rfl

private theorem length_walkFrom_tail_add_le :
    ∀ (fuel : ℕ) (H : List (ℕ × ℕ)) (u : ℕ),
      (encList encUnary (walkFrom fuel H u).1.tail).length +
        2 * (encList encEdgeU (walkFrom fuel H u).2).length ≤
      2 * (encList encEdgeU H).length
  | 0, H, u => by simp [walkFrom]
  | fuel + 1, H, u => by
    simp only [walkFrom]
    cases hf : H.find? (touches u) with
    | none => simp
    | some e =>
      have heH : e ∈ H := List.mem_of_find?_eq_some hf
      have ht : touches u e = true := List.find?_some hf
      have herase := length_encList_erase_of_mem encEdgeU heH
      have hih := length_walkFrom_tail_add_le fuel (H.erase e) (other u e)
      have hhd := walkFrom_head_cons fuel (H.erase e) (other u e)
      simp only [List.tail_cons]
      rw [hhd]
      simp only [encList_cons, List.length_append]
      simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at ht
      simp only [other] at hih ⊢
      rcases eq_or_ne u e.1 with rfl | hne
      · simp only [↓reduceIte] at hih ⊢
        enc_len [encEdgeU, herase] at hih ⊢
      · have hu2 : u = e.2 := ht.resolve_left hne
        subst hu2
        simp only [hne, ↓reduceIte] at hih ⊢
        enc_len [encEdgeU, herase] at hih ⊢

private def flatEulerStep (s : List (ℕ × ℕ) × List ℕ) : List (ℕ × ℕ) × List ℕ :=
  match s.2.find? (fun x => s.1.any (touches x)) with
  | none => s
  | some x =>
    let r := walkFrom s.1.length s.1 x
    (r.2, splice x r.1 s.2)

private theorem iterate_flatEulerStep_eq :
    ∀ (fuel : ℕ) (w : List ℕ) (R : List (ℕ × ℕ)),
      (flatEulerStep^[fuel] (R, w)).2 = eulerLoop fuel w R
  | 0, w, R => rfl
  | fuel + 1, w, R => by
    rw [Function.iterate_succ_apply, flatEulerStep, eulerLoop]
    cases hf : w.find? (fun x => R.any (touches x)) with
    | none =>
      have hfix : flatEulerStep (R, w) = (R, w) := by simp [flatEulerStep, hf]
      rw [Function.iterate_fixed hfix]
    | some x =>
      exact iterate_flatEulerStep_eq fuel _ _

private theorem length_encList_splice_cons (x : ℕ) (c' : List ℕ) {w : List ℕ} (hx : x ∈ w) :
    (encList encUnary (splice x (x :: c') w)).length =
      (encList encUnary c').length + (encList encUnary w).length := by
  obtain ⟨A, B, hw, hsp⟩ := exists_splice (x :: c') hx
  rw [hsp, hw]
  enc_len [encList_append, encList_cons]

private theorem length_flatEulerStep_le (s : List (ℕ × ℕ) × List ℕ) :
    (encProd (encList encEdgeU) (encList encUnary) (flatEulerStep s)).length ≤
      (encProd (encList encEdgeU) (encList encUnary) s).length := by
  rcases s with ⟨R, w⟩
  unfold flatEulerStep
  cases hf : w.find? (fun x => R.any (touches x)) with
  | none => exact le_rfl
  | some x =>
    have hxw : x ∈ w := List.mem_of_find?_eq_some hf
    have hhd := walkFrom_head_cons R.length R x
    have hbound := length_walkFrom_tail_add_le R.length R x
    have hsp : (encList encUnary (splice x (walkFrom R.length R x).1 w)).length =
        (encList encUnary (walkFrom R.length R x).1.tail).length +
          (encList encUnary w).length := by
      conv_lhs => rw [hhd]
      exact length_encList_splice_cons x _ hxw
    enc_len [hsp] at hbound ⊢

@[local fun_prop]
private theorem computableInPolyTime_flatEulerStep :
    ComputableInPolyTime flatEulerStep
      (encProd (encList encEdgeU) (encList encUnary))
      (encProd (encList encEdgeU) (encList encUnary)) := by
  have heq : flatEulerStep = fun s =>
      (s.2.find? (fun x => s.1.any (touches x))).elim s fun x =>
        let r := walkFrom s.1.length s.1 x
        (r.2, splice x r.1 s.2) := by
    funext ⟨R, w⟩
    unfold flatEulerStep
    cases w.find? (fun x => R.any (touches x)) <;> rfl
  rw [heq]
  polytime [touches]

/-- Hierholzer's Euler circuit algorithm is computable in polynomial time on unary-vertex multigraph
edge lists. -/
@[local fun_prop]
private theorem computableInPolyTime_eulerCircuit_unary :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => eulerCircuit p.1 p.2)
      (encProd (encList (encProd encUnary encUnary)) encUnary) (encList encUnary) := by
  have hloop : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List ℕ => flatEulerStep^[p.1.length] p)
      (encProd (encList encEdgeU) (encList encUnary))
      (encProd (encList encEdgeU) (encList encUnary)) := by
    refine iterateWith_of_bounded_growth (encPar := encBool) (par := fun _ => false)
      (step := fun _ s => flatEulerStep s) (by polytime) (by polytime) (by polytime)
      (by polytime) (growth := fun _ => 0) (by growth_poly) fun _ s => ?_
    simpa only [Nat.add_zero] using length_flatEulerStep_le s
  have heq : (fun p : List (ℕ × ℕ) × ℕ => eulerCircuit p.1 p.2) = fun p =>
      let r := walkFrom p.1.length p.1 p.2
      (flatEulerStep^[r.2.length] (r.2, r.1)).2 := by
    funext ⟨H, u⟩
    simp only [eulerCircuit, iterate_flatEulerStep_eq]
  rw [heq]
  polytime

/-! #### Equivalence between `Fin n` Euler/Christofides and flat `ℕ` operations -/

private theorem walkFrom_map_val {n : ℕ} :
    ∀ (fuel : ℕ) (H : List (Fin n × Fin n)) (u : Fin n),
      walkFrom fuel (H.map fun e => (e.1.val, e.2.val)) u.val =
        ((walkFrom fuel H u).1.map Fin.val, (walkFrom fuel H u).2.map fun e => (e.1.val, e.2.val))
  | 0, H, u => rfl
  | fuel + 1, H, u => by
    simp only [walkFrom]
    have hfind : (H.map fun e => (e.1.val, e.2.val)).find? (touches u.val) =
        (H.find? (touches u)).map fun e => (e.1.val, e.2.val) := by
      rw [List.find?_map]
      exact congrArg (Option.map (fun e : Fin n × Fin n => (e.1.val, e.2.val)) <| List.find? · H)
        (funext fun e => by simp [touches, Fin.ext_iff])
    rw [hfind]
    cases H.find? (touches u) with
    | none => rfl
    | some e =>
      have hinj : Function.Injective (fun f : Fin n × Fin n => (f.1.val, f.2.val)) :=
        fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      have herase := (List.map_erase hinj H (a := e)).symm
      have hother : other u.val (e.1.val, e.2.val) = (other u e).val := by
        simp only [other, Fin.ext_iff]
        split_ifs <;> rfl
      simp only [Option.map_some, herase, hother, walkFrom_map_val fuel, List.map_cons]

private theorem splice_map_val {n : ℕ} (x : Fin n) (c w : List (Fin n)) :
    splice x.val (c.map Fin.val) (w.map Fin.val) = (splice x c w).map Fin.val := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, splice, Fin.ext_iff]
    split_ifs <;> simp [ih]

private theorem eulerLoop_map_val {n : ℕ} :
    ∀ (fuel : ℕ) (w : List (Fin n)) (R : List (Fin n × Fin n)),
      eulerLoop fuel (w.map Fin.val) (R.map fun e => (e.1.val, e.2.val)) =
        (eulerLoop fuel w R).map Fin.val
  | 0, w, R => rfl
  | fuel + 1, w, R => by
    simp only [eulerLoop]
    have hfind :
        (w.map Fin.val).find? (fun x => (R.map fun e => (e.1.val, e.2.val)).any (touches x)) =
          (w.find? (fun x => R.any (touches x))).map Fin.val := by
      rw [List.find?_map]
      exact congrArg (Option.map Fin.val <| List.find? · w)
        (funext fun x => by
          simp only [List.any_map, Function.comp_def, touches, ← Fin.ext_iff]
          rfl)
    rw [hfind]
    cases w.find? (fun x => R.any (touches x)) with
    | none => rfl
    | some x =>
      simp only [Option.map_some, List.length_map, walkFrom_map_val, splice_map_val]
      exact eulerLoop_map_val fuel _ _

private theorem eulerCircuit_map_val {n : ℕ} (H : List (Fin n × Fin n)) (u : Fin n) :
    eulerCircuit (H.map fun e => (e.1.val, e.2.val)) u.val = (eulerCircuit H u).map Fin.val := by
  simp only [eulerCircuit, List.length_map, walkFrom_map_val, eulerLoop_map_val]

private def oddDegreeBool (T : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  T.foldl (fun acc e => acc ^^ (x == e.1) ^^ (x == e.2)) false

private theorem foldl_oddDegreeBool (T : List (ℕ × ℕ)) (x : ℕ) (b : Bool) :
    T.foldl (fun acc e => acc ^^ (x == e.1) ^^ (x == e.2)) b =
      (b ^^ decide (Odd (degree T x))) := by
  induction T generalizing b with
  | nil => simp [degree]
  | cons e T ih =>
    rw [List.foldl_cons, ih, degree_cons]
    simp only [ends, Nat.odd_iff]
    by_cases h1 : x = e.1 <;> by_cases h2 : x = e.2 <;> cases b <;>
      simp [h1, h2, Nat.add_mod] <;> grind

private theorem oddDegreeBool_eq (T : List (ℕ × ℕ)) (x : ℕ) :
    oddDegreeBool T x = decide (Odd (degree T x)) := by
  simpa only [oddDegreeBool, Bool.false_xor] using foldl_oddDegreeBool T x false

@[local fun_prop]
private theorem computableInPolyTime_oddDegreeBool :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => oddDegreeBool p.1 p.2)
      (encProd (encList encEdgeU) encUnary) encBool := by
  refine foldlWith_of_bounded_growth (encA := encEdgeU) (encP := encUnary)
    (par := Prod.snd) (step := fun x acc e => acc ^^ (x == e.1) ^^ (x == e.2))
    (by polytime) (by polytime) (by polytime) (by polytime)
    (growth := fun _ => 0) (by growth_poly) fun _ acc _ _ => ?_
  enc_len

private def flatOddVertices (D : List (List ℕ)) : List ℕ :=
  let T := kruskalEndpoints D
  (List.range D.length).filter fun x => oddDegreeBool T x

private theorem flatOddVertices_eq (D : List (List ℕ)) :
    flatOddVertices D = (oddVertices (kruskalEdges (completeEdges (finDist D)))).map Fin.val := by
  simp only [flatOddVertices, oddVertices, kruskalEndpoints, ← List.map_coe_finRange_eq_range,
    List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  have hdeg : degree ((kruskalEdges (completeEdges (finDist D))).map fun e => (e.u.val, e.v.val))
      x.val =
      degree ((kruskalEdges (completeEdges (finDist D))).map WeightedEdge.endpoints) x := by
    simp only [degree, List.map_map, Function.comp_def, WeightedEdge.endpoints, ends, Fin.ext_iff]
  simp [oddDegreeBool_eq, hdeg]

private def flatChristofidesTour (D : List (List ℕ)) : List ℕ :=
  if D.isEmpty then []
  else (eulerCircuit (kruskalEndpoints D ++ edmondsMatchingOn D (flatOddVertices D)) 0).dedup

private theorem flatChristofidesTour_eq (D : List (List ℕ)) :
    flatChristofidesTour D = christofidesTour D := by
  unfold flatChristofidesTour christofidesTour christofides shortcutTour
  cases hD : D.isEmpty with
  | true =>
    have h0 : ¬ 0 < D.length := by simp [List.isEmpty_iff.mp hD]
    simp [h0]
  | false =>
    have hpos : 0 < D.length := List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp hD)
    rw [dite_eq_left hpos, flatOddVertices_eq, edmondsMatchingOn_map_val]
    have hH : kruskalEndpoints D ++
        (edmondsMinPerfectMatchingOn (finDist D)
          (oddVertices (kruskalEdges (completeEdges (finDist D))))).map
            (fun e => (e.1.val, e.2.val)) =
        ((kruskalEdges (completeEdges (finDist D))).map WeightedEdge.endpoints ++
          edmondsMinPerfectMatchingOn (finDist D)
            (oddVertices (kruskalEdges (completeEdges (finDist D))))).map
              (fun e => (e.1.val, e.2.val)) := by
      simp [kruskalEndpoints, List.map_append, List.map_map, Function.comp_def,
        WeightedEdge.endpoints]
    rw [hH, eulerCircuit_map_val _ ⟨0, hpos⟩]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact List.dedup_map_of_injective Fin.val_injective _

/-- **Polynomial-time computability.** Christofides' `3/2`-approximation tour `christofidesTour`
is computable in polynomial time from a binary-encoded distance matrix ([Christofides1976];
[WilliamsonShmoys2011], Theorem 2.13). -/
@[fun_prop]
theorem computableInPolyTime_christofidesTour :
    ComputableInPolyTime christofidesTour encDistMatrix (encList encNat) := by
  have hodd : ComputableInPolyTime flatOddVertices encDistMatrix (encList encUnary) := by
    polytime [flatOddVertices]
  have hcircuit : ComputableInPolyTime
      (fun D => (eulerCircuit (kruskalEndpoints D ++
        edmondsMatchingOn D (flatOddVertices D)) 0).dedup)
      encDistMatrix (encList encUnary) := by
    polytime
  have hflat : ComputableInPolyTime flatChristofidesTour encDistMatrix (encList encNat) :=
    ite (listIsEmpty' (encList encNat)) (const []) (hcircuit.reencodeList unary_to_binary)
  exact funext flatChristofidesTour_eq ▸ hflat

end PolyTime

end Cslib.Complexity.TSP
