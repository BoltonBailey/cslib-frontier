/-
Copyright (c) 2026 Nissan Hajaj, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Davide Paglieri
-/

module
-- upstream: local-only (client test driver)

import CslibFrontier.Computability.DecisionTree.CompositionLowerBound
import Mathlib.Tactic.FinCases

/-!
# Client witnesses for deterministic decision-tree composition lower bounds

Concrete non-vacuous and boundary witnesses exercising
`CslibFrontier.Computability.DecisionTree.CompositionLowerBound` via ordinary `import`:
- exact multiplicative complexity of `and₂.blockCompose or₂` (`2 * 2 = 4`);
- constant inner function boundary (`complexity = 0`, no surjectivity needed);
- iterated block composition power law (`complexity (iterBlockCompose and₂ 3) = 8`, plus `r = 0`
  and `r = 2` boundaries on a constant function);
- heterogeneous weighted-depth simulation on non-identical inner complexities (`1` and `2`);
- exact additive complexity of `searchComposeRel` on concrete uniform relations, an unsolvable (`⊤`)
  boundary, a heterogeneous witness with an unreachable trivial outer value `i = 2` (exercising the
  reachability witness `∃ z, (T.eval z).1 = i`), and a heterogeneous `1 < 2` gap witness between
  the existential `∃ i` bound and the true composed complexity.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.DecisionTree.CompositionLowerBound

open Cslib Cslib.DecisionTree

private def and₂ : BooleanFunction 2 := fun x => x 0 && x 1

private def or₂ : BooleanFunction 2 := fun x => x 0 || x 1

private def proj₁ : BooleanFunction 1 := fun x => x 0

private theorem complexity_proj₁ : complexity proj₁ = 1 := by
  apply le_antisymm
  · refine complexity_le_depth (t := node 0 (leaf false) (leaf true)) fun x => ?_
    simp [proj₁, eval_node, eval_leaf]
  · by_contra hlt
    have hconst : Function.IsConst proj₁ := complexity_eq_zero_iff.1 (by omega)
    have h := hconst (fun _ => false) (fun _ => true)
    simp [proj₁] at h

private theorem complexity_and₂ : complexity and₂ = 2 := by
  apply le_antisymm
  · refine complexity_le_depth
      (t := node 0 (leaf false) (node 1 (leaf false) (leaf true))) fun x => ?_
    simp only [and₂, eval_node, eval_leaf]
    cases x 0 <;> cases x 1 <;> rfl
  · refine le_complexity_iff.2 fun t ht => ?_
    cases t with
    | leaf b =>
        have h0 : b = false := by simpa [and₂, eval_leaf] using ht (fun _ => false)
        have h1 : b = true := by simpa [and₂, eval_leaf] using ht (fun _ => true)
        exact absurd (h0.symm.trans h1) (by decide)
    | node i l r =>
        fin_cases i
        · cases r with
          | leaf b =>
              have h10 : b = false := by simpa [and₂, eval_node, eval_leaf] using ht ![true, false]
              have h11 : b = true := by simpa [and₂, eval_node, eval_leaf] using ht ![true, true]
              exact absurd (h10.symm.trans h11) (by decide)
          | node _ _ _ => simp [depth_node]
        · cases r with
          | leaf b =>
              have h01 : b = false := by simpa [and₂, eval_node, eval_leaf] using ht ![false, true]
              have h11 : b = true := by simpa [and₂, eval_node, eval_leaf] using ht ![true, true]
              exact absurd (h01.symm.trans h11) (by decide)
          | node _ _ _ => simp [depth_node]

private theorem complexity_or₂ : complexity or₂ = 2 := by
  apply le_antisymm
  · refine complexity_le_depth
      (t := node 0 (node 1 (leaf false) (leaf true)) (leaf true)) fun x => ?_
    simp only [or₂, eval_node, eval_leaf]
    cases x 0 <;> cases x 1 <;> rfl
  · refine le_complexity_iff.2 fun t ht => ?_
    cases t with
    | leaf b =>
        have h0 : b = false := by simpa [or₂, eval_leaf] using ht (fun _ => false)
        have h1 : b = true := by simpa [or₂, eval_leaf] using ht (fun _ => true)
        exact absurd (h0.symm.trans h1) (by decide)
    | node i l r =>
        fin_cases i
        · cases l with
          | leaf b =>
              have h00 : b = false := by simpa [or₂, eval_node, eval_leaf] using ht ![false, false]
              have h01 : b = true := by simpa [or₂, eval_node, eval_leaf] using ht ![false, true]
              exact absurd (h00.symm.trans h01) (by decide)
          | node _ _ _ => simp [depth_node]
        · cases l with
          | leaf b =>
              have h00 : b = false := by simpa [or₂, eval_node, eval_leaf] using ht ![false, false]
              have h10 : b = true := by simpa [or₂, eval_node, eval_leaf] using ht ![true, false]
              exact absurd (h00.symm.trans h10) (by decide)
          | node _ _ _ => simp [depth_node]

/-- Exact multiplicative complexity `D(and₂ ⋄ or₂) = 2 * 2 = 4`. -/
example : complexity (and₂.blockCompose or₂) = 4 := by
  rw [complexity_booleanBlockCompose_eq_mul, complexity_and₂, complexity_or₂]

/-- Constant inner function boundary (not surjective): `D(and₂ ⋄ const false) = 0`. -/
example : complexity (and₂.blockCompose (fun _ : BitString 2 => false)) = 0 := by
  rw [complexity_booleanBlockCompose_eq_mul, complexity_and₂]
  have h0 : complexity (fun _ : BitString 2 => false) = 0 :=
    complexity_eq_zero_iff.2 fun _ _ => rfl
  simp [h0]

/-- Iterated block-composition power law: `D(and₂^{(3)}) = 2 ^ 3 = 8`. -/
example : complexity (BooleanFunction.iterBlockCompose and₂ 3) = 8 := by
  rw [complexity_iterBlockCompose_eq_pow, complexity_and₂]
  norm_num

/-- Iterated block-composition boundary on a constant function at `r = 0` (`0 ^ 0 = 1`)
and `r = 2` (`0 ^ 2 = 0`). -/
example :
    complexity (BooleanFunction.iterBlockCompose (fun _ : BitString 2 => true) 0) = 1 ∧
      complexity (BooleanFunction.iterBlockCompose (fun _ : BitString 2 => true) 2) = 0 := by
  have h0 : complexity (fun _ : BitString 2 => true) = 0 :=
    complexity_eq_zero_iff.2 fun _ _ => rfl
  rw [complexity_iterBlockCompose_eq_pow, complexity_iterBlockCompose_eq_pow, h0]
  decide

/-- Heterogeneous weighted-depth simulation witness: outer `and₂` with heterogeneous inner functions
`proj₁` (complexity 1) and `or₂` (complexity 2) forces weighted depth `≤ T.depth`, yielding
`3 ≤ T.depth` for every tree solving the block-composed relation. -/
example :
    let κ : Fin 2 → Type := fun i => if i = 0 then Fin 1 else Fin 2
    let g : (i : Fin 2) → (κ i → Bool) → Bool := fun i =>
      match i with
      | ⟨0, _⟩ => proj₁
      | ⟨1, _⟩ => or₂
    ∀ T : DecisionTree (Σ i : Fin 2, κ i) Bool,
      T.Solves (blockComposeRel (fun x y => y = and₂ x) g) → 3 ≤ T.depth := by
  intro κ g T hT
  have : ∀ i : Fin 2, Finite (κ i) := fun i => by
    fin_cases i <;> dsimp [κ] <;> infer_instance
  have hg : ∀ i : Fin 2, Function.Surjective (g i) := fun i => by
    fin_cases i
    · intro b
      exact ⟨fun _ => b, rfl⟩
    · intro b
      cases b
      · exact ⟨![false, false], rfl⟩
      · exact ⟨![true, false], rfl⟩
  obtain ⟨t, htSol, htDepth⟩ :=
    exists_solves_weightedDepth_le_of_solves_blockComposeRel hg hT
  have hw0 : complexity (g 0) = 1 := complexity_proj₁
  have hw1 : complexity (g 1) = 2 := complexity_or₂
  have hmust : ∀ (t' : DecisionTree (Fin 2) Bool) (k : Fin 2) (x y : BitString 2),
      (∀ j, j ≠ k → x j = y j) → t'.eval x ≠ t'.eval y →
      complexity (g k) ≤ t'.weightedDepth (fun i => complexity (g i)) := by
    intro t' k x y hxy hne
    induction t' with
    | leaf b => exact absurd rfl hne
    | node i l r ihl ihr =>
        rw [weightedDepth_node]
        by_cases hik : i = k
        · subst hik
          omega
        · have hxi : x i = y i := hxy i hik
          simp only [eval_node, hxi] at hne
          cases hyi : y i <;> simp only [hyi, Bool.cond_false, Bool.cond_true] at hne
          · have := ihl hne
            omega
          · have := ihr hne
            omega
  have hge3 : 3 ≤ t.weightedDepth (fun i => complexity (g i)) := by
    cases t with
    | leaf b =>
        have h0 : b = false := by simpa [and₂, eval_leaf] using htSol ![false, false]
        have h1 : b = true := by simpa [and₂, eval_leaf] using htSol ![true, true]
        exact absurd (h0.symm.trans h1) (by decide)
    | node i l r =>
        rw [weightedDepth_node]
        fin_cases i
        · have h11 : r.eval ![true, true] = true := by
            simpa [and₂, eval_node] using htSol ![true, true]
          have h10 : r.eval ![true, false] = false := by
            simpa [and₂, eval_node] using htSol ![true, false]
          have hr : complexity (g 1) ≤ r.weightedDepth (fun i => complexity (g i)) :=
            hmust r 1 ![true, true] ![true, false] (fun j hj => by fin_cases j <;> simp_all)
              (by simp [h11, h10])
          rw [hw0]
          rw [hw1] at hr
          omega
        · have h11 : r.eval ![true, true] = true := by
            simpa [and₂, eval_node] using htSol ![true, true]
          have h01 : r.eval ![false, true] = false := by
            simpa [and₂, eval_node] using htSol ![false, true]
          have hr : complexity (g 0) ≤ r.weightedDepth (fun i => complexity (g i)) :=
            hmust r 0 ![true, true] ![false, true] (fun j hj => by fin_cases j <;> simp_all)
              (by simp [h11, h01])
          rw [hw1]
          rw [hw0] at hr
          omega
  exact hge3.trans htDepth

/-- Exact additive complexity of `searchComposeRel`: `1 + 2 = 3`, plus unsolvable (`⊤`)
boundary. -/
example :
    relComplexity
      (searchComposeRel (fun x y => y = proj₁ x) (fun _ : Bool => fun x y => y = and₂ x)) = 3 ∧
    relComplexity (searchComposeRel (fun (_ : Fin 1 → Bool) (_ : Bool) => False)
      (fun _ : Bool => fun x y => y = proj₁ x)) = ⊤ := by
  constructor
  · rw [relComplexity_searchComposeRel_eq_add, relComplexity_graph_eq_complexity,
      relComplexity_graph_eq_complexity, complexity_proj₁, complexity_and₂]
    norm_num
  · rw [relComplexity_searchComposeRel_eq_add]
    have htop : relComplexity (fun (_ : Fin 1 → Bool) (_ : Bool) => False) = ⊤ := by
      rw [eq_top_iff]
      exact le_relComplexity fun t ht => (ht (fun _ => false)).elim
    rw [htop, top_add]

/-- Heterogeneous `searchComposeRel` witness with an unreachable trivial outer output `i = 2`:
`R₁` maps `proj₁` into `{0, 1} ⊂ Fin 3`, `R₂ 0 = R₂ 1 = proj₁` have complexity `1`, while `R₂ 2`
is trivial (complexity `0`). The reachability clause `∃ z, (T.eval z).1 = i` in
`exists_relComplexity_add_le_depth_of_solves_searchComposeRel` rules out `i = 2` and forces
`2 ≤ T.depth`. -/
example :
    let R₁ : (Fin 1 → Bool) → Fin 3 → Prop := fun x i => i = if proj₁ x then 1 else 0
    let R₂ : Fin 3 → (Fin 1 → Bool) → Bool → Prop :=
      fun i x y => if i = 2 then True else y = proj₁ x
    relComplexity (R₂ 2) = 0 ∧
      ∀ T : DecisionTree (Fin 1 ⊕ (Fin 3 × Fin 1)) (Fin 3 × Bool),
        T.Solves (searchComposeRel R₁ R₂) → 2 ≤ T.depth := by
  intro R₁ R₂
  have hR₂_two : relComplexity (R₂ 2) = 0 :=
    le_antisymm (relComplexity_le_of_solves (t := leaf false) fun _ => by simp [R₂]) zero_le
  refine ⟨hR₂_two, fun T hT => ?_⟩
  obtain ⟨i, ⟨z, hzi⟩, hle⟩ := exists_relComplexity_add_le_depth_of_solves_searchComposeRel hT
  have hR₁_eq : relComplexity R₁ = 1 := by
    let f : (Fin 1 → Bool) → Fin 3 := fun x => if proj₁ x then 1 else 0
    have hcomp : complexity f = 1 := by
      refine le_antisymm (complexity_le_depth (t := node 0 (leaf 0) (leaf 1)) fun x => by
        cases h : x 0 <;> simp [f, proj₁, eval_node, eval_leaf, h]) ?_
      by_contra hlt
      have hconst : Function.IsConst f := complexity_eq_zero_iff.1 (by omega)
      have hne := hconst (fun _ => false) (fun _ => true)
      exact absurd hne (by decide)
    rw [show R₁ = fun x i => i = f x from rfl, relComplexity_graph_eq_complexity, hcomp]
    rfl
  have hi_ne : i ≠ 2 := by
    have h1 := (hT z).1
    rw [hzi] at h1
    cases h : proj₁ (fun u => z (Sum.inl u))
    · simp only [R₁, h, Bool.false_eq_true, ↓reduceIte] at h1
      subst h1
      decide
    · simp only [R₁, h, ↓reduceIte] at h1
      subst h1
      decide
  have hR₂_eq : relComplexity (R₂ i) = 1 := by
    rw [show R₂ i = fun x y => y = proj₁ x from by funext x y; simp only [R₂, hi_ne, ↓reduceIte],
      relComplexity_graph_eq_complexity, complexity_proj₁]
    rfl
  rw [hR₁_eq, hR₂_eq] at hle
  exact_mod_cast hle

/-- Heterogeneous `1 < 2` gap witness for
`exists_relComplexity_add_le_depth_of_solves_searchComposeRel`: when `R₁` is `proj₁`
(complexity `1`), `R₂ false` is trivial (complexity `0`), and `R₂ true` is `proj₁`
(complexity `1`), the true composed complexity is `2`, whereas the reachable outer output
`i = false` witnesses `relComplexity R₁ + relComplexity (R₂ false) = 1 < 2`. -/
example :
    let R₁ : (Fin 1 → Bool) → Bool → Prop := fun x y => y = proj₁ x
    let R₂ : Bool → (Fin 1 → Bool) → Bool → Prop :=
      fun i x y => if i then y = proj₁ x else True
    relComplexity (searchComposeRel R₁ R₂) = 2 ∧
      ∃ T : DecisionTree (Fin 1 ⊕ (Bool × Fin 1)) (Bool × Bool),
        T.Solves (searchComposeRel R₁ R₂) ∧ T.depth = 2 ∧
          (∃ z, (T.eval z).1 = false) ∧
          relComplexity R₁ + relComplexity (R₂ false) = 1 := by
  intro R₁ R₂
  let T₀ : DecisionTree (Fin 1 ⊕ (Bool × Fin 1)) (Bool × Bool) :=
    node (Sum.inl 0) (leaf (false, false))
      (node (Sum.inr (true, 0)) (leaf (true, false)) (leaf (true, true)))
  have hT₀_sol : T₀.Solves (searchComposeRel R₁ R₂) := fun z => by
    cases hz0 : z (Sum.inl 0)
    · simp [T₀, searchComposeRel, R₁, R₂, proj₁, eval_node, eval_leaf, hz0]
    · cases hz1 : z (Sum.inr (true, 0)) <;>
        simp [T₀, searchComposeRel, R₁, R₂, proj₁, eval_node, eval_leaf, hz0, hz1]
  have hT₀_depth : T₀.depth = 2 := by simp [T₀, depth_node, depth_leaf]
  have hge2 : ∀ T : DecisionTree (Fin 1 ⊕ (Bool × Fin 1)) (Bool × Bool),
      T.Solves (searchComposeRel R₁ R₂) → 2 ≤ T.depth := fun T hT => by
    cases T with
    | leaf ans =>
        have h0 := (hT (fun _ => false)).1
        have h1 := (hT (fun _ => true)).1
        simp only [R₁, proj₁, eval_leaf] at h0 h1
        exact absurd (h0.symm.trans h1) (by decide)
    | node q l r =>
        cases q with
        | inl _ =>
            cases r with
            | leaf ans =>
                have h0 := (hT (fun q => match q with | Sum.inl _ => true | Sum.inr _ => false)).2
                have h1 := (hT (fun _ => true)).2
                have hf := (hT (fun _ => true)).1
                simp only [R₁, R₂, proj₁, eval_node, eval_leaf, Bool.cond_true] at h0 h1 hf
                rw [hf] at h0 h1
                simp only [↓reduceIte] at h0 h1
                exact absurd (h0.symm.trans h1) (by decide)
            | node _ _ _ => simp [depth_node]
        | inr _ =>
            cases l with
            | leaf ans =>
                have h0 := (hT (fun _ => false)).1
                have h1 := (hT (fun q => match q with | Sum.inl _ => true | Sum.inr _ => false)).1
                simp only [R₁, proj₁, eval_node, eval_leaf, Bool.cond_false] at h0 h1
                exact absurd (h0.symm.trans h1) (by decide)
            | node _ _ _ => simp [depth_node]
  have hR₁_eq : relComplexity R₁ = 1 := by
    rw [show R₁ = fun x y => y = proj₁ x from rfl, relComplexity_graph_eq_complexity,
      complexity_proj₁]
    rfl
  have hR₂_false : relComplexity (R₂ false) = 0 :=
    le_antisymm (relComplexity_le_of_solves (t := leaf false) fun _ => by simp [R₂]) zero_le
  refine ⟨le_antisymm ((relComplexity_le_of_solves hT₀_sol).trans_eq (by rw [hT₀_depth]; rfl))
    (le_relComplexity fun T hT => Nat.cast_le.2 (hge2 T hT)),
    T₀, hT₀_sol, hT₀_depth,
    ⟨fun _ => false, by simp [T₀, eval_node, eval_leaf]⟩,
    by rw [hR₁_eq, hR₂_false, add_zero]⟩

end CslibFrontierTests.Computability.DecisionTree.CompositionLowerBound
