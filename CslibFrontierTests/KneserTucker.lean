/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.KneserTucker

set_option linter.privateModule false

open Cslib.ForMathlib.SimpleGraph (kneserGraph kneserGraph_adj kneserGraph_colorable)

/-! ### Kneser adjacency / irreflexivity boundaries and octahedral Tucker / Ky Fan witnesses -/

-- Concrete edge in Petersen graph `KG(5, 2)` and `k = 0` irreflexivity boundary `∅ ∉ Adj ∅`.
example :
    (kneserGraph 5 2).Adj
      ⟨{(0 : Fin 5), 1}, by decide⟩ ⟨{(2 : Fin 5), 3}, by decide⟩ ∧
    ¬ (kneserGraph 3 0).Adj ⟨∅, rfl⟩ ⟨∅, rfl⟩ := by
  rw [kneserGraph_adj, kneserGraph_adj]
  exact ⟨by decide, by simp⟩

-- Concrete `k = 0` boundary witness: `KG(0, 0)` is `2`-colorable via `kneserGraph_colorable`.
example : (kneserGraph 0 0).Colorable 2 :=
  kneserGraph_colorable (by decide)

-- Concrete `n = 2, s = 1` octahedral Tucker non-vacuity witness.
example :
    let lam : (Fin 2 → Option Bool) → ℤ := fun x =>
      match x 0 with
      | some true => 1
      | some false => -1
      | none =>
        match x 1 with
        | some true => 1
        | some false => -1
        | none => 0
    ∃ x y : Fin 2 → Option Bool,
      x ≠ (fun _ => none) ∧ y ≠ (fun _ => none) ∧
      (∀ i, x i ≠ none → x i = y i) ∧
      lam x + lam y = 0 := by
  intro lam
  refine Cslib.Combinatorics.octahedral_tucker (n := 2) (s := 1) (by omega) lam ?_ ?_
  · intro x hx
    cases h0 : x 0 with
    | none =>
      cases h1 : x 1 with
      | none => exfalso; apply hx; funext i; fin_cases i <;> assumption
      | some b => cases b <;> simp [lam, h0, h1]
    | some b => cases b <;> simp [lam, h0]
  · intro x hx
    cases h0 : x 0 with
    | none =>
      cases h1 : x 1 with
      | none => exfalso; apply hx; funext i; fin_cases i <;> assumption
      | some b => cases b <;> simp [lam, h0, h1]
    | some b => cases b <;> simp [lam, h0]

-- Concrete `n = 2` Ky Fan parity non-vacuity witness.
open scoped Classical in
example :
    let lam : (Fin 2 → Option Bool) → ℤ := fun x =>
      match x 0 with
      | some true => 1
      | some false => -1
      | none =>
        match x 1 with
        | some true => 2
        | some false => -2
        | none => 0
    (Finset.univ.filter fun fs : Equiv.Perm (Fin 2) × (Fin 2 → Bool) =>
      Cslib.Combinatorics.IsAltSeq true
        (fun r : Fin 2 => lam (Cslib.Combinatorics.flagVec fs.1 fs.2 r))).card % 2 = 1 := by
  intro lam
  refine Cslib.Combinatorics.kyFan_odd_alternating_flags (n := 2) lam ?_ ?_
  · intro x hx
    cases h0 : x 0 with
    | none =>
      cases h1 : x 1 with
      | none =>
        exfalso
        apply hx
        funext i
        fin_cases i <;> assumption
      | some b => cases b <;> simp [lam, h0, h1]
    | some b => cases b <;> simp [lam, h0]
  · intro x y hx hy hle
    cases hx0 : x 0 with
    | none =>
      cases hx1 : x 1 with
      | none =>
        exfalso
        apply hx
        funext i
        fin_cases i <;> assumption
      | some bx =>
        have hy1 : y 1 = some bx := by
          have := hle 1 (by simp [hx1])
          rw [hx1] at this
          exact this.symm
        cases hy0 : y 0 with
        | none => cases bx <;> simp [lam, hx0, hx1, hy0, hy1]
        | some by0 => cases bx <;> cases by0 <;> simp [lam, hx0, hx1, hy0]
    | some bx =>
      have hy0 : y 0 = some bx := by
        have := hle 0 (by simp [hx0]); rw [hx0] at this; exact this.symm
      cases bx <;> simp [lam, hx0, hy0]
