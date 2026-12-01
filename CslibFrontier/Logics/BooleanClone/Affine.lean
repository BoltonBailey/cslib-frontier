/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Logics.BooleanClone.Basic
public import CslibFrontier.Logics.Polymorphism
public import CslibFrontier.Foundations.Data.BitString.Affine
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Tactic.FinCases

/-!
# Affine Boolean clones and the four-ary even-parity invariant

This module defines the four-ary even-parity relation
`{(x₀, x₁, x₂, x₃) ∈ Bool⁴ | x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = false}` (`evenParity4`), proves that preserving
`evenParity4` is equivalent to `Cslib.BitString.IsAffine`
(`isPolymorphism_evenParity4_iff_isAffine`), and proves that every operation in a positive-arity
Boolean clone containing ternary parity (`Cslib.parity 3`) and omitting both binary disjunction
(`Cslib.Logic.BooleanClone.orOp`) and ternary majority (`Cslib.majority 3`) preserves
`evenParity4`. Together with the four-generator Boolean clone classification, this isolates the
affine branch of Post's lattice for relational-clone and polymorphism-based constraint satisfaction
arguments.

## Main definitions

* `Cslib.Logic.BooleanClone.evenParity4`: the four-ary even-parity relation on `Bool`.

## Main results

* `Cslib.Logic.BooleanClone.evenParity4_selfDual`: `evenParity4` is closed under
  coordinatewise Boolean negation.
* `Cslib.Logic.BooleanClone.evenParity4_separatesCoordinates`: distinct coordinates are
  separated by tuples in `evenParity4`.
* `Cslib.Logic.BooleanClone.isPolymorphism_evenParity4_of_parity_clone`: every
  positive-arity operation in a Boolean clone containing ternary parity and excluding `orOp` and
  `majority 3` preserves `evenParity4`.
* `Cslib.Logic.BooleanClone.isPolymorphism_evenParity4_iff_isAffine`: preserving `evenParity4` is
  equivalent to `Cslib.BitString.IsAffine`.
-/

public section

namespace Cslib.Logic.BooleanClone

/-- The four-ary even-parity relation on `Bool`: tuples `(x₀, x₁, x₂, x₃)` with
`x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = false`. -/
@[expose] def evenParity4 : Set (Fin 4 → Bool) :=
  {a | ((a 0 ^^ a 1) ^^ (a 2 ^^ a 3)) = false}

/-- The four-ary even-parity relation is nonempty (inhabited by the all-`false` tuple). -/
theorem evenParity4_nonempty : evenParity4.Nonempty :=
  ⟨fun _ => false, rfl⟩

/-- The four-ary even-parity relation is closed under coordinatewise Boolean negation. -/
theorem evenParity4_selfDual {a : Fin 4 → Bool} (ha : a ∈ evenParity4) :
    (fun i => !(a i)) ∈ evenParity4 := by
  have ha' : a = ![a 0, a 1, a 2, a 3] := by funext i; fin_cases i <;> rfl
  rw [ha'] at ha ⊢
  generalize a 0 = b0, a 1 = b1, a 2 = b2, a 3 = b3 at ha ⊢
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all [evenParity4]

/-- Distinct coordinates of `evenParity4` are separated by tuples in the relation. -/
theorem evenParity4_separatesCoordinates {i j : Fin 4} (hij : i ≠ j) :
    ∃ a ∈ evenParity4, a i ≠ a j := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨![true, false, true, false], rfl, by decide⟩
  · exact ⟨![true, true, false, false], rfl, by decide⟩
  · exact ⟨![true, true, false, false], rfl, by decide⟩
  · exact ⟨![true, false, true, false], rfl, by decide⟩
  · exact absurd rfl hij
  · exact ⟨![false, true, false, true], rfl, by decide⟩
  · exact ⟨![true, true, false, false], rfl, by decide⟩
  · exact ⟨![true, true, false, false], rfl, by decide⟩
  · exact ⟨![false, true, false, true], rfl, by decide⟩
  · exact absurd rfl hij
  · exact ⟨![true, false, true, false], rfl, by decide⟩
  · exact ⟨![true, true, false, false], rfl, by decide⟩
  · exact ⟨![true, true, false, false], rfl, by decide⟩
  · exact ⟨![true, false, true, false], rfl, by decide⟩
  · exact absurd rfl hij

/-- Every positive-arity operation in a Boolean clone containing `Cslib.parity 3` and omitting
`Cslib.Logic.BooleanClone.orOp` and `Cslib.majority 3` preserves the four-ary even-parity relation
`evenParity4`. -/
theorem isPolymorphism_evenParity4_of_parity_clone (C : Cslib.Logic.BooleanClone)
    (hpar : Cslib.parity 3 ∈ C.operations 3)
    (hor : Cslib.Logic.BooleanClone.orOp ∉ C.operations 2)
    (hmaj : Cslib.majority 3 ∉ C.operations 3)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ C.operations n) :
    Cslib.Logic.IsPolymorphism f evenParity4 := by
  have hsquare : ∀ (H : (Fin 4 → Bool) → Bool), H ∈ C.operations 4 →
      (((H ![false, true, true, true] ^^ H ![false, true, true, false]) ^^
        (H ![false, true, false, true] ^^ H ![false, true, false, false])) = true) → False := by
    intro H hH hbad
    have hcomp3 : ∀ (f₀ f₁ f₂ : (Fin 4 → Bool) → Bool),
        f₀ ∈ C.operations 4 → f₁ ∈ C.operations 4 → f₂ ∈ C.operations 4 →
        (fun x => Cslib.parity 3 ![f₀ x, f₁ x, f₂ x]) ∈ C.operations 4 :=
          fun f₀ f₁ f₂ h₀ h₁ h₂ => by
      have hc := C.comp (m := 3) (n := 4) (by decide) (by decide) hpar
        (g := ![f₀, f₁, f₂]) (fun i => by fin_cases i <;> assumption)
      convert hc using 1
      funext x; congr 1; funext i; fin_cases i <;> rfl
    have hpar3_val : ∀ a b c : Bool, Cslib.parity 3 ![a, b, c] = ((a ^^ b) ^^ c) := by decide
    have hH1 : (fun x : Fin 4 → Bool => H ![x 0, x 1, x 2, x 0]) ∈ C.operations 4 := by
      convert C.minor (m := 4) (n := 4) (by decide) (by decide) hH ![(0 : Fin 4), 1, 2, 0] using 1
      funext x; congr 1; funext i; fin_cases i <;> rfl
    have hH2 : (fun x : Fin 4 → Bool => H ![x 0, x 1, x 0, x 3]) ∈ C.operations 4 := by
      convert C.minor (m := 4) (n := 4) (by decide) (by decide) hH ![(0 : Fin 4), 1, 0, 3] using 1
      funext x; congr 1; funext i; fin_cases i <;> rfl
    let r : (Fin 4 → Bool) → Bool := fun x =>
      Cslib.parity 3 ![H x, H ![x 0, x 1, x 2, x 0], H ![x 0, x 1, x 0, x 3]]
    have hr : r ∈ C.operations 4 := hcomp3 H _ _ hH hH1 hH2
    have hr0 : (fun x : Fin 4 → Bool => r ![x 0, x 1, x 0, x 0]) ∈ C.operations 4 := by
      convert C.minor (m := 4) (n := 4) (by decide) (by decide) hr ![(0 : Fin 4), 1, 0, 0] using 1
      funext x; congr 1; funext i; fin_cases i <;> rfl
    let s : (Fin 4 → Bool) → Bool := fun x =>
      Cslib.parity 3 ![r x, r ![x 0, x 1, x 0, x 0], x 0]
    have hs : s ∈ C.operations 4 := hcomp3 r _ (fun x => x 0) hr hr0 (C.projection 0)
    let t : (Fin 3 → Bool) → Bool := fun u => s ![u 0, u 1, u 1, u 2]
    have ht : t ∈ C.operations 3 := by
      convert C.minor (m := 4) (n := 3) (by decide) (by decide) hs ![(0 : Fin 3), 1, 1, 2] using 1
      funext u; dsimp only [t]; congr 1; funext i; fin_cases i <;> rfl
    have ht_eq : ∀ u0 u1 u2 : Bool, t ![u0, u1, u2] =
        ((((H ![u0, u1, u1, u2] ^^ H ![u0, u1, u1, u0]) ^^ H ![u0, u1, u0, u2]) ^^
          ((H ![u0, u1, u0, u0] ^^ H ![u0, u1, u0, u0]) ^^ H ![u0, u1, u0, u0])) ^^ u0) := by
      intro u0 u1 u2
      dsimp only [t, s, r]
      rw [hpar3_val, hpar3_val, hpar3_val]
      rfl
    have ht000 : t ![false, false, false] = false := by
      rw [ht_eq]; cases H ![false, false, false, false] <;> rfl
    have ht001 : t ![false, false, true] = false := by
      rw [ht_eq]; cases H ![false, false, false, true] <;> cases H ![false, false, false, false] <;>
        rfl
    have ht010 : t ![false, true, false] = false := by
      rw [ht_eq]; cases H ![false, true, true, false] <;> cases H ![false, true, false, false] <;>
        rfl
    have ht011 : t ![false, true, true] = true := by
      rw [ht_eq]
      have hxor_id : ∀ a b c d : Bool,
          ((((a ^^ b) ^^ c) ^^ (((d ^^ d) ^^ d))) ^^ false) = ((a ^^ b) ^^ (c ^^ d)) := by decide
      rw [hxor_id]
      exact hbad
    have ht111 : t ![true, true, true] = true := by
      rw [ht_eq]; cases H ![true, true, true, true] <;> rfl
    have ht110 : t ![true, true, false] = true := by
      rw [ht_eq]; cases H ![true, true, true, false] <;> cases H ![true, true, true, true] <;> rfl
    have ht101 : t ![true, false, true] = true := by
      rw [ht_eq]; cases H ![true, false, false, true] <;> cases H ![true, false, true, true] <;> rfl
    cases ht100 : t ![true, false, false]
    · apply hmaj
      convert ht using 1
      funext u
      have hu : u = ![u 0, u 1, u 2] := by funext i; fin_cases i <;> rfl
      rw [hu]
      cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;>
        first | (rw [ht000]; decide) | (rw [ht001]; decide) | (rw [ht010]; decide) |
          (rw [ht011]; decide) | (rw [ht100]; decide) | (rw [ht101]; decide) |
          (rw [ht110]; decide) | (rw [ht111]; decide)
    · apply hor
      have hor_mem : (fun u : Fin 2 → Bool => t ![u 0, u 1, u 1]) ∈ C.operations 2 := by
        convert C.minor (m := 3) (n := 2) (by decide) (by decide) ht ![(0 : Fin 2), 1, 1] using 1
        funext u; congr 1; funext i; fin_cases i <;> rfl
      convert hor_mem using 1
      funext u
      have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
      rw [hu]
      cases h0 : u 0 <;> cases h1 : u 1 <;>
        (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one];
          first | (rw [ht000]; decide) | (rw [ht011]; decide) | (rw [ht100]; decide) |
            (rw [ht111]; decide))
  intro a ha
  by_contra hnot
  have hbad : (((f (fun i => a i 0) ^^ f (fun i => a i 1)) ^^
      (f (fun i => a i 2) ^^ f (fun i => a i 3))) = true) := by
    cases hval : (((f (fun i => a i 0) ^^ f (fun i => a i 1)) ^^
        (f (fun i => a i 2) ^^ f (fun i => a i 3))))
    · exact False.elim (hnot hval)
    · rfl
  let basisRow : Fin 4 → Fin 4 → Bool :=
    ![ ![false, true, true, true],
       ![false, true, false, false],
       ![false, false, true, false],
       ![false, false, false, true] ]
  let expr : (Fin 4 → Bool) → (Fin 4 → Bool) → Bool := fun t x =>
    match t 0, t 1, t 2 with
    | false, false, false => x 0
    | true, true, false => x 1
    | true, false, true => x 2
    | true, false, false => x 3
    | false, true, true => Cslib.parity 3 ![x 0, x 1, x 2]
    | false, true, false => Cslib.parity 3 ![x 0, x 1, x 3]
    | false, false, true => Cslib.parity 3 ![x 0, x 2, x 3]
    | true, true, true => Cslib.parity 3 ![x 1, x 2, x 3]
  have hexpr_val : ∀ (t : Fin 4 → Bool), t ∈ evenParity4 →
      ∀ j : Fin 4, expr t (basisRow j) = t j := by
    intro t ht j
    have ht' : t = ![t 0, t 1, t 2, t 3] := by funext i; fin_cases i <;> rfl
    rw [ht'] at ht ⊢
    generalize t 0 = b0, t 1 = b1, t 2 = b2, t 3 = b3 at ht ⊢
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> fin_cases j <;>
      first | decide | (simp [evenParity4] at ht)
  have hexpr_mem : ∀ t : Fin 4 → Bool, expr t ∈ C.operations 4 := by
    intro t
    have hpar_proj : ∀ i₁ i₂ i₃ : Fin 4,
        (fun x : Fin 4 → Bool => Cslib.parity 3 ![x i₁, x i₂, x i₃]) ∈ C.operations 4 := by
      intro i₁ i₂ i₃
      convert C.minor (m := 3) (n := 4) (by decide) (by decide) hpar ![i₁, i₂, i₃] using 1
      funext x; congr 1; funext k; fin_cases k <;> rfl
    unfold expr
    cases t 0 <;> cases t 1 <;> cases t 2
    · exact C.projection 0
    · exact hpar_proj 0 2 3
    · exact hpar_proj 0 1 3
    · exact hpar_proj 0 1 2
    · exact C.projection 3
    · exact C.projection 2
    · exact C.projection 1
    · exact hpar_proj 1 2 3
  let h : (Fin 4 → Bool) → Bool := fun x => f (fun i => expr (a i) x)
  have hh_mem : h ∈ C.operations 4 :=
    C.comp (m := n) (n := 4) (C.arity_pos hf) (by decide) hf (fun i => hexpr_mem (a i))
  have hh_row : ∀ j : Fin 4, h (basisRow j) = f (fun i => a i j) := fun j =>
    congrArg f (funext fun i => hexpr_val (a i) (ha i) j)
  have hh_bad : (((h ![false, true, true, true] ^^ h ![false, true, false, false]) ^^
      (h ![false, false, true, false] ^^ h ![false, false, false, true])) = true) := by
    rw [← hh_row 0, ← hh_row 1, ← hh_row 2, ← hh_row 3] at hbad
    exact hbad
  have h3brackets :
      (((h ![false, true, true, true] ^^ h ![false, true, true, false]) ^^
          (h ![false, true, false, true] ^^ h ![false, true, false, false])) = true) ∨
      (((h ![false, true, true, false] ^^ h ![false, true, false, false]) ^^
          (h ![false, false, true, false] ^^ h ![false, false, false, false])) = true) ∨
      (((h ![false, true, false, true] ^^ h ![false, true, false, false]) ^^
          (h ![false, false, false, true] ^^ h ![false, false, false, false])) = true) := by
    generalize h ![false, true, true, true] = v1,
      h ![false, true, true, false] = v2,
      h ![false, true, false, true] = v3,
      h ![false, true, false, false] = v4,
      h ![false, false, true, false] = v5,
      h ![false, false, false, true] = v6,
      h ![false, false, false, false] = v7 at hh_bad ⊢
    cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7 <;>
      simp_all
  rcases h3brackets with hb1 | hb2 | hb3
  · exact hsquare h hh_mem hb1
  · let h₂ : (Fin 4 → Bool) → Bool := fun x => h ![x 0, x 2, x 3, x 0]
    have hh₂ : h₂ ∈ C.operations 4 := by
      convert C.minor (m := 4) (n := 4) (by decide) (by decide) hh_mem ![(0 : Fin 4), 2, 3, 0]
        using 1
      funext x; dsimp only [h₂]; congr 1; funext i; fin_cases i <;> rfl
    exact hsquare h₂ hh₂ hb2
  · let h₃ : (Fin 4 → Bool) → Bool := fun x => h ![x 0, x 2, x 0, x 3]
    have hh₃ : h₃ ∈ C.operations 4 := by
      convert C.minor (m := 4) (n := 4) (by decide) (by decide) hh_mem ![(0 : Fin 4), 2, 0, 3]
        using 1
      funext x; dsimp only [h₃]; congr 1; funext i; fin_cases i <;> rfl
    exact hsquare h₃ hh₃ hb3

/-- Preserving `evenParity4` is equivalent to `BitString.IsAffine`. -/
theorem isPolymorphism_evenParity4_iff_isAffine {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsPolymorphism f evenParity4 ↔ BitString.IsAffine f := by
  constructor
  · intro hf x y z
    have hmem : ∀ j : Fin n, ![x j, y j, z j, (x + y + z) j] ∈ evenParity4 := fun j ↦ by
      simp only [evenParity4, Set.mem_ofPred_eq, Pi.add_apply, Bool.add_eq_xor,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      cases x j <;> cases y j <;> cases z j <;> rfl
    have hres := hf (fun j ↦ ![x j, y j, z j, (x + y + z) j]) hmem
    simp only [evenParity4, Set.mem_ofPred_eq] at hres
    have hx : (fun j ↦ ![x j, y j, z j, (x + y + z) j] 0) = x := rfl
    have hy : (fun j ↦ ![x j, y j, z j, (x + y + z) j] 1) = y := rfl
    have hz : (fun j ↦ ![x j, y j, z j, (x + y + z) j] 2) = z := rfl
    have hxyz : (fun j ↦ ![x j, y j, z j, (x + y + z) j] 3) = x + y + z := rfl
    rw [hx, hy, hz, hxyz] at hres
    simp only [Bool.add_eq_xor]
    generalize f x = a, f y = b, f z = c, f (x + y + z) = d at hres ⊢
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  · intro hf a ha
    have h3 : (fun j ↦ a j 3) = (fun j ↦ a j 0) + (fun j ↦ a j 1) + (fun j ↦ a j 2) := by
      funext j
      have hj := ha j
      simp only [evenParity4, Set.mem_ofPred_eq] at hj
      simp only [Pi.add_apply, Bool.add_eq_xor]
      generalize a j 0 = b0, a j 1 = b1, a j 2 = b2, a j 3 = b3 at hj ⊢
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all
    have haff := hf (fun j ↦ a j 0) (fun j ↦ a j 1) (fun j ↦ a j 2)
    rw [← h3] at haff
    simp only [evenParity4, Set.mem_ofPred_eq, haff, Bool.add_eq_xor]
    generalize f (fun j ↦ a j 0) = b0, f (fun j ↦ a j 1) = b1, f (fun j ↦ a j 2) = b2
    cases b0 <;> cases b1 <;> cases b2 <;> rfl

end Cslib.Logic.BooleanClone
