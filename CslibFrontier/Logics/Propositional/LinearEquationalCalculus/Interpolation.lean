/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.LinearEquationalCalculus
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Computability.Communication.BinarySearch
import CslibFrontier.Logics.Propositional.LineProof.SemanticDerivation

/-!
# Feasible interpolation for the linear equational calculus

Let `Γ_A(x, y)` and `Γ_B(x, z)` be systems of linear equations over a finite field with `n` shared
variables `x` and private variables `y` and `z`. Krajíček's interpolation theorem for the linear
equational calculus [Krajíček, Theorem 6.3][Krajicek1997] says that a refutation of `Γ_A ∪ Γ_B`
with `k` lines gives a circuit with `k · n ^ O(1)` gates that is true on every `u` with `Γ_A(u, q)`
for some `q` and false on every `v` with `Γ_B(v, r)` for some `r`.

The proof goes through Krajíček's interpolation theorem for semantic derivations
(`Cslib.Logic.PL.IsSemanticRefutation.exists_circuit`): the sets of solutions of the lines of a
refutation, read from its first line, form a semantic refutation of the cylinders over the sets of
solutions of `Γ_A` and `Γ_B`
(`Cslib.Logic.PL.LinearEquationalCalculus.isSemanticRefutation`), and the communication complexity
of an equation over a finite `R` is small
(`Cslib.Logic.PL.LinearEquation.commComplexity_setOf_holds_le`):

* to decide whether `(u, q, r)` or `(v, q, r)` satisfies an equation, Alice sends the contribution
  of her variables to the left-hand side, an element of `R`, in `⌈log₂ |R|⌉` bits, and Bob answers;
* if exactly one of the two satisfies it, the contributions `∑ aᵢ uᵢ` and `∑ aᵢ vᵢ` of the shared
  variables differ, and binary search (`Cslib.Communication.Protocol.exists_search_append`) finds
  `i` with `uᵢ ≠ vᵢ` in `⌈log₂ n⌉ (⌈log₂ |R|⌉ + 1)` bits.

So for `t` at least `(⌈log₂ |R|⌉ + 1) · max 1 ⌈log₂ n⌉` (which is `⌈log₂ |R|⌉ + 1` at `n = 0`
under Lean's `Nat.clog 2 0 = 0` convention), a circuit with at most
`(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates interpolates
(`Cslib.Logic.PL.LinearEquationalCalculus.exists_circuit`). For fixed `R`, `2 ^ t` is polynomial
in `n`, which gives the bound of Theorem 6.3.

## Main results

* `Cslib.Logic.PL.LinearEquationalCalculus.isSemanticRefutation`: refutations of the linear
  equational calculus are semantic refutations.
* `Cslib.Logic.PL.LinearEquation.commComplexity_setOf_holds_le`: the communication complexity of a
  linear equation over a finite semiring.
* `Cslib.Logic.PL.LinearEquationalCalculus.exists_circuit`: **Krajíček's interpolation theorem for
  the linear equational calculus** [Krajíček, Theorem 6.3][Krajicek1997].

## Implementation notes

* The systems are sets of equations over `X ⊕ Y` and `X ⊕ Z`, renamed into `X ⊕ (Y ⊕ Z)` along
  `Sum.map id Sum.inl` and `Sum.map id Sum.inr` (`LinearEquation.relabel`), the layout of
  `Cslib.Logic.PL.CNF.appendShared`.
* Krajíček takes `R` a finite field; only a finite semiring in which `0 ≠ 1` is used.
* The bound is in the number of lines of the refutation, including those from `Γ_A ∪ Γ_B`.
* Theorem 6.3 is for finite fields. Over `ℚ` the source only remarks that the argument is similar
  to that for cutting planes [Krajíček, Theorem 6.4][Krajicek1997]; this case is not treated.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*, Theorem 6.3][Krajicek1997]
-/

public section

open Finset Cslib.Communication Cslib.Circuits Cslib.Logic.PL.SemanticDerivation

namespace Cslib.Logic.PL

variable {R X Y Z : Type*} [Semiring R]

namespace LinearEquationalCalculus

/-- **Refutations of the linear equational calculus are semantic refutations**
[Krajíček, proof of Theorem 6.3][Krajicek1997]. The sets of 0/1 solutions of the lines of a
refutation of `Γ_A(x, y) ∪ Γ_B(x, z)`, read from the first line, form a semantic refutation of the
cylinders over the sets of solutions of the equations of `Γ_A` and of `Γ_B`, with as many lines. -/
theorem isSemanticRefutation [Nontrivial R] {ΓA : Set (LinearEquation R (X ⊕ Y))}
    {ΓB : Set (LinearEquation R (X ⊕ Z))} {ls : List (LinearEquation R (X ⊕ (Y ⊕ Z)))}
    (h : LineProof (rules R (X ⊕ (Y ⊕ Z))) (LinearEquation.relabel (Sum.map id Sum.inl) '' ΓA ∪
      LinearEquation.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : LinearEquation.contra ∈ ls) :
    IsSemanticRefutation (initSets ((fun E => {σ | E.Holds σ}) '' ΓA)
      ((fun E => {σ | E.Holds σ}) '' ΓB)) fun j : Fin ls.reverse.length =>
        {σ | ls.reverse[j].Holds σ} := by
  refine h.toSemanticRefutation (models := fun E => {σ | E.Holds σ}) (fun E hE => ?_)
    (fun _ hr => rules_premises_length_le hr) (fun _ hr _ hp => rules_sound hr hp) hc
    LinearEquation.not_holds_contra
  rcases hE with ⟨E, hE, rfl⟩ | ⟨E, hE, rfl⟩
  · exact Or.inl ⟨_, ⟨E, hE, rfl⟩, Set.ext fun _ => by simp [leftCylinder]⟩
  · exact Or.inr ⟨_, ⟨E, hE, rfl⟩, Set.ext fun _ => by simp [rightCylinder]⟩

end LinearEquationalCalculus

namespace LinearEquation

/-! ### The communication complexity of a linear equation -/

omit [Semiring R] in
/-- Alice sends an element `m a` of a finite `R` and Bob answers: a property that depends on her
input only through `m a` is decided with `⌈log₂ |R|⌉ + 1` bits. -/
private theorem ecomplexity_decides_le_clog_succ [Fintype R] {α β : Type*} {P : α → β → Prop}
    (m : α → R) (g : R → β → Prop) (h : ∀ a b, P a b ↔ g (m a) b) (A : Set α) (B : Set β) :
    Protocol.ecomplexity (Decides P) A B ≤ (Nat.clog 2 (Fintype.card R) + 1 : ℕ) := by
  classical
  have hm : Protocol.ecomplexityFun (fun a b => decide (g (m a) b)) ≤
      (Nat.clog 2 (Fintype.card R) + 1 : ℕ) := by
    simpa using Protocol.ecomplexityFun_le_clog_card_finset_succ univ m (fun _ => mem_univ _)
      fun w b => decide (g w b)
  refine Protocol.ecomplexity_decides_le.trans (le_of_eq_of_le ?_ hm)
  congr 1 with a b : 2
  exact decide_eq_decide.2 (h a b)

/-- Task 2 of Definition 4.3 for an equation: Alice sends the contribution of `q` to the left-hand
side, and Bob decides whether `(v, q, r)` satisfies the equation. -/
private theorem ecomplexity_memRight_holds_le [Fintype R] (E : LinearEquation R (X ⊕ (Y ⊕ Z)))
    (A : Set ((X → Bool) × (Y → Bool))) (B : Set ((X → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | E.Holds σ})) A B ≤
      (Nat.clog 2 (Fintype.card R) + 1 : ℕ) := by
  refine ecomplexity_decides_le_clog_succ
    (fun a => E.lhs (Sum.elim (fun _ => false) (Sum.elim a.2 fun _ => false)))
    (fun w b => w + E.lhs (Sum.elim b.1 (Sum.elim (fun _ => false) b.2)) = E.rhs)
    (fun a b => ?_) A B
  have h := E.lhs_eq_add (σ := Sum.elim b.1 (Sum.elim a.2 b.2))
    (τ := Sum.elim (fun _ => false) (Sum.elim a.2 fun _ => false))
    (ρ := Sum.elim b.1 (Sum.elim (fun _ => false) b.2)) (by rintro (_ | _ | _) <;> simp)
  exact iff_of_eq (congrArg (· = E.rhs) h)

/-- Binary search for a shared variable on which `u` and `v` differ, when the contributions
`∑ aᵢ uᵢ` and `∑ aᵢ vᵢ` of the shared variables differ. -/
private theorem exists_search_ne [Fintype X] [Fintype R] (a : X → R) :
    ∃ p : Protocol (X → Bool) (X → Bool) (Option X),
      p.depth ≤ Nat.clog 2 (Fintype.card X) * (Nat.clog 2 (Fintype.card R) + 1) ∧
      ∀ u v, ∑ x, a x * ((u x).toNat : R) ≠ ∑ x, a x * ((v x).toNat : R) →
        ∃ i ∈ p.run u v, u i ≠ v i := by
  classical
  let f (u : X → Bool) (x : X) : R := a x * ((u x).toNat : R)
  have hcmp (l : List X) : ∃ p : Protocol (X → Bool) (X → Bool) Bool,
      p.depth ≤ Nat.clog 2 (Fintype.card R) + 1 ∧
        ∀ u v, p.run u v = true ↔ (l.map (f u)).sum ≠ (l.map (f v)).sum := by
    have h : Protocol.ecomplexityFun (fun u v => decide ((l.map (f u)).sum ≠ (l.map (f v)).sum)) ≤
        (Nat.clog 2 (Fintype.card R) + 1 : ℕ) := by
      simpa using Protocol.ecomplexityFun_le_clog_card_finset_succ univ
        (fun u => (l.map (f u)).sum) (fun _ => mem_univ _) fun w v => decide (w ≠ (l.map (f v)).sum)
    obtain ⟨p, hp, hd⟩ := Protocol.ecomplexityFun_le_iff.1 h
    exact ⟨p, hd, fun u v => by simp [hp]⟩
  obtain ⟨p, hd, hp⟩ := Protocol.exists_search_append
    (fun u v l => (l.map (f u)).sum ≠ (l.map (f v)).sum) (fun _ _ => by simp)
    (fun u v l₁ l₂ h h₁ h₂ => h (by simp [not_not.1 h₁, h₂]))
    (Fintype.card X) _ (fun l _ => hcmp l) univ.toList (by simp)
  rw [length_toList, card_univ] at hd
  refine ⟨p, hd, fun u v h => ?_⟩
  obtain ⟨i, hi, hne⟩ := hp u v (by simpa only [sum_map_toList, f] using h)
  exact ⟨i, hi, fun he => hne (by simp [f, he])⟩

/-- **The communication complexity of a linear equation**
[Krajíček, proof of Theorem 6.3][Krajicek1997]. Over a finite `R` and `n` shared variables, the
set of 0/1 solutions of an equation has communication complexity at most
`(⌈log₂ |R|⌉ + 1) · max 1 ⌈log₂ n⌉` (under Lean's `Nat.clog 2 0 = 0` convention, giving bound
`⌈log₂ |R|⌉ + 1` at `n = 0`, with `Option X` task-3 outputs where `none` is allowed when the
task-3 promise fails); the source states `O(log n)` for a fixed finite field. -/
theorem commComplexity_setOf_holds_le [Fintype X] [Fintype R]
    (E : LinearEquation R (X ⊕ (Y ⊕ Z))) :
    commComplexity {σ | E.Holds σ} ≤
      ((Nat.clog 2 (Fintype.card R) + 1) * max 1 (Nat.clog 2 (Fintype.card X)) : ℕ) := by
  have hK : ((Nat.clog 2 (Fintype.card R) + 1 : ℕ) : ℕ∞) ≤
      ((Nat.clog 2 (Fintype.card R) + 1) * max 1 (Nat.clog 2 (Fintype.card X)) : ℕ) :=
    Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (by omega))
  refine max_le (max_le ?_ ((ecomplexity_memRight_holds_le E _ _).trans hK)) ?_
  · refine (ecomplexity_decides_le_clog_succ
      (fun a => E.lhs (Sum.elim a.1 (Sum.elim a.2 fun _ => false)))
      (fun w b => w + E.lhs (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) b.2)) = E.rhs)
      (fun a b => ?_) _ _).trans hK
    have h := E.lhs_eq_add (σ := Sum.elim a.1 (Sum.elim a.2 b.2))
      (τ := Sum.elim a.1 (Sum.elim a.2 fun _ => false))
      (ρ := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) b.2))
      (by rintro (_ | _ | _) <;> simp)
    exact iff_of_eq (congrArg (· = E.rhs) h)
  · obtain ⟨p, hd, hp⟩ := exists_search_ne fun x => E.coeff (.inl x)
    refine (Protocol.ecomplexity_le_depth (p := p.comap Prod.fst Prod.fst) ?_).trans
      (Nat.cast_le.2 ?_)
    · intro a _ b _ h
      obtain ⟨i, hi, hne⟩ := hp a.1 b.1 fun he => h <| by
        change E.lhs (Sum.elim a.1 _) = E.rhs ↔ E.lhs (Sum.elim b.1 _) = E.rhs
        rw [E.lhs_sumElim a.1, E.lhs_sumElim b.1, he]
      exact ⟨i, by rwa [Protocol.run_comap], hne⟩
    · rw [Protocol.depth_comap]
      exact hd.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))

end LinearEquation

namespace LinearEquationalCalculus

/-- **Krajíček's interpolation theorem for the linear equational calculus**
[Krajíček, Theorem 6.3][Krajicek1997]. Let `ls` be a refutation of `Γ_A(x, y) ∪ Γ_B(x, z)` over a
finite semiring `R` with `0 ≠ 1` and `n` shared variables, and let
`t ≥ (⌈log₂ |R|⌉ + 1) · max 1 ⌈log₂ n⌉`. Then a circuit with at most
`(|ls| · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates is true on every `u` with `Γ_A(u, q)` for some `q`
and false on every `v` with `Γ_B(v, r)` for some `r`. For fixed `R` this is the bound
`|ls| · n ^ O(1)` of Theorem 6.3, which takes `R` a finite field. -/
theorem exists_circuit [Fintype R] [Nontrivial R] {n : ℕ} {ΓA : Set (LinearEquation R (Fin n ⊕ Y))}
    {ΓB : Set (LinearEquation R (Fin n ⊕ Z))}
    {ls : List (LinearEquation R (Fin n ⊕ (Y ⊕ Z)))}
    (h : LineProof (rules R (Fin n ⊕ (Y ⊕ Z))) (LinearEquation.relabel (Sum.map id Sum.inl) '' ΓA ∪
      LinearEquation.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : LinearEquation.contra ∈ ls) {t : ℕ}
    (ht : (Nat.clog 2 (Fintype.card R) + 1) * max 1 (Nat.clog 2 n) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Boolean.interpretation v 0 = false := by
  have hmem : Nat.clog 2 (Fintype.card R) + 1 ≤ t :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans ht
  have hsearch : Nat.clog 2 n * (Nat.clog 2 (Fintype.card R) + 1) ≤ t :=
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _)) ht
  obtain ⟨C, hsize, hU, hV⟩ := (isSemanticRefutation h hc).exists_circuit (t := t)
    (fun _ => (LinearEquation.ecomplexity_memRight_holds_le _ _ _).trans (Nat.cast_le.2 hmem))
    (fun _ S hS _ => by
      obtain ⟨E, -, rfl⟩ := hS
      obtain ⟨p, hd, hp⟩ := LinearEquation.exists_search_ne fun x => E.coeff (.inl x)
      refine (Protocol.ecomplexity_le_depth (p := p.comap Prod.fst Prod.fst) ?_).trans
        (Nat.cast_le.2 ?_)
      · intro a _ b _ h₁ h₂
        obtain ⟨i, hi, hne⟩ := hp a.1 b.1 fun he => h₂ <| by
          change E.lhs (Sum.elim b.1 a.2) = E.rhs
          rw [E.lhs_sumElim b.1, ← he, ← E.lhs_sumElim a.1]
          exact h₁
        exact ⟨i, by rwa [Protocol.run_comap], differsAt_iff.2 hne⟩
      · rw [Protocol.depth_comap]
        exact hd.trans (by rwa [Fintype.card_fin]))
  rw [List.length_reverse] at hsize
  exact ⟨C, hsize, fun u q hq => hU u q (by simpa [Models] using hq),
    fun v r hr => hV v r (by simpa [Models] using hr)⟩

end LinearEquationalCalculus

end Cslib.Logic.PL
