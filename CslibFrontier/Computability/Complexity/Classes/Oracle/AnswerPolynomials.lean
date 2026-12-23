/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Languages.Probabilistic.QueriesWith.Basic

/-!
# Oracle programs answered by low-degree polynomials

Run an oracle program against replies determined by an assignment `x : ι → Bool`: the request `q`
is answered by `enc q (ans x q)`, where `ans x q` is a Boolean value that depends on `x`. If the
indicator of each answer, `x ↦ bitVal R (ans x q)`, is a polynomial of degree at most `s` in `x`
over a commutative ring `R`, and the program makes at most `T` requests, then any function of its
result into `R` is a polynomial of degree at most `T * s`
(`Cslib.Complexity.exists_mem_lowDegree_interpret`). It is enough that the bound on the number of
requests, and that all of them are good, hold on the assignments of a set `S`: the polynomial then
agrees with the result on `S`. The degree bound on the answers to good requests holds for all
assignments. This is the passage from machines to polynomials of the proof that
`⊕P^{PP^A} ⊄ PP^{⊕P^A}` relative to an oracle `A`, where the answers are the parities of counts of
accepting runs of a nondeterministic oracle machine, themselves polynomials of degree at most the
running time of that machine.

## Main results

* `Cslib.Complexity.exists_mem_lowDegree_interpret`: the indicator of a Boolean function of the
  result of a program answered by polynomials of degree `s` agrees on `S` with a polynomial of
  degree `T * s`.

## References

* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder
  For*][Fortnow2026Oracle], Section 4.3, Lemma 4.4 (p. 20), the part "The whole computation"
-/

public section

namespace Cslib.Complexity

open Cslib.BitString OracleComp

variable {R : Type*} [CommRing R] {ι : Type*} {Q : Type} {spec : OracleSpec.{0, 0} Q}

private theorem queriesWith_liftBind' {α : Type} (answer : (q : Q) → spec q) (q : Q)
    (cont : spec q → OracleComp spec α) :
    queriesWith answer ((PFunctor.FreeM.lift q).bind cont) =
      q :: queriesWith answer (cont (answer q)) :=
  rfl

private theorem interpret_liftBind' {α : Type} (answer : (q : Q) → spec q) (q : Q)
    (cont : spec q → OracleComp spec α) :
    interpret (m := Id) answer ((PFunctor.FreeM.lift q).bind cont) =
      interpret (m := Id) answer (cont (answer q)) :=
  rfl

/-- **Polynomial passage for programs.** A program is run on each assignment `x` of a set `S`, the
request `q` being answered by `enc q (ans x q)`. On every assignment of `S` it makes at most `T`
requests, all in `Good`, and the indicator of the answer to a good request is a polynomial of
degree at most `s`. Then any function `g` of the result into the ring agrees on `S` with a
polynomial of degree at most `T * s`. -/
theorem exists_mem_lowDegree_interpret {α : Type} (enc : (q : Q) → Bool → spec q)
    (ans : (ι → Bool) → Q → Bool) (Good : Q → Prop) (s : ℕ)
    (hgood : ∀ q, Good q → (fun x => bitVal R (ans x q)) ∈ lowDegree R ι s)
    (g : α → R) (c : OracleComp spec α) :
    ∀ (T : ℕ) (S : Set (ι → Bool)),
      (∀ x ∈ S, (queriesWith (fun q => enc q (ans x q)) c).length ≤ T ∧
        ∀ q ∈ queriesWith (fun q => enc q (ans x q)) c, Good q) →
      ∃ P ∈ lowDegree R ι (T * s), ∀ x ∈ S,
        P x = g (interpret (m := Id) (fun q => enc q (ans x q)) c) := by
  induction c using PFunctor.FreeM.induction with
  | pure b =>
    intro T S _
    exact ⟨fun _ => g b, const_mem_lowDegree _ _, fun _ _ => rfl⟩
  | lift_bind q cont ih =>
    intro T S hS
    by_cases hne : ∃ x₀, x₀ ∈ S
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨hlen₀, hgood₀⟩ := hS x₀ hx₀
      rw [queriesWith_liftBind', List.length_cons] at hlen₀
      obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
      have hq : Good q := hgood₀ q (by rw [queriesWith_liftBind']; exact List.mem_cons_self)
      have hp := hgood q hq
      have hside : ∀ b : Bool, ∃ P ∈ lowDegree R ι (T' * s), ∀ x ∈ S, ans x q = b →
          P x = g (interpret (m := Id) (fun q' => enc q' (ans x q')) (cont (enc q b))) :=
        fun b => by
        obtain ⟨P, hP, hagree⟩ := ih (enc q b) T' {x | x ∈ S ∧ ans x q = b} fun x ⟨hxS, hxb⟩ => by
          obtain ⟨hlen, hgoodx⟩ := hS x hxS
          rw [queriesWith_liftBind', List.length_cons, hxb] at hlen
          refine ⟨by omega, fun q' hq' => hgoodx q' ?_⟩
          rw [queriesWith_liftBind', hxb]
          exact List.mem_cons_of_mem _ hq'
        exact ⟨P, hP, fun x hxS hxb => by rw [hagree x ⟨hxS, hxb⟩]⟩
      obtain ⟨P₁, hP₁, hagree₁⟩ := hside true
      obtain ⟨P₀, hP₀, hagree₀⟩ := hside false
      have hdeg : (T' + 1) * s = s + T' * s := by ring
      refine ⟨(fun x => bitVal R (ans x q)) * P₁ + (1 - fun x => bitVal R (ans x q)) * P₀, ?_,
        fun x hxS => ?_⟩
      · rw [hdeg]
        exact add_mem (mul_mem_lowDegree hp hP₁) (mul_mem_lowDegree (one_sub_mem_lowDegree hp) hP₀)
      · rw [interpret_liftBind']
        cases hb : ans x q
        · simp [bitVal, hb, hagree₀ x hxS hb]
        · simp [bitVal, hb, hagree₁ x hxS hb]
    · refine ⟨0, zero_mem _, fun x hx => absurd ⟨x, hx⟩ hne⟩

end Cslib.Complexity
