/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification.FixedSignature
public import CslibFrontier.Foundations.TermRewriting.TermGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# The fixed unification signature in the term graph language

Use the prefix symbol numbers as graph names. Every solution over the larger
alphabet projects back to a solution over the fixed signature.

## Main definitions

* `Cslib.Complexity.TermGraphUnification.embed` translates terms, preserving argument order.

## Main results

* `unifiable_embed_iff` and `unrestrictedUnifiable_embed_iff` show that extra symbols
  in the graph language do not change solvability for either kind of substitution.
-/

public section

open Cslib.TermRewriting FirstOrder Turing.MultiTapeTM

namespace Cslib.Complexity.TermGraphUnification

open Unification (Symbol)

/-- Use the binary codes of the prefix symbols as names. The pair has code zero,
the constants have codes one and two, and variable `v` has code `v + 3`. -/
@[expose] def embed (t : Unification.Term) : TermGraph.Term (List Bool) :=
  let φ : Unification.language →ᴸ TermGraph.language (List Bool) :=
    ⟨fun {n} f => encNat (Unification.symbolCode (.inr ⟨n, f⟩)), fun {_} => Empty.elim⟩
  φ.onTerm (t.relabel fun v => encNat (Unification.symbolCode (.inl v)))

-- Recover the two constants and the binary constructor. A solution may use
-- other names or arities, but only the three embedded symbols must round-trip.
private def projectSymbol : (n : ℕ) → List Bool → Option (Symbol n)
  | 0, name => some (if name = encNat 2 then Symbol.one else Symbol.zero)
  | 2, _ => some Symbol.pair
  | _, _ => none

-- Once the unifier is applied, identifying all remaining variables preserves equality.
private def project (t : TermGraph.Term (List Bool)) : Unification.Term :=
  let image (n : ℕ) (name : List Bool) : Unification.language.Term (Fin n) :=
    match projectSymbol n name with
    | some f => .func f Language.Term.var
    | none => .func Symbol.zero Fin.elim0
  (t.substFunc (fun {n} => image n)).relabel fun _ => 0

private theorem decode_var (v : ℕ) : ofBits (encNat (v + 3)) - 3 = v := by
  rw [ofBits_encNat, Nat.add_sub_cancel]

/-- Translating both sides of a finite equation preserves and reflects unifiability,
even when a graph-language unifier uses names outside the translation. -/
theorem unifiable_embed_iff (s t : Unification.Term) :
    (⟨embed s, embed t⟩ ∈ Unifiable (TermGraph.language (List Bool)) (List Bool)) ↔
      (⟨s, t⟩ ∈ Unifiable Unification.language ℕ) := by
  constructor
  · rintro ⟨σ, hσ⟩
    let τ := fun v : ℕ => project (σ (encNat (v + 3)))
    have comm (u : Unification.Term) : project ((embed u).subst σ) = u.subst τ := by
      induction u with
      | var => rfl
      | func f ts ih =>
        cases f <;> exact congrArg (Language.Term.func _) (funext ih)
    refine ⟨τ, ?_⟩
    simpa only [IsUnifier, comm] using congrArg project hσ
  · rintro ⟨σ, hσ⟩
    let τ := fun w => embed (σ (ofBits w - 3))
    have comm (u : Unification.Term) : (embed u).subst τ = embed (u.subst σ) := by
      induction u with
      | var v => exact congrArg (embed ∘ σ) (decode_var v)
      | func f ts ih => exact congrArg (Language.Term.func _) (funext ih)
    refine ⟨τ, ?_⟩
    simpa only [IsUnifier, comm] using congrArg embed hσ

open scoped InfiniteTerm

-- Translate a solution one layer at a time, even along infinite branches.
-- A variable left in the solution or a symbol of unsupported arity can be
-- replaced by the same leaf everywhere. This preserves equality of the images.
private def mapTree {L K : Language} {α β : Type*} (leaf : β)
    (rename : (n : ℕ) → L.Functions n → Option (K.Functions n)) :
    InfiniteTerm L α → InfiniteTerm K β :=
  PFunctor.M.corec fun t =>
    match PFunctor.M.dest t with
    | .mk (.inl _) _ => .mk (.inl leaf) Fin.elim0
    | .mk (.inr ⟨n, f⟩) args =>
      match rename n f with
      | some g => .mk (.inr ⟨n, g⟩) args
      | none => .mk (.inl leaf) Fin.elim0

/-- Embedding both sides preserves and reflects unrestricted unifiability. -/
theorem unrestrictedUnifiable_embed_iff (s t : Unification.Term) :
    (⟨embed s, embed t⟩ ∈ UnrestrictedUnifiable (TermGraph.language (List Bool)) (List Bool)) ↔
      (⟨s, t⟩ ∈ UnrestrictedUnifiable Unification.language ℕ) := by
  -- Induct on the finite input terms. At each function symbol we need only one
  -- layer of the translated solution, even if the solution itself is infinite.
  constructor
  · rintro ⟨σ, hσ⟩
    let back : InfiniteTerm (TermGraph.language (List Bool)) (List Bool) →
        InfiniteTerm Unification.language ℕ := mapTree 0 projectSymbol
    let τ := fun v : ℕ => back (σ (encNat (v + 3)))
    have comm (u : Unification.Term) : back ((embed u).realize σ) = u.realize τ := by
      induction u with
      | var => rfl
      | func f ts ih =>
        unfold back mapTree
        rw [PFunctor.M.corec_def]
        cases f <;> exact congrArg (InfiniteTerm.func _) (funext ih)
    refine ⟨τ, ?_⟩
    simpa only [IsUnrestrictedUnifier, comm] using congrArg back hσ
  · rintro ⟨σ, hσ⟩
    let forward : InfiniteTerm Unification.language ℕ →
        InfiniteTerm (TermGraph.language (List Bool)) (List Bool) :=
      mapTree [] (fun n f => some (encNat (Unification.symbolCode (.inr ⟨n, f⟩))))
    let τ := fun w => forward (σ (ofBits w - 3))
    have comm (u : Unification.Term) : (embed u).realize τ = forward (u.realize σ) := by
      induction u with
      | var v => exact congrArg (forward ∘ σ) (decode_var v)
      | func f ts ih =>
        unfold forward mapTree
        rw [PFunctor.M.corec_def]
        exact congrArg (InfiniteTerm.func _) (funext ih)
    refine ⟨τ, ?_⟩
    simpa only [IsUnrestrictedUnifier, comm] using congrArg forward hσ

end Cslib.Complexity.TermGraphUnification
