/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Foundations.Data.Polynomial.Countable

/-!
# There are countably many problems in `BPP`

Each problem in `BPP enc` is determined by a polynomial random-bit bound `p : Polynomial ℕ` and a
polynomial-time verifier `V : α × List Bool → Bool`, which determines a decidable predicate on
`α × List Bool`. Since both `Polynomial ℕ` and the decidable languages are countable, `BPP enc`
is countable (`Cslib.Complexity.countable_BPP`), and diagonalization yields a bit-string language
outside `BPP encBits` (`Cslib.Complexity.exists_not_mem_BPP`).

## Main results

* `Cslib.Complexity.countable_BPP`: there are countably many problems in `BPP enc`.
* `Cslib.Complexity.exists_not_mem_BPP`: there exists a language over bit strings outside
  `BPP encBits`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **There are countably many problems in `BPP enc`.** -/
theorem countable_BPP {α : Type} (enc : α ↪ List Bool) : (BPP enc).Countable := by
  let Verif := { f : α × List Bool → Bool //
    ComputableInPolyTime f (encProd enc encBits) encBool }
  have hVerif : Countable Verif := by
    let Dec := { A : Set (α × List Bool) // IsDecidable A (encProd enc encBits) }
    have : Countable Dec := (countable_setOf_isDecidable (encProd enc encBits)).to_subtype
    have hinj : Function.Injective (fun f : Verif =>
        (⟨{ p | f.val p = true }, by
          obtain ⟨t, sp, _, _, h⟩ := f.property
          exact isDecidable_iff.mpr ⟨f.val, h.isComputable, fun _ => Iff.rfl⟩⟩ : Dec)) := by
      intro f g hfg
      apply Subtype.ext
      funext p
      have hiff : f.val p = true ↔ g.val p = true := by
        simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp (congrArg Subtype.val hfg) p
      cases hf : f.val p <;> cases hg : g.val p <;> simp_all
    exact hinj.countable
  let decode : Polynomial ℕ × Verif → Set α :=
    fun ⟨p, V⟩ => { a | BoundedErrorAt enc p V.val a true }
  refine (Set.countable_range decode).mono fun A hA => ?_
  obtain ⟨p, V, hV, hdec⟩ := mem_BPP.mp hA
  refine ⟨(p, ⟨V, hV⟩), Set.ext fun a => ?_⟩
  simp only [decode, Set.mem_ofPred_eq]
  refine ⟨fun htrue => ?_, (hdec a).1⟩
  by_contra ha
  have hfalse := (hdec a).2 ha
  rw [boundedErrorAt_true_iff] at htrue
  rw [boundedErrorAt_false_iff] at hfalse
  have hpos : 0 < 2 ^ p.eval (enc a).length := pow_pos two_pos _
  omega

/-- Unconditionally, there exists a language over bit strings outside `BPP encBits`. -/
theorem exists_not_mem_BPP : ∃ L : Set (List Bool), L ∉ BPP encBits := by
  by_contra h
  push Not at h
  have : Countable (Set.univ : Set (Set (List Bool))) :=
    ((countable_BPP encBits).mono fun L _ => h L).to_subtype
  have : Countable (Set (List Bool)) := Countable.of_equiv _ (Equiv.Set.univ _)
  obtain ⟨e, he⟩ := exists_surjective_nat (Set (List Bool))
  obtain ⟨n, hn⟩ := he { w | w ∉ e w.length }
  have hmem : List.replicate n true ∈ ({ w | w ∉ e w.length } : Set (List Bool)) ↔
      List.replicate n true ∉ e n := by simp
  rw [hn] at hmem
  exact iff_not_self hmem

end Cslib.Complexity
