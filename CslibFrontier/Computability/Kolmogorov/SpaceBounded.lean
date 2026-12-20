/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace

/-!
# Space-Bounded and Conditional Space-Bounded Kolmogorov Complexity (`C^s(x)` and `C^s(x | y)`)

Extending the universal multi-tape description method `DescriptionMethod.universalTM` and its
conditional counterpart `condUniversalTM`, this module restricts execution to runs whose visited
work-tape cells (`Turing.MultiTapeTM.Universal.simSpace`) remain within a budget `s`.
Because visited space stabilizes once a machine halts, the space-restricted runner is monotone in
the step count and defines genuine description methods `spaceUniversalTM s` and
`condSpaceUniversalTM s y`, yielding the space-bounded complexities `spaceBounded` (`C^s(x)`) and
`condSpaceBounded` (`C^s(x | y)`) ([Hartmanis1983], [LiVitanyi2019]).

## Main definitions

* `Cslib.Kolmogorov.DescriptionMethod.universalTMRunForSpace`: clocked space-budgeted execution.
* `Cslib.Kolmogorov.DescriptionMethod.spaceUniversalTM`,
  `Cslib.Kolmogorov.DescriptionMethod.condSpaceUniversalTM`: unconditional and conditional
  space-bounded universal multi-tape description methods.
* `Cslib.Kolmogorov.DescriptionMethod.spaceClock`: configuration-count step bound sufficient for
  any halting computation within `s` visited work-tape cells.
* `Cslib.Kolmogorov.spaceBounded`, `Cslib.Kolmogorov.condSpaceBounded`: unconditional and
  conditional space-bounded Kolmogorov complexity `C^s(x)` and `C^s(x | y)`.
* `Cslib.Kolmogorov.condSpaceTargetSet`: explicit computable `Finset` of all `n`-bit strings `x`
  with `condSpaceBounded s x y ≤ k`.

## Main results

* `Cslib.Kolmogorov.DescriptionMethod.spaceUniversalTM_produces_iff_spaceClock`,
  `Cslib.Kolmogorov.DescriptionMethod.condSpaceUniversalTM_produces_iff_spaceClock`:
  configuration-count clock equivalence showing space-bounded production is decidable.
* `Cslib.Kolmogorov.DescriptionMethod.exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM`,
  `Cslib.Kolmogorov.DescriptionMethod.exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM`:
  exact space-preserving simulation of every finite-state binary multi-tape Turing machine.
* `Cslib.Kolmogorov.exists_spaceBounded_le_of_computableInSpace`,
  `Cslib.Kolmogorov.exists_condSpaceBounded_le_of_computableInSpace`: unconditional and conditional
  invariance for functions computable in bounded space.
* `Cslib.Kolmogorov.exists_spaceBounded_zero_le_length_add`,
  `Cslib.Kolmogorov.exists_condSpaceBounded_self_le`,
  `Cslib.Kolmogorov.exists_condSpaceBounded_le_length_add`: zero-space literal and linear-space
  conditional upper bounds.
* `Cslib.Kolmogorov.spaceBounded_antitone`, `Cslib.Kolmogorov.condSpaceBounded_antitone`,
  `Cslib.Kolmogorov.plain_le_spaceBounded`, `Cslib.Kolmogorov.condPlain_le_condSpaceBounded`,
  `Cslib.Kolmogorov.iInf_spaceBounded`, `Cslib.Kolmogorov.iInf_condSpaceBounded`:
  monotonicity in space and convergence to plain unconditional and conditional complexity.
* `Cslib.Kolmogorov.decidableSpaceBoundedLe`, `Cslib.Kolmogorov.decidableCondSpaceBoundedLe`:
  decidability of the threshold predicates `C^s(x) ≤ k` and `C^s(x | y) ≤ k` via `spaceClock`.
* `Cslib.Kolmogorov.encard_setOf_spaceBounded_lt`,
  `Cslib.Kolmogorov.encard_setOf_condSpaceBounded_lt`,
  `Cslib.Kolmogorov.exists_length_eq_forall_le_spaceBounded`,
  `Cslib.Kolmogorov.exists_length_eq_forall_le_condSpaceBounded`,
  `Cslib.Kolmogorov.mem_condSpaceTargetSet_iff`, `Cslib.Kolmogorov.card_condSpaceTargetSet_lt`:
  counting, incompressibility, and computable target-set bounds.

## References

* [J. Hartmanis, *Generalized Kolmogorov Complexity and the Structure of Feasible
  Computations*][Hartmanis1983]
* [M. Li, P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
-/

public section

namespace Cslib.Kolmogorov

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Cslib.BitString

namespace DescriptionMethod

/-- Clocked evaluation of a binary program `p` under `universalTM` for `t` steps, succeeding only
when the simulated multi-tape machine visits at most `s` work-tape cells up to step `t`. -/
def universalTMRunForSpace (s : ℕ) (p : List Bool) (t : ℕ) : Option (List Bool) :=
  if simSpace (decodeDesc (undelimit p)) ((dropDelimited p).map eBit) t ≤ s then
    universalTMRunFor p t
  else
    none

/-- Membership in `universalTMRunForSpace s p t` unpacks into the visited-space bound and
membership in `universalTMRunFor p t`. -/
theorem mem_universalTMRunForSpace_iff {s : ℕ} {p x : List Bool} {t : ℕ} :
    x ∈ universalTMRunForSpace s p t ↔
      simSpace (decodeDesc (undelimit p)) ((dropDelimited p).map eBit) t ≤ s ∧
        x ∈ universalTMRunFor p t := by
  unfold universalTMRunForSpace
  split_ifs with hsp <;> simp [hsp]

/-- Running `universalTMRunForSpace` for `0` steps always returns `none`. -/
@[simp]
theorem universalTMRunForSpace_zero (s : ℕ) (p : List Bool) :
    universalTMRunForSpace s p 0 = none := by
  simp [universalTMRunForSpace]

/-- Step monotonicity of `universalTMRunForSpace`: once the simulated machine halts within space
`s`, both its output and its visited work-tape cells remain fixed at all later steps. -/
theorem universalTMRunForSpace_mono (s : ℕ) (p : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {x : List Bool} (h : x ∈ universalTMRunForSpace s p t₁) :
    x ∈ universalTMRunForSpace s p t₂ := by
  obtain ⟨hsp, hrun⟩ := mem_universalTMRunForSpace_iff.mp h
  have hstate := Option.isNone_iff_eq_none.mp (mem_universalTMRunFor_iff_simulate.mp hrun).1
  exact mem_universalTMRunForSpace_iff.mpr
    ⟨(simSpace_eq_of_state_eq_none _ _ hstate ht).symm ▸ hsp, universalTMRunFor_mono p ht hrun⟩

/-- Monotonicity of `universalTMRunForSpace` in the space budget `s`. -/
theorem universalTMRunForSpace_mono_space {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (p : List Bool) (t : ℕ)
    {x : List Bool} (h : x ∈ universalTMRunForSpace s₁ p t) :
    x ∈ universalTMRunForSpace s₂ p t :=
  let ⟨hsp, hrun⟩ := mem_universalTMRunForSpace_iff.mp h
  mem_universalTMRunForSpace_iff.mpr ⟨hsp.trans hs, hrun⟩

/-- The space-bounded universal multi-tape Turing machine description method at work-space budget
`s`: a program `p` outputs `x` if its described multi-tape machine halts with output `x` while
visiting at most `s` work-tape cells. -/
def spaceUniversalTM (s : ℕ) : DescriptionMethod (List Bool) where
  run p := ⟨universalTMRunForSpace s p, fun t _ hx => universalTMRunForSpace_mono s p t.le_succ hx⟩

@[simp]
theorem spaceUniversalTM_runFor (s : ℕ) (p : List Bool) (t : ℕ) :
    ((spaceUniversalTM s).run p).runFor t = universalTMRunForSpace s p t := by
  rfl

/-- The conditional space-bounded universal multi-tape description method at work-space budget `s`
and condition string `y`. -/
def condSpaceUniversalTM (s : ℕ) (y : List Bool) : DescriptionMethod (List Bool) where
  run p := (spaceUniversalTM s).run (condUniversalTMProgram p y)

@[simp]
theorem condSpaceUniversalTM_runFor (s : ℕ) (y p : List Bool) (t : ℕ) :
    ((condSpaceUniversalTM s y).run p).runFor t =
      universalTMRunForSpace s (condUniversalTMProgram p y) t := by
  rfl

/-- Production under `spaceUniversalTM s` is equivalent to halting under `universalTM` at some step
within `s` visited work-tape cells. -/
theorem spaceUniversalTM_produces_iff {s : ℕ} {p x : List Bool} :
    (spaceUniversalTM s).Produces p x ↔
      ∃ t : ℕ, simSpace (decodeDesc (undelimit p)) ((dropDelimited p).map eBit) t ≤ s ∧
        x ∈ universalTMRunFor p t := by
  simp only [produces_iff_exists_mem_runFor, spaceUniversalTM_runFor,
    mem_universalTMRunForSpace_iff]

/-- Production under `condSpaceUniversalTM s y` is equivalent to halting under `condUniversalTM y`
at some step within `s` visited work-tape cells. -/
theorem condSpaceUniversalTM_produces_iff {s : ℕ} {y p x : List Bool} :
    (condSpaceUniversalTM s y).Produces p x ↔
      ∃ t : ℕ,
        simSpace (decodeDesc (undelimit (condUniversalTMProgram p y)))
          ((dropDelimited (condUniversalTMProgram p y)).map eBit) t ≤ s ∧
        x ∈ condUniversalTMRunFor p y t := by
  simp only [produces_iff_exists_mem_runFor, condSpaceUniversalTM_runFor,
    mem_universalTMRunForSpace_iff, condUniversalTMRunFor]

/-- **Configuration-count clock for space-bounded universal execution:** any simulation of program
`p` within `s` visited work-tape cells that ever halts must already halt within `spaceClock s p`
steps. -/
def spaceClock (s : ℕ) (p : List Bool) : ℕ :=
  let d := decodeDesc (undelimit p)
  2 ^ (cfgSpaceBound (descLen d) ((dropDelimited p).map eBit).length d.tapes s + 1)

/-- **Clocked characterization of space-bounded production:** `spaceUniversalTM s` produces `x`
from `p` if and only if it produces `x` by step `spaceClock s p`. -/
theorem spaceUniversalTM_produces_iff_spaceClock {s : ℕ} {p x : List Bool} :
    (spaceUniversalTM s).Produces p x ↔ x ∈ universalTMRunForSpace s p (spaceClock s p) := by
  refine ⟨fun h => ?_, fun h =>
    spaceUniversalTM_produces_iff.mpr ⟨_, mem_universalTMRunForSpace_iff.mp h⟩⟩
  obtain ⟨t, hsp, hrun⟩ := spaceUniversalTM_produces_iff.mp h
  obtain ⟨out, hout, rfl⟩ := mem_universalTMRunFor_iff.mp hrun
  obtain ⟨t₀, ht₀_le, ht₀_sp, ht₀_eq⟩ := exists_simSpace_le_and_universal_le_two_pow
    (decodeDesc (undelimit p)) ((dropDelimited p).map eBit) hsp
    (show (simulate _ _ t).2 = true by rw [hout]) le_rfl
  exact universalTMRunForSpace_mono s p ht₀_le
    (mem_universalTMRunForSpace_iff.mpr
      ⟨ht₀_sp, mem_universalTMRunFor_iff.mpr ⟨out, ht₀_eq.trans hout, rfl⟩⟩)

/-- **Clocked characterization of conditional space-bounded production:** `condSpaceUniversalTM s y`
produces `x` from `p` if and only if `condUniversalTMProgram p y` produces `x` within `s` visited
cells by step `spaceClock s (condUniversalTMProgram p y)`. -/
theorem condSpaceUniversalTM_produces_iff_spaceClock {s : ℕ} {y p x : List Bool} :
    (condSpaceUniversalTM s y).Produces p x ↔
      x ∈ universalTMRunForSpace s (condUniversalTMProgram p y)
        (spaceClock s (condUniversalTMProgram p y)) :=
  spaceUniversalTM_produces_iff_spaceClock

private theorem spaceUniversalTM_produces_delimit_eDesc {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {t s : ℕ} {w x : List Bool}
    (hcomp : tm.ComputesInTimeAndSpace w x t s) :
    (spaceUniversalTM s).Produces
      (delimit (eDesc (desc ((Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding)
        eBit tm)) ++ w) x := by
  refine spaceUniversalTM_produces_iff.mpr ⟨t, ?_, ?_⟩
  · simp only [undelimit_delimit_append, decodeDesc_eDesc, dropDelimited_delimit_append,
      simSpace_desc]
    exact hcomp.2.2 (MultiTapeNTM.ComputationPath.ofDeterministic tm w t)
  · rw [universalTMRunFor_delimit_eDesc_append]
    exact (mem_ofMultiTapeTM_runFor_iff (tm := tm)).mpr ⟨hcomp.2.1, hcomp.1⟩

/-- **Space-preserving simulation of binary `MultiTapeTM`:** for every finite-state binary
multi-tape Turing machine `tm`, there is a constant `c` such that whenever `tm` computes `x` from
`w` within `t` steps and `s` work-tape cells, `spaceUniversalTM s` describes `x` by a program of
length at most `w.length + c`. -/
theorem exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (t s : ℕ) (w x : List Bool),
      tm.ComputesInTimeAndSpace w x t s →
        (spaceUniversalTM s).ecomplexity x ≤ (w.length + c : ℕ) := by
  have := Fintype.ofFinite State
  let hdr := delimit (eDesc (desc ((Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding)
    eBit tm))
  refine ⟨hdr.length, fun t s w x hcomp =>
    (ecomplexity_le_length (spaceUniversalTM_produces_delimit_eDesc tm hcomp)).trans ?_⟩
  rw [List.length_append, Nat.add_comm]

/-- **Space-preserving conditional simulation of binary `MultiTapeTM`:** for every finite-state
binary multi-tape Turing machine `tm`, there is a constant `c` such that whenever `tm` computes `x`
on `encProd encBits encBits (w, y)` within `t` steps and `s` work-tape cells,
`condSpaceUniversalTM s y` describes `x` by a program of length at most `w.length + c`. -/
theorem exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM {k : ℕ} {State : Type}
    [Finite State] (tm : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (t s : ℕ) (w y x : List Bool),
      tm.ComputesInTimeAndSpace (encProd encBits encBits (w, y)) x t s →
        (condSpaceUniversalTM s y).ecomplexity x ≤ (w.length + c : ℕ) := by
  have := Fintype.ofFinite State
  let hdr := delimit (eDesc (desc ((Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding)
    eBit tm))
  refine ⟨hdr.length, fun t s w y x hcomp => (ecomplexity_le_length (p := hdr ++ w) ?_).trans ?_⟩
  · simpa only [condSpaceUniversalTM, Produces, condUniversalTMProgram, hdr,
      undelimit_delimit_append, dropDelimited_delimit_append] using
      spaceUniversalTM_produces_delimit_eDesc tm hcomp
  · rw [List.length_append, Nat.add_comm]

end DescriptionMethod

open DescriptionMethod

/-- Space-bounded Kolmogorov complexity `C^s(x)` of a binary string `x` at work-space budget `s`,
taking values in `ℕ∞` ([Hartmanis1983], [LiVitanyi2019]). -/
@[expose] noncomputable def spaceBounded (s : ℕ) (x : List Bool) : ℕ∞ :=
  (spaceUniversalTM s).ecomplexity x

/-- Conditional space-bounded Kolmogorov complexity `C^s(x | y)` of `x` given `y` at work-space
budget `s`, taking values in `ℕ∞` ([Hartmanis1983], [LiVitanyi2019]). -/
@[expose] noncomputable def condSpaceBounded (s : ℕ) (x y : List Bool) : ℕ∞ :=
  (condSpaceUniversalTM s y).ecomplexity x

/-- Threshold characterization of `spaceBounded`: `C^s(x) ≤ k` iff some program of length at most
`k` outputs `x` while visiting at most `s` work-tape cells. -/
theorem spaceBounded_le_natCast_iff {s : ℕ} {x : List Bool} {k : ℕ} :
    spaceBounded s x ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧
        ∃ t : ℕ, simSpace (decodeDesc (undelimit p)) ((dropDelimited p).map eBit) t ≤ s ∧
          x ∈ universalTMRunFor p t := by
  simp only [spaceBounded, ecomplexity_le_natCast_iff, spaceUniversalTM_produces_iff]

/-- Threshold characterization of `condSpaceBounded`: `C^s(x | y) ≤ k` iff some program of length
at most `k` outputs `x` given `y` while visiting at most `s` work-tape cells. -/
theorem condSpaceBounded_le_natCast_iff {s : ℕ} {x y : List Bool} {k : ℕ} :
    condSpaceBounded s x y ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧
        ∃ t : ℕ,
          simSpace (decodeDesc (undelimit (condUniversalTMProgram p y)))
            ((dropDelimited (condUniversalTMProgram p y)).map eBit) t ≤ s ∧
          x ∈ condUniversalTMRunFor p y t := by
  simp only [condSpaceBounded, ecomplexity_le_natCast_iff, condSpaceUniversalTM_produces_iff]

/-- Antitonicity of `spaceBounded` in the space budget `s`. -/
theorem spaceBounded_antitone (x : List Bool) : Antitone (spaceBounded · x) := fun _ _ hs =>
  le_iInf₂ fun p hp => ecomplexity_le_length <|
    let ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hp
    produces_iff_exists_mem_runFor.mpr ⟨t, universalTMRunForSpace_mono_space hs p t ht⟩

/-- Antitonicity of `condSpaceBounded` in the space budget `s`. -/
theorem condSpaceBounded_antitone (x y : List Bool) : Antitone (condSpaceBounded · x y) :=
  fun _ _ hs => le_iInf₂ fun p hp => ecomplexity_le_length <|
    let ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hp
    produces_iff_exists_mem_runFor.mpr
      ⟨t, universalTMRunForSpace_mono_space hs (condUniversalTMProgram p y) t ht⟩

/-- Dropping the space budget cannot increase unconditional complexity: `C(x) ≤ C^s(x)`. -/
theorem plain_le_spaceBounded (s : ℕ) (x : List Bool) : plain x ≤ spaceBounded s x :=
  le_iInf₂ fun _ hp => ecomplexity_le_length <|
    let ⟨t, _, hrun⟩ := spaceUniversalTM_produces_iff.mp hp
    produces_iff_exists_mem_runFor.mpr ⟨t, hrun⟩

/-- Dropping the space budget cannot increase conditional complexity: `C(x | y) ≤ C^s(x | y)`. -/
theorem condPlain_le_condSpaceBounded (s : ℕ) (x y : List Bool) :
    condPlain x y ≤ condSpaceBounded s x y :=
  le_iInf₂ fun _ hp => ecomplexity_le_length <|
    let ⟨t, _, hrun⟩ := condSpaceUniversalTM_produces_iff.mp hp
    produces_iff_exists_mem_runFor.mpr ⟨t, hrun⟩

/-- A sufficiently large space budget attains the plain unconditional complexity. -/
theorem exists_spaceBounded_eq_plain (x : List Bool) :
    ∃ s : ℕ, spaceBounded s x = plain x := by
  obtain ⟨p, hprod, hlen⟩ := exists_length_eq_ecomplexity (plain_ne_top x)
  obtain ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hprod
  exact ⟨_, le_antisymm
    (hlen ▸ ecomplexity_le_length (spaceUniversalTM_produces_iff.mpr ⟨t, le_rfl, ht⟩))
    (plain_le_spaceBounded _ x)⟩

/-- Plain Kolmogorov complexity is the infimum of space-bounded complexities. -/
theorem iInf_spaceBounded (x : List Bool) :
    (⨅ s : ℕ, spaceBounded s x) = plain x := by
  obtain ⟨s, hs⟩ := exists_spaceBounded_eq_plain x
  exact le_antisymm (hs ▸ iInf_le _ s) (le_iInf (plain_le_spaceBounded · x))

/-- A sufficiently large space budget attains the plain conditional complexity. -/
theorem exists_condSpaceBounded_eq_condPlain (x y : List Bool) :
    ∃ s : ℕ, condSpaceBounded s x y = condPlain x y := by
  obtain ⟨p, hprod, hlen⟩ := exists_length_eq_ecomplexity (condPlain_ne_top x y)
  obtain ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hprod
  exact ⟨_, le_antisymm
    (hlen ▸ ecomplexity_le_length (condSpaceUniversalTM_produces_iff.mpr ⟨t, le_rfl, ht⟩))
    (condPlain_le_condSpaceBounded _ x y)⟩

/-- Plain conditional complexity is the infimum of conditional space-bounded complexities. -/
theorem iInf_condSpaceBounded (x y : List Bool) :
    (⨅ s : ℕ, condSpaceBounded s x y) = condPlain x y := by
  obtain ⟨s, hs⟩ := exists_condSpaceBounded_eq_condPlain x y
  exact le_antisymm (hs ▸ iInf_le _ s) (le_iInf (condPlain_le_condSpaceBounded · x y))

/-- **Space-bounded invariance for `ComputableInSpaceWithOutput`:** if `f : List Bool → List Bool`
is
computable in space `O(S)`, then there exist constants `c_s` and `c_p` such that for every `w`,
`C^{c_s (S w + 1)}(f w) ≤ |w| + c_p`. -/
theorem exists_spaceBounded_le_of_computableInSpace {f : List Bool → List Bool}
    {S : List Bool → ℕ} (hf : ComputableInSpaceWithOutput f encBits encBits S) :
    ∃ (c_s c_p : ℕ), ∀ w : List Bool,
      spaceBounded (c_s * (S w + 1)) (f w) ≤ (w.length + c_p : ℕ) := by
  obtain ⟨tf, c_s, ⟨k, State, hfin, tm, htm⟩, _⟩ := hf
  obtain ⟨c_p, hsim⟩ := exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM tm
  exact ⟨c_s, c_p, fun w => hsim (tf w) (c_s * (S w + 1)) w (f w) (htm w)⟩

/-- **Space-bounded conditional invariance for `ComputableInSpaceWithOutput`:** if
`F : List Bool × List Bool → List Bool` is computable in space `O(S)`, then there exist constants
`c_s` and `c_p` such that for all `w` and `y`,
`C^{c_s (S (w, y) + 1)}(F (w, y) | y) ≤ |w| + c_p`. -/
theorem exists_condSpaceBounded_le_of_computableInSpace
    {F : List Bool × List Bool → List Bool} {S : List Bool × List Bool → ℕ}
    (hF : ComputableInSpaceWithOutput F (encProd encBits encBits) encBits S) :
    ∃ (c_s c_p : ℕ), ∀ (w y : List Bool),
      condSpaceBounded (c_s * (S (w, y) + 1)) (F (w, y)) y ≤ (w.length + c_p : ℕ) := by
  obtain ⟨tF, c_s, ⟨k, State, hfin, tm, htm⟩, _⟩ := hF
  obtain ⟨c_p, hsim⟩ := exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM tm
  exact ⟨c_s, c_p, fun w y => hsim (tF (w, y)) (c_s * (S (w, y) + 1)) w y (F (w, y)) (htm (w, y))⟩

/-- **Zero-space unconditional upper bound:** every binary string `x` can be printed with zero
visited work-tape cells by a program of length at most `|x| + O(1)`. -/
theorem exists_spaceBounded_zero_le_length_add :
    ∃ c : ℕ, ∀ x : List Bool, spaceBounded 0 x ≤ (x.length + c : ℕ) := by
  obtain ⟨k, State, hfin, tm, htm⟩ :=
    MultiTapeTM.computableInTimeAndSpace_id (enc := Function.Embedding.refl (List Bool))
  obtain ⟨c, hsim⟩ := exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM tm
  exact ⟨c, fun x => hsim (x.length + 1) 0 x x (htm x)⟩

/-- Every string has finite unconditional space-bounded complexity at every space budget `s`. -/
theorem spaceBounded_ne_top (s : ℕ) (x : List Bool) : spaceBounded s x ≠ ⊤ := by
  obtain ⟨c, hc⟩ := exists_spaceBounded_zero_le_length_add
  exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := x.length + c))
    ((spaceBounded_antitone x (Nat.zero_le s)).trans (hc x))

/-- **Space-bounded self-conditioning (`C^{O(|y|)}(y | y) ≤ O(1)`):** every string has constant
conditional complexity given itself within linear work space. -/
theorem exists_condSpaceBounded_self_le :
    ∃ (c_s c_p : ℕ), ∀ y : List Bool,
      condSpaceBounded (c_s * (y.length + 2)) y y ≤ c_p := by
  obtain ⟨c_s, c_p, hbound⟩ :=
    exists_condSpaceBounded_le_of_computableInSpace
      (ComputableInSpaceWithOutput.snd encBits encBits)
  exact ⟨c_s, c_p, fun y => by simpa [add_assoc] using hbound [] y⟩

/-- **Space-bounded trivial upper bound (`C^{O(|x| + |y|)}(x | y) ≤ |x| + O(1)`):** every string
`x` is described given `y` within linear work space by a program of length at most `|x| + O(1)`. -/
theorem exists_condSpaceBounded_le_length_add :
    ∃ (c_s c_p : ℕ), ∀ x y : List Bool,
      condSpaceBounded (c_s * (2 * x.length + y.length + 2)) x y ≤ (x.length + c_p : ℕ) := by
  obtain ⟨c_s, c_p, hbound⟩ :=
    exists_condSpaceBounded_le_of_computableInSpace
      (ComputableInSpaceWithOutput.fst encBits encBits)
  exact ⟨c_s, c_p, fun x y => by
    have hlen : (encProd encBits encBits (x, y)).length + 1 = 2 * x.length + y.length + 2 := by
      simp
      omega
    exact hlen ▸ hbound x y⟩

/-- Fewer than `2 ^ r` strings of length `n` have `spaceBounded s x < r`. -/
theorem encard_setOf_spaceBounded_lt (s n r : ℕ) :
    {x : List Bool | x.length = n ∧ spaceBounded s x < r}.encard < 2 ^ r :=
  lt_of_le_of_lt (Set.encard_le_encard fun _ hx => hx.2)
    ((spaceUniversalTM s).encard_setOf_ecomplexity_lt r)

/-- For every length `n`, there exists an `n`-bit string incompressible under every space budget
`s` ([Hartmanis1983], [LiVitanyi2019]). -/
theorem exists_length_eq_forall_le_spaceBounded (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ∀ s : ℕ, (n : ℕ∞) ≤ spaceBounded s x := by
  obtain ⟨x, hx, hplain⟩ := universalTM.exists_length_eq_le_ecomplexity n
  exact ⟨x, hx, fun s => hplain.trans (plain_le_spaceBounded s x)⟩

/-- Fewer than `2 ^ r` strings of length `n` have `condSpaceBounded s x y < r`. -/
theorem encard_setOf_condSpaceBounded_lt (s : ℕ) (y : List Bool) (n r : ℕ) :
    {x : List Bool | x.length = n ∧ condSpaceBounded s x y < r}.encard < 2 ^ r :=
  lt_of_le_of_lt (Set.encard_le_encard fun _ hx => hx.2)
    ((condSpaceUniversalTM s y).encard_setOf_ecomplexity_lt r)

/-- For every condition `y` and length `n`, there exists a string `x` of length `n` that is
incompressible under every space budget `s`. -/
theorem exists_length_eq_forall_le_condSpaceBounded (y : List Bool) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ∀ s : ℕ, (n : ℕ∞) ≤ condSpaceBounded s x y :=
  let ⟨x, hx, hall⟩ := exists_length_eq_forall_le_condTimeBoundedAt y n
  ⟨x, hx, fun s => ((iInf_condTimeBoundedAt x y) ▸ le_iInf hall).trans
    (condPlain_le_condSpaceBounded s x y)⟩

private theorem exists_length_le_iff_fin {P : List Bool → Prop} {k : ℕ} :
    (∃ m : Fin (k + 1), ∃ f : Fin m.val → Bool, P (List.ofFn f)) ↔
      ∃ p : List Bool, p.length ≤ k ∧ P p :=
  ⟨fun ⟨m, f, h⟩ => ⟨List.ofFn f, by simp [Nat.lt_succ_iff.mp m.isLt], h⟩,
    fun ⟨p, hp, h⟩ => ⟨⟨p.length, Nat.lt_succ_of_le hp⟩, p.get, by simpa [List.ofFn_get] using h⟩⟩

/-- Decidability of `spaceBounded s x ≤ k`, by bounded search over binary programs of length at most
`k` run up to their configuration-count clock `spaceClock`. -/
instance decidableSpaceBoundedLe (s : ℕ) (x : List Bool) (k : ℕ) :
    Decidable (spaceBounded s x ≤ k) :=
  decidable_of_iff
    (∃ m : Fin (k + 1), ∃ f : Fin m.val → Bool,
      x ∈ universalTMRunForSpace s (List.ofFn f) (spaceClock s (List.ofFn f))) <| by
    simp only [spaceBounded, ecomplexity_le_natCast_iff, spaceUniversalTM_produces_iff_spaceClock]
    exact exists_length_le_iff_fin (P := fun p => x ∈ universalTMRunForSpace s p (spaceClock s p))

/-- Decidability of `condSpaceBounded s x y ≤ k`, by bounded search over binary programs of length
at most `k` run up to their configuration-count clock `spaceClock`. -/
instance decidableCondSpaceBoundedLe (s : ℕ) (x y : List Bool) (k : ℕ) :
    Decidable (condSpaceBounded s x y ≤ k) :=
  decidable_of_iff
    (∃ m : Fin (k + 1), ∃ f : Fin m.val → Bool,
      x ∈ universalTMRunForSpace s (condUniversalTMProgram (List.ofFn f) y)
        (spaceClock s (condUniversalTMProgram (List.ofFn f) y))) <| by
    simp only [condSpaceBounded, ecomplexity_le_natCast_iff,
      condSpaceUniversalTM_produces_iff_spaceClock]
    exact exists_length_le_iff_fin (P := fun p =>
      x ∈ universalTMRunForSpace s (condUniversalTMProgram p y)
        (spaceClock s (condUniversalTMProgram p y)))

/-- Explicit computable enumeration of all `n`-bit strings with `condSpaceBounded s x y ≤ k`,
constructed by running every binary program of length at most `k` up to its configuration-count
clock `spaceClock`. -/
def condSpaceTargetSet (s k : ℕ) (y : List Bool) (n : ℕ) : Finset (BitString n) :=
  (Finset.range (k + 1)).biUnion fun m =>
    (Finset.univ : Finset (Fin m → Bool)).biUnion fun f =>
      let p := List.ofFn f
      match universalTMRunForSpace s (condUniversalTMProgram p y)
          (spaceClock s (condUniversalTMProgram p y)) with
      | none => ∅
      | some out =>
        if h : out.length = n then {fun i : Fin n => out[i.val]'(h.symm ▸ i.isLt)} else ∅

/-- Membership in `condSpaceTargetSet s k y n` is exact: it consists precisely of those `n`-bit
strings `x` satisfying `condSpaceBounded s (List.ofFn x) y ≤ k`. -/
theorem mem_condSpaceTargetSet_iff {s k n : ℕ} {y : List Bool} {x : BitString n} :
    x ∈ condSpaceTargetSet s k y n ↔ condSpaceBounded s (List.ofFn x) y ≤ k := by
  simp only [condSpaceTargetSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨m, hm, f, hx⟩
    cases hrun : universalTMRunForSpace s (condUniversalTMProgram (List.ofFn f) y)
        (spaceClock s (condUniversalTMProgram (List.ofFn f) y)) with
    | none => simp [hrun] at hx
    | some out =>
      simp only [hrun] at hx
      split_ifs at hx with hlen
      · simp only [Finset.mem_singleton] at hx
        rw [show List.ofFn x = out from List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp [hx]]
        exact ecomplexity_le_natCast_iff.mpr
          ⟨List.ofFn f, by simp [hm],
            condSpaceUniversalTM_produces_iff_spaceClock.mpr (by simp [hrun])⟩
      · simp at hx
  · intro hle
    obtain ⟨p, hplen, hprod⟩ := ecomplexity_le_natCast_iff.mp hle
    refine ⟨p.length, hplen, p.get, ?_⟩
    simp [Option.mem_def.mp (condSpaceUniversalTM_produces_iff_spaceClock.mp hprod)]

/-- The computable space-bounded conditional target set has cardinality strictly less than
`2 ^ (k + 1)`. -/
theorem card_condSpaceTargetSet_lt (s k : ℕ) (y : List Bool) (n : ℕ) :
    (condSpaceTargetSet s k y n).card < 2 ^ (k + 1) := by
  have henc := (condSpaceUniversalTM s y).encard_setOf_ecomplexity_le_lt
    (fun (_ _ : BitString n) h => List.ofFn_inj.mp h) k
  rw [show {x : BitString n | (condSpaceUniversalTM s y).ecomplexity (List.ofFn x) ≤ k} =
      (condSpaceTargetSet s k y n : Set (BitString n)) from
        Set.ext fun _ => mem_condSpaceTargetSet_iff.symm,
    Set.encard_coe_eq_coe_finsetCard] at henc
  exact_mod_cast henc

end Cslib.Kolmogorov
