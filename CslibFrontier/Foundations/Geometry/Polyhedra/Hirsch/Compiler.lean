/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Projection

/-!
# Compiling upgraded forests into physical and port sub-forests

Constructs the forest compiler of [OpenAI2026Hirsch], splitting a height-`h + 2 * H` forest over the
upgraded choice alphabet `Upgrade V A := Fin V ⊕ (Bool × Position V × A)` into a height-`h` physical
forest `Forest.physical` (recording `Fin V` price steps) and a height-`H` compiled port forest
`Forest.compiled` over `Port I B V` and `A` (recording common-role `none` and bucket-role `some b`
bank steps). Proves `Forest.compile_viable`: combining viability in `tree.compiled B` with a
physical `Forest.Descent` into `represented` yields viability of `represented` in the original
upgraded forest `tree`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Forest.Position`, `Cslib.Polyhedra.Hirsch.Forest.Upgrade`,
  `Cslib.Polyhedra.Hirsch.Forest.Port`: signed label positions, upgraded choice alphabet, and
  compiled port coordinates `(node, role, pos)` with projections `Port.role` and `Port.pos`.
* `Cslib.Polyhedra.Hirsch.Forest.price`, `Cslib.Polyhedra.Hirsch.Forest.changeBank`: partial step
  filters extracting physical price steps and role-tagged bank steps from upgraded edges.
* `Cslib.Polyhedra.Hirsch.Forest.physical`, `Cslib.Polyhedra.Hirsch.Forest.bankPath`,
  `Cslib.Polyhedra.Hirsch.Forest.compiled`: projected height-`h` physical forest, per-role bank
  traces, and height-`H` compiled port forest.
* `Cslib.Polyhedra.Hirsch.Forest.Ready`, `Cslib.Polyhedra.Hirsch.Forest.Descent`: port-readiness
  at a node for bucket `b` and the physical descent invariant into `represented`.

## Main results

* `Cslib.Polyhedra.Hirsch.Forest.changeBank_parent`: recovers the node, role, and upgraded choice
  from a `changeBank` match.
* `Cslib.Polyhedra.Hirsch.Forest.compile_viable`: lifts viability in `tree.compiled B` plus a
  `Descent` on `tree.physical` into viability of `represented` in `tree`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Compiler` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Forest

/-- Signed label position `(sign, label) : Bool × Fin V` attached to a port. -/
abbrev Position (V : ℕ) := Bool × Fin V
/-- Upgraded choice alphabet combining physical price labels `Fin V` with bank choices tagged by
common/bucket flag `Bool`, `Position V`, and underlying choice `A`. -/
abbrev Upgrade (V : ℕ) (A : Type*) := Fin V ⊕ (Bool × Position V × A)
/-- Compiled port coordinate `(node, role, pos)`, where `role = none` is common and `role = some b`
belongs to bucket `b`. -/
abbrev Port (I : Type*) (B V : ℕ) := I × Option (Fin B) × Position V

variable {I A : Type*} {B V h H : ℕ} (tree : Forest I (Upgrade V A) (h + 2 * H))

/-- Extracts physical price steps `Fin V` from an upgraded forest edge, discarding bank steps. -/
def price : I × Upgrade V A → Option (I × Fin V)
  | (i, .inl label) => some (i, label)
  | (_, .inr _) => none

/-- Extracts bank steps matching `role.isSome` (common when `role = none`, bucket when `some b`) as
port-labeled choices in `Port I B V × A`. -/
def changeBank (role : Option (Fin B)) : I × Upgrade V A → Option (Port I B V × A)
  | (_, .inl _) => none
  | (i, .inr (kind, pos, a)) => if kind = role.isSome then some ((i, role, pos), a) else none

/-- Role component of a `Port`. -/
def Port.role : Port I B V → Option (Fin B)
  | (_, role, _) => role

/-- Position component of a `Port`. -/
def Port.pos : Port I B V → Position V
  | (_, _, pos) => pos

/-- Inverts `changeBank role (i, opt) = some (j, a)`, identifying `j.1`, `Port.role j`, and `opt`.
-/
theorem changeBank_parent {role : Option (Fin B)} {i : I} {opt : Upgrade V A}
    {j : Port I B V} {a : A} (he : changeBank role (i, opt) = some (j, a)) :
    j.1 = i ∧ Port.role j = role ∧ opt = .inr (role.isSome, Port.pos j, a) := by
  rcases opt with l | ⟨kind, pos, choice⟩
  · simp [changeBank] at he
  · simp only [changeBank] at he
    split at he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp_all [Port.role, Port.pos]
    · cases he

/-- Height-`h` physical forest obtained by tracing `price` steps along `tree.path`. -/
def physical : Forest I (Fin V) h where
  path i := trace h price (tree.path i)
  proper i j label rest he := by
    obtain ⟨p, opt, he, hr⟩ := tree.trace_parent h price _ _ _ he
    cases opt with
    | inl v =>
      simp only [price, Option.some.injEq, Prod.mk.injEq] at he
      exact he.1 ▸ hr
    | inr u => simp only [price, reduceCtorEq] at he
  bounded _ := trace_length ..

/-- Height-`H` bank trace of `tree.path i` for `role` under `changeBank role`. -/
def bankPath (i : I) (role : Option (Fin B)) := trace H (changeBank role) (tree.path i)

/-- Height-`H` compiled port forest on `Port I B V` with choices in `A`, giving port `x` the path
`tree.bankPath x.1 (Port.role x)`. -/
def compiled (B : ℕ) : Forest (Port I B V) A H where
  path x := tree.bankPath x.1 (Port.role x)
  proper x j a rest he := by
    obtain ⟨p, opt, he, hr⟩ := tree.trace_parent H (changeBank (Port.role x)) _ _ _ he
    obtain ⟨hj, hr', _⟩ := changeBank_parent he
    rw [hj, hr']
    exact hr
  bounded _ := trace_length ..

/-- Node `i` is ready for bucket `b` in `usable` if all common (`none`) and bucket-`b` (`some b`)
ports at `i` belong to `usable`. -/
def Ready (usable : Set (Port I B V)) (b : Fin B) (i : I) : Prop :=
  ∀ pos, (i, none, pos) ∈ usable ∧ (i, some b, pos) ∈ usable

/-- Physical descent invariant: a predicate `good` holding on `[]` that extends every good physical
path at a ready node `i ∉ represented` by one `Fin V` step while staying strictly below height `h`.
-/
def Descent (phys : Forest I (Fin V) h) (usable : Set (Port I B V)) (b : Fin B)
    (represented : Set I) : Prop :=
  ∃ good : List (I × Fin V) → Prop, good [] ∧ ∀ i, good (phys.path i) →
    Ready usable b i → i ∉ represented →
    (phys.path i).length < h ∧ ∃ label, good ((i, label) :: phys.path i)

/-- Compiler soundness: if `usable` is viable in `tree.compiled B` and admits a physical `Descent`
for bucket `b` into `represented`, then `represented` is viable in `tree`. -/
theorem compile_viable [Nonempty (Upgrade V A)] (usable : Set (Port I B V))
    (b : Fin B) (represented : Set I) (hv : (tree.compiled B).Viable usable)
    (hd : tree.physical.Descent usable b represented) : tree.Viable represented := by
  classical
  obtain ⟨pick, hp⟩ := hv
  obtain ⟨good, hg, hd⟩ := hd
  let c := fun i => tree.bankPath i (none : Option (Fin B))
  let t := fun i => tree.bankPath i (some b)
  let p := tree.physical.path
  let ok := fun i => Live usable pick (c i) ∧ Live usable pick (t i) ∧ good (p i) ∧
    (c i).length + (t i).length + (p i).length = (tree.path i).length
  have hc : ∀ i, (c i).length ≤ H := fun _ => trace_length ..
  have ht : ∀ i, (t i).length ≤ H := fun _ => trace_length ..
  have hl : ∀ i, (p i).length ≤ h := tree.physical.bounded
  have step : ∀ i, ∃ opt : Upgrade V A, ok i → i ∉ represented →
      (tree.path i).length < h + 2 * H ∧ ∀ j, tree.path j = (i, opt) :: tree.path i → ok j := by
    intro i
    by_cases hi : ok i ∧ i ∉ represented
    swap
    · exact ⟨Classical.arbitrary _, fun hi' hn => (hi ⟨hi', hn⟩).elim⟩
    obtain ⟨⟨lc, lt, lg, le⟩, hn⟩ := hi
    have bc := hc i
    have bt := ht i
    have bl := hl i
    have next : ∀ j opt, tree.path j = (i, opt) :: tree.path i →
        c j = push H (changeBank none (i, opt)) (c i) ∧
        t j = push H (changeBank (some b) (i, opt)) (t i) ∧
        p j = push h (price (i, opt)) (p i) := by
      intro j opt hj
      simp [c, t, p, bankPath, physical, hj, trace]
    by_cases ready : Ready usable b i
    · obtain ⟨hh, label, hlabel⟩ := hd i lg ready hn
      change (p i).length < h at hh
      refine ⟨.inl label, fun _ _ => ⟨by omega, fun j hj => ?_⟩⟩
      obtain ⟨h₁, h₂, h₃⟩ := next j _ hj
      simp only [changeBank, price, push_none, push_some _ hh] at h₁ h₂ h₃
      unfold ok
      rw [h₁, h₂, h₃, hj]
      exact ⟨lc, lt, hlabel, by simp only [List.length_cons]; omega⟩
    · unfold Ready at ready
      obtain ⟨pos, hm⟩ := not_forall.mp ready
      rcases not_and_or.mp hm with hm | hm
      · let x : Port I B V := (i, none, pos)
        have hh : (c i).length < H := lt_of_le_of_ne bc (fun he => hm (hp x lc he))
        refine ⟨.inr (false, pos, pick x), fun _ _ => ⟨by omega, fun j hj => ?_⟩⟩
        obtain ⟨h₁, h₂, h₃⟩ := next j _ hj
        simp only [changeBank, price, Option.isSome_none, Option.isSome_some,
          Bool.false_eq_true, ↓reduceIte, push_some _ hh, push_none] at h₁ h₂ h₃
        unfold ok
        rw [h₁, h₂, h₃, hj]
        exact ⟨(live_cons ..).mpr ⟨hm, rfl, lc⟩, lt, lg, by simp only [List.length_cons]; omega⟩
      · let x : Port I B V := (i, some b, pos)
        have hh : (t i).length < H := lt_of_le_of_ne bt (fun he => hm (hp x lt he))
        refine ⟨.inr (true, pos, pick x), fun _ _ => ⟨by omega, fun j hj => ?_⟩⟩
        obtain ⟨h₁, h₂, h₃⟩ := next j _ hj
        simp only [changeBank, price, Option.isSome_none, Option.isSome_some,
          Bool.true_eq_false, ↓reduceIte, push_some _ hh, push_none] at h₁ h₂ h₃
        unfold ok
        rw [h₁, h₂, h₃, hj]
        exact ⟨lc, (live_cons ..).mpr ⟨hm, rfl, lt⟩, lg, by simp only [List.length_cons]; omega⟩
  choose upgrade hu using step
  have inv : ∀ i, Live represented upgrade (tree.path i) → ok i := by
    apply tree.induction_path
    · intro i he _
      simp [ok, c, t, p, physical, bankPath, he, trace, hg]
    · intro i j a he ih hi
      rw [he, live_cons] at hi
      exact (hu j (ih hi.2.2) hi.1).2 i (hi.2.1.symm ▸ he)
  exact ⟨upgrade, fun i hi he => by_contra fun hn => (hu i (inv i hi) hn).1.ne he⟩

end Cslib.Polyhedra.Hirsch.Forest
