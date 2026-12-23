/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.VeriPB
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm

/-!
# Unit propagation is complete on constraints over distinct variables

A trail `ρ` of literals is *consistent* when it holds no literal together with its negation
(`Cslib.Logic.PL.VeriPB.TrailConsistent`). For a constraint `C` whose terms are on distinct
variables, as every normalized constraint's are
(`Cslib.Logic.PL.PBConstr.nodup_termVar_normalize`), unit propagation on a consistent trail
decides the two questions a proof by reverse unit propagation asks of `C`:

* it reports a conflict exactly when no assignment extending `ρ` satisfies `C`
  (`Cslib.Logic.PL.VeriPB.propagate_eq_none_of_forall`), because some assignment extending `ρ`
  makes every term not falsified by `ρ` true;
* otherwise it puts on the trail every literal `ℓ` that `C` implies under `ρ`
  (`Cslib.Logic.PL.VeriPB.mem_of_propagate`): if `ℓ` is not on the trail, the assignment making
  `ℓ` false and every other unfalsified term true violates `C`, so a term of `C` carries `ℓ`, and
  its coefficient exceeds the slack.

The trail stays consistent (`Cslib.Logic.PL.VeriPB.trailConsistent_of_propagate`). So a `rup` step
succeeds when, along its hints, each constraint is either violated by every assignment satisfying
the literals derived so far, or implies new literals (`Cslib.Logic.PL.VeriPB.RupOk`): acceptance
of a `rup` step reduces to implications between constraints, checked on assignments, with no
reasoning about the propagation's term lists. The proof logging of
`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackPropagator` proves its `rup` steps
accepted this way.

Cutting-planes addition is described the same way: the sum of two constraints holds at `σ`
exactly when their slacks at `σ` add up to a nonnegative number
(`Cslib.Logic.PL.VeriPB.holds_add_iff`), and normalizing a constraint over distinct variables keeps
its slack at every assignment (`Cslib.Logic.PL.VeriPB.slack_normalize`).

## Main definitions

* `Cslib.Logic.PL.VeriPB.TrailConsistent`: a trail without complementary literals.
* `Cslib.Logic.PL.VeriPB.RupOk`: every consistent trail containing the given literals leads the
  hints to a conflict.
* `Cslib.Logic.PL.VeriPB.Forces`: a constraint forces a literal on a trail.

## Main results

* `Cslib.Logic.PL.VeriPB.propagate_eq_none_of_forall`, `Cslib.Logic.PL.VeriPB.mem_of_propagate`:
  unit propagation is complete for conflicts and for implied literals.
* `Cslib.Logic.PL.VeriPB.RupOk.conflict`, `Cslib.Logic.PL.VeriPB.RupOk.imp`,
  `Cslib.Logic.PL.VeriPB.RupOk.imps`, `Cslib.Logic.PL.VeriPB.rup_of_rupOk`: a `rup` step is
  accepted when its hints are justified by implications.
* `Cslib.Logic.PL.VeriPB.slack_normalize`, `Cslib.Logic.PL.VeriPB.holds_add_iff`: the slack of a
  normalized constraint and of a sum.
* `Cslib.Logic.PL.VeriPB.Forces.propagate`, `Cslib.Logic.PL.VeriPB.rupHints_of_forces`: a literal
  that a constraint forces on a trail is propagated from every larger trail, so a chain of forced
  literals ending in a constraint of negative slack is a run of hints that reaches a conflict.
  Unlike `Cslib.Logic.PL.VeriPB.RupOk`, this needs no distinct variables: it is stated with the
  slack, which only falls as the trail grows (`Cslib.Logic.PL.VeriPB.slack_anti`).
-/

public section

namespace Cslib.Logic.PL.VeriPB

open PBConstr

/-- A trail is *consistent* when it holds no literal together with its negation. -/
def TrailConsistent (ρ : List (Literal ℕ)) : Prop :=
  ∀ l ∈ ρ, Std.Internal.Sat.Literal.negate l ∉ ρ

theorem trailConsistent_iff {ρ : List (Literal ℕ)} :
    TrailConsistent ρ ↔ ∀ l ∈ ρ, Std.Internal.Sat.Literal.negate l ∉ ρ := Iff.rfl

/-- A literal whose negation is not on a consistent trail extends it consistently. -/
theorem TrailConsistent.cons {t : List (Literal ℕ)} (ht : TrailConsistent t) {l : Literal ℕ}
    (hl : Std.Internal.Sat.Literal.negate l ∉ t) : TrailConsistent (l :: t) := by
  intro m hm hnm
  rcases List.mem_cons.1 hm with rfl | hm <;> rcases List.mem_cons.1 hnm with h | h
  · grind [Std.Internal.Sat.Literal.negate]
  · exact hl h
  · exact hl (h ▸ by simpa using hm)
  · exact ht m hm h

/-- **The best assignment of a trail**: on a consistent trail, some assignment extending the trail
makes every term not falsified by the trail true. -/
theorem exists_lhs_eq {ts : List (ℕ × Literal ℕ)} (hd : (ts.map termVar).Nodup)
    {ρ : List (Literal ℕ)} (hρ : TrailConsistent ρ) :
    ∃ σ, Consistent σ ρ ∧ lhs σ ts = coeffSum (ts.filter fun t => !falsified ρ t) := by
  let σ : ℕ → Bool := fun v =>
    if (v, true) ∈ ρ then true else if (v, false) ∈ ρ then false
    else ts.any (·.2 == (v, true))
  have hcons : Consistent σ ρ := fun ⟨v, b⟩ hl => by
    have := hρ _ hl
    cases b <;> simp_all [σ, Std.Internal.Sat.Literal.negate]
  refine ⟨σ, hcons, lhs_eq_coeffSum_filter σ ts ▸
    congrArg coeffSum (List.filter_congr fun ⟨a, v, b⟩ ht => ?_)⟩
  have h1 : ts.any (·.2 == (v, true)) = b := by
    cases b
    · simp only [List.any_eq_false, beq_iff_eq]
      rintro ⟨a', v', b'⟩ ht' h'
      have := List.inj_on_of_nodup_map hd ht' ht (congrArg Prod.fst h')
      grind
    · exact List.any_eq_true.2 ⟨(a, v, true), ht, by simp⟩
  have hdisj := hρ (v, true)
  cases b <;> by_cases hp : (v, true) ∈ ρ <;> by_cases hn : (v, false) ∈ ρ <;>
    first
    | exact absurd hn (hdisj hp)
    | simp [σ, falsified, Std.Internal.Sat.Literal.negate, hp, hn, h1]

/-- **Conflicts are found**: if no assignment extending a consistent trail satisfies a constraint
over distinct variables, propagation reports a conflict. -/
theorem propagate_eq_none_of_forall {c : PBConstr} (hd : (c.terms.map termVar).Nodup)
    {ρ : List (Literal ℕ)} (hρ : TrailConsistent ρ) (h : ∀ σ, Consistent σ ρ → ¬ c.Holds σ) :
    propagate ρ c = none := by
  obtain ⟨σ, hσ, hl⟩ := exists_lhs_eq hd hρ
  have := h σ hσ
  grind [propagate, slack, Holds]

/-- **Implied literals are propagated**: if propagation of a constraint over distinct variables on
a consistent trail finds no conflict, every literal that the constraint implies under the trail is
on the new trail. -/
theorem mem_of_propagate {c : PBConstr} (hd : (c.terms.map termVar).Nodup) {ρ ρ' : List (Literal ℕ)}
    (hρ : TrailConsistent ρ) (hp : propagate ρ c = some ρ') {l : Literal ℕ}
    (hl : ∀ σ, Consistent σ ρ → c.Holds σ → Literal.eval σ l = true) : l ∈ ρ' := by
  obtain ⟨hneg, rfl⟩ := by simpa [propagate] using hp
  by_cases hin : l ∈ ρ
  · exact List.mem_append_right _ hin
  have hnn : Std.Internal.Sat.Literal.negate l ∉ ρ := fun hn => by
    obtain ⟨σ, hσ, hlhs⟩ := exists_lhs_eq hd hρ
    have h2 := hσ _ hn
    simp [hl σ hσ (by grind [slack, Holds])] at h2
  obtain ⟨σ, hσ, hlhs⟩ := exists_lhs_eq hd
    (hρ.cons (l := Std.Internal.Sat.Literal.negate l) (by rwa [negate_negate]))
  have hnc : ¬ c.Holds σ := fun hc => by
    have h2 := hσ _ List.mem_cons_self
    simp [hl σ (fun m hm => hσ m (List.mem_cons_of_mem _ hm)) hc] at h2
  have hsplit := coeffSum_filter_add c.terms (fun t => !falsified ρ t) (fun t => t.2 == l)
  have hrest : (c.terms.filter fun t => !falsified ρ t && !(t.2 == l)) =
      c.terms.filter fun t => !falsified (Std.Internal.Sat.Literal.negate l :: ρ) t :=
    List.filter_congr fun ⟨_, v, b⟩ _ => by
      obtain ⟨w, c⟩ := l
      cases b <;> cases c <;> by_cases hv : v = w <;>
        simp [falsified, Std.Internal.Sat.Literal.negate, hv, Bool.and_comm]
  rw [hrest, ← hlhs] at hsplit
  match hF : c.terms.filter fun t => !falsified ρ t && (t.2 == l) with
  | [] =>
    rw [hF, coeffSum_nil, Nat.zero_add] at hsplit
    grind [slack, Holds]
  | [t] =>
    rw [hF, coeffSum_cons, coeffSum_nil, Nat.add_zero] at hsplit
    obtain ⟨htm, htp⟩ := List.mem_filter.1 (hF ▸ List.mem_cons_self)
    refine List.mem_append_left _ (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨htm, ?_⟩, by grind⟩)
    grind [slack, Holds]
  | t :: t' :: L =>
    have hnd := (List.Nodup.of_map _ hd).filter (fun t => !falsified ρ t && (t.2 == l))
    have ht := List.mem_filter.1 (hF ▸ List.mem_cons_self)
    have ht' := List.mem_filter.1 (hF ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    simp [hF, List.inj_on_of_nodup_map hd ht.1 ht'.1 (by grind [termVar])] at hnd

/-- **Propagation keeps the trail consistent** on a constraint over distinct variables. -/
theorem trailConsistent_of_propagate {c : PBConstr} (hd : (c.terms.map termVar).Nodup)
    {ρ ρ' : List (Literal ℕ)} (hρ : TrailConsistent ρ) (hp : propagate ρ c = some ρ') :
    TrailConsistent ρ' := by
  obtain ⟨-, rfl⟩ := by simpa [propagate] using hp
  intro l hl hn
  rcases List.mem_append.1 hl with hl | hl <;> rcases List.mem_append.1 hn with hn | hn
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
    obtain ⟨t', ht', he⟩ := List.mem_map.1 hn
    have heq := List.inj_on_of_nodup_map hd (List.mem_of_mem_filter ht')
      (List.mem_of_mem_filter ht) (by grind [termVar, Std.Internal.Sat.Literal.negate])
    grind [Std.Internal.Sat.Literal.negate]
  · grind [falsified]
  · grind [falsified, negate_negate]
  · exact hρ l hl hn

/-! ### Reverse unit propagation -/

/-- **A justified run of hints**: from every consistent trail containing the literals `K`, the hints
`hs` reach a conflict. -/
def RupOk (db : List (ℕ × PBConstr)) (neg : PBConstr) (hs : List Hint)
    (K : List (Literal ℕ)) : Prop :=
  ∀ ρ, TrailConsistent ρ → (∀ l ∈ K, l ∈ ρ) → rupHints db neg hs ρ = true

theorem rupOk_iff {db : List (ℕ × PBConstr)} {neg : PBConstr} {hs : List Hint}
    {K : List (Literal ℕ)} :
    RupOk db neg hs K ↔
      ∀ ρ, TrailConsistent ρ → (∀ l ∈ K, l ∈ ρ) → rupHints db neg hs ρ = true :=
  Iff.rfl

/-- **A hint in conflict**: a constraint over distinct variables violated by every assignment
satisfying `K` closes the run. -/
theorem RupOk.conflict {db : List (ℕ × PBConstr)} {neg c : PBConstr} {h : Hint} {hs : List Hint}
    {K : List (Literal ℕ)} (hc : resolve db neg h = some c) (hd : (c.terms.map termVar).Nodup)
    (hk : ∀ σ, Consistent σ K → ¬ c.Holds σ) : RupOk db neg (h :: hs) K := fun ρ hρ hK => by
  simp [rupHints, hc, propagate_eq_none_of_forall hd hρ fun σ hσ => hk σ fun l hl => hσ l (hK l hl)]

/-- **A propagating hint**: a constraint over distinct variables that, with `K`, implies the
literals `L` lets the run continue from `L ++ K`. -/
theorem RupOk.imp {db : List (ℕ × PBConstr)} {neg c : PBConstr} {h : Hint} {hs : List Hint}
    {K L : List (Literal ℕ)} (hc : resolve db neg h = some c) (hd : (c.terms.map termVar).Nodup)
    (hk : ∀ σ, Consistent σ K → c.Holds σ → Consistent σ L) (hrest : RupOk db neg hs (L ++ K)) :
    RupOk db neg (h :: hs) K := fun ρ hρ hK => by
  simp only [rupHints, hc]
  cases hp : propagate ρ c with
  | none => rfl
  | some ρ' =>
    refine hrest ρ' (trailConsistent_of_propagate hd hρ hp) fun l hl => ?_
    rcases List.mem_append.1 hl with hl | hl
    · exact mem_of_propagate hd hρ hp fun σ hσ hcσ =>
        hk σ (fun m hm => hσ m (hK m hm)) hcσ l hl
    · have := hK l hl
      grind [propagate]

/-- **More literals justify the same run.** -/
theorem RupOk.mono {db : List (ℕ × PBConstr)} {neg : PBConstr} {hs : List Hint}
    {K K' : List (Literal ℕ)} (h : RupOk db neg hs K) (hK : ∀ l ∈ K, l ∈ K') :
    RupOk db neg hs K' :=
  fun ρ hρ hK' => h ρ hρ fun l hl => hK' l (hK l hl)

/-- A run of hints each of which implies one literal from `K`. -/
theorem RupOk.imps {db : List (ℕ × PBConstr)} {neg : PBConstr} {K₀ : List (Literal ℕ)}
    {rest : List Hint} :
    ∀ (xs : List (Hint × Literal ℕ)) (K : List (Literal ℕ)), (∀ l ∈ K₀, l ∈ K) →
      (∀ x ∈ xs, ∃ c, resolve db neg x.1 = some c ∧ (c.terms.map termVar).Nodup ∧
        ∀ σ, Consistent σ K₀ → c.Holds σ → Literal.eval σ x.2 = true) →
      RupOk db neg rest (xs.map (·.2) ++ K) → RupOk db neg (xs.map (·.1) ++ rest) K
  | [], _, _, _, h => by simpa using h
  | x :: xs, K, hK, hx, h => by
    obtain ⟨c, hc, hd, hi⟩ := hx x List.mem_cons_self
    refine RupOk.imp (L := [x.2]) hc hd
      (fun σ hσ hcσ _ hl => List.mem_singleton.1 hl ▸ hi σ (fun l hl => hσ l (hK l hl)) hcσ) ?_
    exact RupOk.imps xs ([x.2] ++ K) (fun l hl => List.mem_append_right _ (hK l hl))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (RupOk.mono h fun l hl => by grind)

/-- **A `rup` step is accepted** when its hints are justified from the empty trail. -/
theorem rup_of_rupOk {db : List (ℕ × PBConstr)} {c : PBConstr} {hs : List Hint}
    (h : RupOk db c.negate hs []) : rup db c hs = true :=
  h [] (fun _ h => by cases h) (fun _ h => by cases h)

/-! ### Normalized constraints -/

/-- The terms of a negation are on distinct variables. -/
theorem nodup_vars_negate (c : PBConstr) : (c.negate.terms.map termVar).Nodup := by
  have heq : (c.negate.terms.map termVar) = c.normalize.terms.map termVar := by
    simp only [negate, List.map_map]
    exact List.map_congr_left fun ⟨_, _, _⟩ _ => rfl
  exact heq ▸ nodup_termVar_normalize c

/-- **Normalization keeps the slack** of a constraint over distinct variables: `∑ aᵢ ℓᵢ - d` is
the same at every assignment. -/
theorem slack_normalize {c : PBConstr} (hd : (c.terms.map termVar).Nodup) (σ : ℕ → Bool) :
    (lhs σ c.normalize.terms : ℤ) - c.normalize.degree = lhs σ c.terms - c.degree := by
  have h1 := lhs_fromLinear σ (toLinear c.terms) ((c.degree : ℤ) - negSum c.terms)
  have h2 := lhs_eq_linVal σ c.terms
  simp only [normalize, fromLinear, toLinear_of_nodup hd, negMass_map_reverse] at h1 h2 ⊢
  omega

/-- **The sum of two constraints holds exactly when their slacks add up to a nonnegative
number.** -/
theorem holds_add_iff (σ : ℕ → Bool) (c d : PBConstr) :
    (c.add d).Holds σ ↔ (c.degree : ℤ) + d.degree ≤ lhs σ c.terms + lhs σ d.terms := by
  rw [PBConstr.add, holds_normalize]
  simp only [Holds, lhs_append]
  omega

/-! ### Forced literals -/

/-- The constraint `c` **forces** the literal `l` on the trail `ρ`: `ρ` does not falsify `l`, and
a term of `c` on `l` has a coefficient above the slack of `c`. Unit propagation of `c` then makes
`l` true (`Cslib.Logic.PL.VeriPB.Forces.propagate`). -/
def Forces (ρ : List (Literal ℕ)) (c : PBConstr) (l : Literal ℕ) : Prop :=
  Std.Internal.Sat.Literal.negate l ∉ ρ ∧ ∃ a, (a, l) ∈ c.terms ∧ slack ρ c < a

theorem forces_iff {ρ : List (Literal ℕ)} {c : PBConstr} {l : Literal ℕ} :
    Forces ρ c l ↔
      Std.Internal.Sat.Literal.negate l ∉ ρ ∧ ∃ a, (a, l) ∈ c.terms ∧ slack ρ c < a := Iff.rfl

/-- On a larger trail, the terms the smaller trail does not falsify split into those the larger
does not falsify and those it does. -/
private theorem coeffSum_split {ρ ρ' : List (Literal ℕ)} (h : ∀ l ∈ ρ, l ∈ ρ')
    (ts : List (ℕ × Literal ℕ)) :
    coeffSum (ts.filter fun t => !falsified ρ t) =
      coeffSum (ts.filter fun t => !falsified ρ' t) +
        coeffSum (ts.filter fun t => !falsified ρ t && !!falsified ρ' t) := by
  have h1 : (ts.filter fun t => !falsified ρ t && !falsified ρ' t) =
      ts.filter fun t => !falsified ρ' t :=
    List.filter_congr fun t _ => by grind [falsified]
  simpa only [h1] using coeffSum_filter_add ts (fun t => !falsified ρ t) (fun t => !falsified ρ' t)

/-- **The slack only falls as the trail grows.** -/
theorem slack_anti {ρ ρ' : List (Literal ℕ)} (h : ∀ l ∈ ρ, l ∈ ρ') (c : PBConstr) :
    slack ρ' c ≤ slack ρ c := by
  have := coeffSum_split h c.terms
  grind [slack]

/-- **A forced literal is propagated**: on any larger trail, propagating `c` finds a conflict or
makes `l` true. -/
theorem Forces.propagate {ρ ρ' : List (Literal ℕ)} {c : PBConstr} {l : Literal ℕ}
    (hF : Forces ρ c l) (h : ∀ m ∈ ρ, m ∈ ρ') :
    VeriPB.propagate ρ' c = none ∨
      ∃ ρ'', VeriPB.propagate ρ' c = some ρ'' ∧ l ∈ ρ'' ∧ ∀ m ∈ ρ', m ∈ ρ'' := by
  obtain ⟨hn, a, hl, hs⟩ := hF
  unfold VeriPB.propagate
  split_ifs with h0
  · exact .inl rfl
  refine .inr ⟨_, rfl, ?_, fun m hm => List.mem_append_right _ hm⟩
  by_cases hl' : l ∈ ρ'
  · exact List.mem_append_right _ hl'
  have hn' : Std.Internal.Sat.Literal.negate l ∉ ρ' := fun hn' => by
    have hsplit := coeffSum_split h c.terms
    have h2 : a ≤ coeffSum (c.terms.filter fun t => !falsified ρ t && !!falsified ρ' t) :=
      le_coeffSum_of_mem (t := (a, l)) (List.mem_filter.2 ⟨hl, by simp [falsified, hn, hn']⟩)
    grind [slack]
  have := slack_anti h c
  refine List.mem_append_left _ (List.mem_map.2 ⟨(a, l), List.mem_filter.2 ⟨hl, ?_⟩, rfl⟩)
  simp [falsified, hn', hl']
  omega

/-- **A chain of forced literals closes a RUP run**: if each hint of `xs` names a constraint
forcing its literal on the literals before it (after those of `B`), and the hint `h` names a
constraint whose slack on all of them is negative, then the hints `xs` and then `h` reach a
conflict from every trail containing `B`. -/
theorem rupHints_of_forces {db : List (ℕ × PBConstr)} {neg : PBConstr} {h : Hint} :
    ∀ (xs : List (Hint × Literal ℕ)) (B ρ : List (Literal ℕ)), (∀ l ∈ B, l ∈ ρ) →
      (∀ (k : ℕ) (hk : k < xs.length), ∃ c, resolve db neg xs[k].1 = some c ∧
        Forces (B ++ (xs.take k).map (·.2)) c xs[k].2) →
      (∃ c, resolve db neg h = some c ∧ slack (B ++ xs.map (·.2)) c < 0) →
      rupHints db neg (xs.map (·.1) ++ [h]) ρ = true
  | [], B, ρ, hB, _, ⟨c, hc, hs⟩ => by
    have := slack_anti hB c
    simp only [List.map_nil, List.append_nil] at hs
    simp [rupHints, hc, VeriPB.propagate, show slack ρ c < 0 by omega]
  | x :: xs, B, ρ, hB, hx, hc => by
    obtain ⟨c, hcx, hF⟩ := hx 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] at hcx hF
    simp only [List.map_cons, List.cons_append, rupHints, hcx]
    rcases hF.propagate hB with hp | ⟨ρ'', hp, hl, hsub⟩
    · simp [hp]
    · rw [hp]
      exact rupHints_of_forces xs (B ++ [x.2]) ρ'' (fun m hm => by grind)
        (fun k hk => by simpa using hx (k + 1) (Nat.succ_lt_succ hk)) (by simpa using hc)

/-- **Adding a literal to the trail** lowers the slack by the coefficients of the terms on its
negation. -/
theorem slack_append_singleton {ρ : List (Literal ℕ)} {m : Literal ℕ} (hm : m ∉ ρ) (c : PBConstr) :
    slack (ρ ++ [m]) c = slack ρ c -
      (((c.terms.filter fun t => t.2 == Std.Internal.Sat.Literal.negate m).map (·.1)).sum : ℕ) := by
  obtain ⟨w, d⟩ := m
  have hsplit := coeffSum_filter_add c.terms (fun t => !falsified ρ t)
    (fun t => !(t.2 == Std.Internal.Sat.Literal.negate (w, d)))
  have h1 : (c.terms.filter fun t =>
      !falsified ρ t && !(t.2 == Std.Internal.Sat.Literal.negate (w, d))) =
      c.terms.filter fun t => !falsified (ρ ++ [(w, d)]) t :=
    List.filter_congr fun ⟨_, v, b⟩ _ => by
      cases b <;> cases d <;> by_cases hv : v = w <;>
        simp [falsified, Std.Internal.Sat.Literal.negate, hv]
  have h2 : (c.terms.filter fun t =>
      !falsified ρ t && !!(t.2 == Std.Internal.Sat.Literal.negate (w, d))) =
      c.terms.filter fun t => t.2 == Std.Internal.Sat.Literal.negate (w, d) :=
    List.filter_congr fun ⟨_, v, b⟩ _ => by
      cases b <;> cases d <;> by_cases hv : v = w <;>
        simp [falsified, Std.Internal.Sat.Literal.negate, hv, hm]
  rw [h1, h2] at hsplit
  simp only [slack, coeffSum] at hsplit ⊢
  omega

end Cslib.Logic.PL.VeriPB

end
