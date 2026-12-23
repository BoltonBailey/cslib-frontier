/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean
public import Std.Data.HashMap

/-!
# Normal forms, hashed linear-form accumulation, and total-assignment slack

Shared normal-form infrastructure for pseudo-Boolean constraints (`Cslib.Logic.PL.PBConstr`),
separated from the compiled VeriPB checker (`CslibFrontier.Logics.Propositional.PseudoBoolean.Fast`)
so that the elaborator, cutting-planes, reification, symmetry-breaking, and LRAT-translation
modules can reuse it without depending on the full checker state.

## Main definitions

* `Cslib.Logic.PL.PBConstr.LinAcc`, `Cslib.Logic.PL.PBConstr.LinAcc.insert`,
  `Cslib.Logic.PL.PBConstr.linStep`: hash-indexed linear-form accumulator used by the compiled
  checker, the elaborator's canonicalizer, and the proof parser.
* `Cslib.Logic.PL.PBConstr.LinAcc.Rep`: representation invariant relating `LinAcc` to
  `Cslib.Logic.PL.PBConstr.insertCoeff` and `Cslib.Logic.PL.PBConstr.toLinear`.
* `Cslib.Logic.PL.PBConstr.slack`: total-assignment slack `∑ aᵢ ℓᵢ - d`.

## Main results

* `Cslib.Logic.PL.PBConstr.LinAcc.Rep.insert`, `Cslib.Logic.PL.PBConstr.LinAcc.Rep.linStep`:
  one-step soundness of hashed linear-form accumulation.
* `Cslib.Logic.PL.PBConstr.toLinear_of_nodup`, `Cslib.Logic.PL.PBConstr.normalize_of_nodup`:
  normalization of constraints on distinct variables.
* `Cslib.Logic.PL.PBConstr.isContradiction_normalize`,
  `Cslib.Logic.PL.PBConstr.normalize_degree_eq_zero`,
  `Cslib.Logic.PL.PBConstr.isContradiction_add`,
  `Cslib.Logic.PL.PBConstr.isContradiction_negate`: normal-form characterizations via total
  assignment slack.
-/

public section

namespace Cslib.Logic.PL

namespace PBConstr

/-! ### Normalization in linear time -/

/-- A linear form under construction: its entries, and the position of each variable among
them. -/
structure LinAcc where
  /-- The position of each variable among the entries. -/
  pos : Std.HashMap ℕ ℕ
  /-- The entries, one per variable, in the order of `Cslib.Logic.PL.PBConstr.toLinear`. -/
  entries : Array (ℕ × ℤ)

/-- Add `a * x_v` to a linear form under construction, as `Cslib.Logic.PL.PBConstr.insertCoeff`
does: to the entry of `v` if there is one, and as a new last entry otherwise. -/
@[expose, inline] def LinAcc.insert (acc : LinAcc) (v : ℕ) (a : ℤ) : LinAcc :=
  match acc.pos[v]? with
  | some i => ⟨acc.pos, acc.entries.modify i fun e => (e.1, e.2 + a)⟩
  | none => ⟨acc.pos.insert v acc.entries.size, acc.entries.push (v, a)⟩

/-- Add the term `t` to a linear form under construction, as `Cslib.Logic.PL.PBConstr.insertCoeff`
does: to the entry of its variable if there is one, and as a new last entry otherwise. -/
@[expose, inline] def linStep (t : ℕ × Literal ℕ) (acc : LinAcc) : LinAcc :=
  acc.insert (termVar t) (termCoeff t)

private theorem insertCoeff_of_findIdx?_eq_some {v : ℕ} {a : ℤ} :
    ∀ {L : List (ℕ × ℤ)} {i : ℕ}, L.findIdx? (·.1 == v) = some i →
      insertCoeff v a L = L.modify i fun e => (e.1, e.2 + a)
  | [], _, h => by simp at h
  | (u, b) :: L, i, h => by
    by_cases huv : u = v
    · obtain rfl : 0 = i := by simpa [List.findIdx?_cons, huv] using h
      simp [huv, insertCoeff]
    · obtain ⟨j, hj, rfl⟩ := by simpa [List.findIdx?_cons, huv] using h
      simp [insertCoeff, huv, insertCoeff_of_findIdx?_eq_some hj]

private theorem findIdx?_modify {α : Type} {p : α → Bool} {f : α → α} (hf : ∀ x, p (f x) = p x) :
    ∀ (L : List α) (i : ℕ), (L.modify i f).findIdx? p = L.findIdx? p
  | [], _ => by simp
  | x :: L, 0 => by simp [List.findIdx?_cons, hf]
  | x :: L, i + 1 => by simp [List.findIdx?_cons, findIdx?_modify hf L i]

/-- The construction represents the linear form `L`. -/
def LinAcc.Rep (acc : LinAcc) (L : List (ℕ × ℤ)) : Prop :=
  acc.entries.toList = L ∧ ∀ v, acc.pos[v]? = L.findIdx? (·.1 == v)

/-- Characterizing equivalence for `LinAcc.Rep`. -/
theorem LinAcc.rep_iff {acc : LinAcc} {L : List (ℕ × ℤ)} :
    acc.Rep L ↔ acc.entries.toList = L ∧ ∀ v, acc.pos[v]? = L.findIdx? (·.1 == v) :=
  Iff.rfl

/-- The empty accumulator represents the empty linear form. -/
theorem LinAcc.Rep.empty : (⟨(∅ : Std.HashMap ℕ ℕ), #[]⟩ : LinAcc).Rep [] :=
  ⟨rfl, fun _ => by simp⟩

/-- A pre-sized empty accumulator represents the empty linear form. -/
theorem LinAcc.Rep.emptyWithCapacity (n : ℕ) :
    (⟨Std.HashMap.emptyWithCapacity n, Array.emptyWithCapacity n⟩ : LinAcc).Rep [] :=
  ⟨by simp [Array.emptyWithCapacity], fun _ => by simp⟩

/-- A represented accumulator's entries match its linear form. -/
theorem LinAcc.Rep.entries_toList {acc : LinAcc} {L : List (ℕ × ℤ)} (h : acc.Rep L) :
    acc.entries.toList = L := h.1

/-- A represented accumulator's position map matches `List.findIdx?`. -/
theorem LinAcc.Rep.pos_eq {acc : LinAcc} {L : List (ℕ × ℤ)} (h : acc.Rep L) (v : ℕ) :
    acc.pos[v]? = L.findIdx? (·.1 == v) := h.2 v

/-- Updating a represented linear-form accumulator by `(v, a)` matches `insertCoeff`. -/
theorem LinAcc.Rep.insert {acc : LinAcc} {L : List (ℕ × ℤ)} (h : acc.Rep L)
    (v : ℕ) (a : ℤ) :
    (acc.insert v a).Rep (insertCoeff v a L) := by
  obtain ⟨he, hp⟩ := h
  unfold LinAcc.insert
  rcases hi : acc.pos[v]? with _ | i
  · rw [insertCoeff_of_not_mem fun hm => by
      obtain ⟨e, he', rfl⟩ := List.mem_map.1 hm
      simpa using List.findIdx?_eq_none_iff.1 ((hp _).symm.trans hi) e he']
    refine ⟨by simp [he], fun w => ?_⟩
    by_cases hw : v = w
    · subst hw
      rw [List.findIdx?_append, (hp v).symm.trans hi]
      simp [← he]
    · simp [Std.HashMap.getElem?_insert, List.findIdx?_append, hw, hp]
  · rw [insertCoeff_of_findIdx?_eq_some ((hp v).symm.trans hi)]
    exact ⟨by simp [Array.toList_modify, he], fun w => by
      dsimp only
      rw [findIdx?_modify (f := fun e => (e.1, e.2 + a)) (fun _ => rfl), ← hp]⟩

/-- Updating a represented linear-form accumulator by one term matches `insertCoeff`. -/
theorem LinAcc.Rep.linStep {acc : LinAcc} {L : List (ℕ × ℤ)} (h : acc.Rep L)
    (t : ℕ × Literal ℕ) :
    (PBConstr.linStep t acc).Rep (insertCoeff (termVar t) (termCoeff t) L) :=
  h.insert (termVar t) (termCoeff t)

/-- The linear form of terms on distinct variables lists them in reverse order. -/
theorem toLinear_of_nodup :
    ∀ {ts : List (ℕ × Literal ℕ)}, (ts.map termVar).Nodup →
      toLinear ts = (ts.map fun t => (termVar t, termCoeff t)).reverse
  | [], _ => rfl
  | t :: ts, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have hnm : termVar t ∉ (toLinear ts).map Prod.fst := fun hm =>
      let ⟨e, he, h'⟩ := List.mem_map.1 hm
      h.1 (h' ▸ fst_mem_of_mem_toLinear he)
    change insertCoeff (termVar t) (termCoeff t) (toLinear ts) = _
    rw [insertCoeff_of_not_mem hnm, toLinear_of_nodup h.2]
    simp

/-- The terms of a linear form over distinct variables are on distinct variables. -/
theorem nodup_termVar_fromLinear {L : List (ℕ × ℤ)} (h : (L.map (·.1)).Nodup) (D : ℤ) :
    ((fromLinear L D).terms.map termVar).Nodup := by
  have hp : (L.filterMap entryTerm).map termVar =
      (L.filter fun e => (entryTerm e).isSome).map Prod.fst := by
    rw [List.map_filterMap, ← List.filterMap_eq_filter, List.map_filterMap]
    exact List.filterMap_congr rfl fun e _ => by
      unfold entryTerm
      split_ifs <;> simp [Option.guard, *]
  exact hp ▸ h.sublist (List.filter_sublist.map Prod.fst)

/-- The variables of a normalized constraint are distinct. -/
theorem nodup_termVar_normalize (c : PBConstr) : (c.normalize.terms.map termVar).Nodup :=
  nodup_termVar_fromLinear (nodup_map_fst_toLinear c.terms) _

/-- The terms produced by `fromLinear` have positive coefficients. -/
theorem pos_of_mem_fromLinear {L : List (ℕ × ℤ)} {D : ℤ}
    {t : ℕ × Literal ℕ} (ht : t ∈ (fromLinear L D).terms) : 0 < t.1 := by
  obtain ⟨e, -, he⟩ := List.mem_filterMap.1 ht
  unfold entryTerm at he
  split_ifs at he <;> cases he <;> omega

/-- The terms of a normalized constraint have positive coefficients. -/
theorem pos_of_mem_normalize {c : PBConstr}
    {t : ℕ × Literal ℕ} (ht : t ∈ c.normalize.terms) : 0 < t.1 :=
  pos_of_mem_fromLinear ht

/-- The negative mass of the reversed signed-coefficient list of `ts` equals `negSum ts`. -/
theorem negMass_map_reverse (ts : List (ℕ × Literal ℕ)) :
    negMass (ts.map fun t => (termVar t, termCoeff t)).reverse = negSum ts := by
  simp only [negMass, negSum, List.map_reverse, List.sum_reverse, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun ⟨a, v, b⟩ _ => by cases b <;> simp [termCoeff])

/-- **A constraint on distinct variables with positive coefficients is in normal form** up to the
order of its terms: normalization only reverses them. -/
theorem normalize_of_nodup {c : PBConstr} (h : (c.terms.map termVar).Nodup)
    (hpos : ∀ t ∈ c.terms, 0 < t.1) : c.normalize = ⟨c.terms.reverse, c.degree⟩ := by
  have hfm : (c.terms.map fun t => (termVar t, termCoeff t)).filterMap entryTerm = c.terms := by
    rw [List.filterMap_map]
    exact (List.filterMap_congr (g := some) rfl fun ⟨a, v, b⟩ ht => by
      cases b <;> simp [entryTerm, termCoeff, hpos _ ht]).trans (by simp)
  simp only [normalize, toLinear_of_nodup h, fromLinear, List.filterMap_reverse, hfm,
    negMass_map_reverse]
  congr 1
  omega

/-! ### Slack and normal forms -/

/-- The slack `∑ aᵢ ℓᵢ - d` of a constraint at a total assignment: the constraint holds exactly
where its slack is nonnegative (`Cslib.Logic.PL.PBConstr.holds_iff_slack`). This is not the
propagation slack `Cslib.Logic.PL.VeriPB.slack ρ` of the checker, which is taken over a partial
trail `ρ`. -/
protected def slack (c : PBConstr) (σ : ℕ → Bool) : ℤ := (lhs σ c.terms : ℤ) - c.degree

protected theorem slack_def (c : PBConstr) (σ : ℕ → Bool) :
    c.slack σ = (lhs σ c.terms : ℤ) - c.degree := by rfl

theorem holds_iff_slack {c : PBConstr} {σ : ℕ → Bool} : c.Holds σ ↔ 0 ≤ c.slack σ := by
  grind [Holds, PBConstr.slack]

/-- The slack of the sum of two constraints, before normalization. -/
theorem slack_append (c d : PBConstr) (σ : ℕ → Bool) :
    PBConstr.slack ⟨c.terms ++ d.terms, c.degree + d.degree⟩ σ = c.slack σ + d.slack σ := by
  grind [PBConstr.slack, lhs_append]

/-- **Normalization can only lower the slack**: it clamps the degree at `0`, raising it. -/
theorem slack_normalize_le (c : PBConstr) (σ : ℕ → Bool) : c.normalize.slack σ ≤ c.slack σ := by
  grind [PBConstr.slack, normalize, fromLinear,
    lhs_fromLinear σ (toLinear c.terms) ((c.degree : ℤ) - negSum c.terms), lhs_eq_linVal σ c.terms]

/-- **Normalization keeps the slack** of a constraint that some assignment gives a nonpositive
slack: the degree is then not clamped. -/
theorem slack_normalize_of_exists {c : PBConstr} (h : ∃ τ, c.slack τ ≤ 0) (σ : ℕ → Bool) :
    c.normalize.slack σ = c.slack σ := by
  obtain ⟨τ, hτ⟩ := h
  grind [PBConstr.slack, normalize, fromLinear, lhs_eq_linVal σ c.terms, lhs_eq_linVal τ c.terms,
    lhs_fromLinear σ (toLinear c.terms) ((c.degree : ℤ) - negSum c.terms),
    lhs_fromLinear τ (toLinear c.terms) ((c.degree : ℤ) - negSum c.terms),
    neg_negMass_le_linVal τ (toLinear c.terms)]

/-- The slack of a sum, normalized, is at most the sum of the slacks. -/
theorem slack_add_le (c d : PBConstr) (σ : ℕ → Bool) :
    (c.add d).slack σ ≤ c.slack σ + d.slack σ :=
  (slack_normalize_le _ σ).trans (slack_append c d σ).le

private theorem lhs_add_lhs_negate (σ : ℕ → Bool) (ts : List (ℕ × Literal ℕ)) :
    lhs σ ts + lhs σ (ts.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2)) =
      coeffSum ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => grind [lhs_cons, coeffSum_cons, termVal_add_negate σ t.1 t.2]

/-- **The slack of a negation** is at most minus one minus the slack of the normal form. -/
theorem slack_negate_le (c : PBConstr) (σ : ℕ → Bool) :
    c.negate.slack σ ≤ -c.normalize.slack σ - 1 := by
  grind [PBConstr.slack, negate, lhs_add_lhs_negate σ c.normalize.terms]

/-- An assignment giving every literal of `ts` the value `b`, for terms on distinct variables. -/
private def allTrue (ts : List (ℕ × Literal ℕ)) (b : Bool) (v : ℕ) : Bool :=
  ((ts.find? (termVar · == v)).map fun t => termPos t == b).getD false

private theorem eval_allTrue {ts : List (ℕ × Literal ℕ)} (h : (ts.map termVar).Nodup) (b : Bool)
    {t : ℕ × Literal ℕ} (ht : t ∈ ts) : Literal.eval (allTrue ts b) t.2 = b := by
  obtain ⟨⟨a, v, p⟩, ht'⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨t, ht, by simp⟩ : (ts.find? (termVar · == termVar t)).isSome)
  obtain rfl : (a, v, p) = t := List.inj_on_of_nodup_map h (List.mem_of_find?_eq_some ht') ht
    (by simpa using List.find?_some ht')
  change ts.find? (termVar · == v) = some (a, v, p) at ht'
  cases p <;> cases b <;> simp [Literal.eval, allTrue, ht', termPos]

private theorem lhs_allTrue {ts : List (ℕ × Literal ℕ)} (h : (ts.map termVar).Nodup) (b : Bool) :
    lhs (allTrue ts b) ts = if b then coeffSum ts else 0 :=
  let rec go : ∀ us : List (ℕ × Literal ℕ), (∀ t ∈ us, t ∈ ts) →
      lhs (allTrue ts b) us = if b then coeffSum us else 0
    | [], _ => by cases b <;> rfl
    | t :: us, hus => by
      rw [lhs_cons, go us fun _ h' => hus _ (List.mem_cons_of_mem _ h'), termVal,
        eval_allTrue h b (hus t List.mem_cons_self)]
      cases b <;> simp
  go ts fun _ => id

/-- **A normalized constraint with negative slack everywhere is a contradiction**: making every
literal true gives the sum of the coefficients. -/
theorem isContradiction_normalize {c : PBConstr} (h : ∀ σ, c.slack σ < 0) :
    c.normalize.IsContradiction := by
  have h1 := (slack_normalize_le c (allTrue c.normalize.terms true)).trans_lt (h _)
  grind [PBConstr.slack, IsContradiction, lhs_allTrue (nodup_termVar_normalize c) true]

/-- **A normalized constraint that every assignment satisfies has degree `0`**: making every
literal false gives the left-hand side `0`. -/
theorem normalize_degree_eq_zero {c : PBConstr} (h : ∀ σ, c.Holds σ) : c.normalize.degree = 0 := by
  have := (holds_normalize _ c).2 (h (allTrue c.normalize.terms false))
  grind [Holds, lhs_allTrue (nodup_termVar_normalize c) false]

/-- **A sum is a contradiction** when the slacks of the summands add up to a negative number
everywhere. -/
theorem isContradiction_add {c d : PBConstr} (h : ∀ σ, c.slack σ + d.slack σ < 0) :
    (c.add d).IsContradiction :=
  isContradiction_normalize fun σ => slack_append c d σ ▸ h σ

/-- **The negation of a constraint that every assignment satisfies is a contradiction.** -/
theorem isContradiction_negate {c : PBConstr} (h : ∀ σ, c.Holds σ) : c.negate.IsContradiction := by
  have : coeffSum (c.normalize.terms.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2)) =
      coeffSum c.normalize.terms := by simp [coeffSum, Function.comp_def]
  grind [IsContradiction, negate, normalize_degree_eq_zero h]

end PBConstr

end Cslib.Logic.PL

end
