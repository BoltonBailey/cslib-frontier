/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Exec

/-! # Minimizing learned clauses

MiniSat's minimization of learned clauses. In its recursive mode (`ccmin_mode = 2`, Sörensson and
Biere), a literal `y` of a learned clause, false below the backjump point, is *redundant* when the
literal `¬y` of the trail is implied and every other literal of its reason is either in the learned
clause or, recursively, redundant (`Cslib.Algorithms.Lean.CDCL.derived`). In its basic mode
(`ccmin_mode = 1`, MiniSat 1.13), the recursion goes only into the literals implied without any
decision, which MiniSat's test of level `0` admits. Removing every redundant literal
gives a clause that follows from the rest by unit propagation: assuming its negation, the reasons
of the derived literals, oldest first, propagate the negations of the removed literals, and then
the learned clause is false.

So the minimized clause is learned with the hints of the learned clause after those reasons
(`Cslib.Algorithms.Lean.CDCL.Learned.minimize`), still one RUP step, and the hints are proved to
refute it (`Cslib.Algorithms.Lean.CDCL.Learned.propagateHints_redundant`), with no check at run
time. The proof rests on the soundness of the memo of the search: a variable recorded as derived
has a reason on the trail whose other literals are on variables of the learned clause or recorded
as derived. The search records a variable as not derived while it searches its reason, so a
recorded result is never changed. Reasons point down the trail, so propagating the derived
literals oldest first reaches each reason with its other literals false. The minimized clause is a
subset of the learned one containing its asserting literal once, at its head, so it is again a
learned clause.

On the solver's array trail (`Cslib.Algorithms.Lean.CDCL.ATrail`), reasons are looked up in
constant time through self-certifying position hints (`Cslib.Algorithms.Lean.CDCL.ATrail.reasonAt`),
and the clause-variable and memo arrays are cleared along the variables touched and reused in place
across conflicts when unshared and within bounds.

## Main definitions

* `Cslib.Algorithms.Lean.CDCL.MinStep`, `Cslib.Algorithms.Lean.CDCL.derived`,
  `Cslib.Algorithms.Lean.CDCL.redundant`: memoized search for derived literals.
* `Cslib.Algorithms.Lean.CDCL.Learned.minimize`: the minimized learned clause, reusing scratch
  arrays.

## Main results

* `Cslib.Algorithms.Lean.CDCL.Learned.propagateHints_redundant`: the minimized clause, with the
  reasons of the derived literals, oldest first, before the hints of the learned clause, is a RUP
  clause.

## References

* [N. Sörensson, A. Biere, *Minimizing Learned Clauses*][SorenssonBiere2009]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Cslib.Logic.PL.CNF

variable {φ : CNF ℕ}

/-- State of the memoized search for derived literals: `ok` holds the answer of the current step (or
whether any literal was removed in `redundant`), `memo` caches answers (`some true` for derived,
`some false` for not derived or active), and `visited` lists every variable written in `memo` so
the caller can clear `memo` in time proportional to the search. -/
structure MinStep where
  /-- Answer of the current search step, or whether any literal was found redundant. -/
  ok : Bool
  /-- Memoized outcomes indexed by variable. -/
  memo : Assign
  /-- Variables given a value in `memo` during this search. -/
  visited : List ℕ

/-- **Whether the literal of the trail on `v` is derived** from the literals of the learned clause,
whose variables satisfy `inC`: its reason, looked up in `log` through `reasonCode` (`0` for none or
a decision, `r + 1` for reason `r`), has every other literal either on a variable of the learned
clause or, on a variable where `deep` allows the recursion, derived. The results are memoized in
`memo`, where `v` counts as not derived while its reason is searched; `visited` records every
variable written in `memo`; `fuel` bounds the depth of the search, and running out of it counts as
not derived. -/
def derived (log : LRATLog φ) (reasonCode : ℕ → ℕ) (inC : ℕ → Bool) (deep : ℕ → Bool) :
    (fuel : ℕ) → (memo : Assign) → (visited : List ℕ) → (v : ℕ) → MinStep
  | 0, memo, visited, _ => ⟨false, memo, visited⟩
  | fuel + 1, memo, visited, v =>
    match memo.value v with
    | some b => ⟨b, memo, visited⟩
    | none =>
      match reasonCode v with
      | 0 => ⟨false, memo.set v (some false), v :: visited⟩
      | r + 1 =>
        match log.clause? r with
        | none => ⟨false, memo.set v (some false), v :: visited⟩
        | some R =>
          let res := R.foldl (fun (acc : MinStep) z =>
            if !acc.ok then acc
            else if z.1 == v || inC z.1 then acc
            else if deep z.1 then derived log reasonCode inC deep fuel acc.memo acc.visited z.1
            else ⟨false, acc.memo, acc.visited⟩) ⟨true, memo.set v (some false), v :: visited⟩
          ⟨res.ok, if res.ok then res.memo.set v (some true) else res.memo, res.visited⟩

/-- Whether any literal of the clause `C` other than `lit` has its negation derived, together with
the memoized search and the list of variables written in `memo`. -/
def redundant (log : LRATLog φ) (reasonCode : ℕ → ℕ) (inC : ℕ → Bool) (deep : ℕ → Bool)
    (fuel : ℕ) (lit : Literal ℕ) (C : Clause ℕ) (memo : Assign) : MinStep :=
  C.foldl (fun (acc : MinStep) y =>
    if y == lit then acc
    else
      let r := derived log reasonCode inC deep fuel acc.memo acc.visited y.1
      ⟨acc.ok || r.ok, r.memo, r.visited⟩) ⟨false, memo, []⟩

/-- The reasons of the derived literals of the trail `T`, oldest first: the hints that propagate
them. -/
def derivedHints (T : XTrail) (memo : Assign) : List ℕ :=
  T.reverse.filterMap fun x => match x with
    | .implied l r => if memo.value l.1 == some true then some r else none
    | .decision _ => none

private theorem foldl_derivedHints (memo : Assign) : ∀ (T : XTrail) (acc : List ℕ),
    T.foldl (fun acc x => match x with
      | .implied l r => if memo.holds (l.1, true) then r :: acc else acc
      | .decision _ => acc) acc = derivedHints T memo ++ acc
  | [], _ => rfl
  | x :: T, acc => by
    rw [List.foldl_cons, foldl_derivedHints memo T]
    cases x with
    | decision _ => simp [derivedHints]
    | implied l r =>
      have := Assign.holds_eq_true memo (l.1, true)
      by_cases h : memo.value l.1 = some true <;> simp_all [derivedHints]

/-! ### The minimized clause is a RUP clause -/

/-- The memo is sound: every variable recorded as derived has a reason whose other literals are on
variables satisfying `inC` or recorded as derived. -/
private def MemoSound (log : LRATLog φ) (reasonCode : ℕ → ℕ) (inC : ℕ → Bool)
    (memo : Assign) : Prop :=
  ∀ w, memo.value w = some true → ∃ r R, reasonCode w = r + 1 ∧ log.clause? r = some R ∧
    ∀ z ∈ R, z.1 ≠ w → inC z.1 = true ∨ memo.value z.1 = some true

/-- The search only fills entries of the memo. -/
private def Keeps (memo memo' : Assign) : Prop :=
  ∀ w, memo.value w ≠ none → memo'.value w = memo.value w

/-- Every variable with a value in `memo` is listed in `visited`. -/
private def VisitedCovers (memo : Assign) (visited : List ℕ) : Prop :=
  ∀ w, w ∉ visited → memo.value w = none

private theorem Keeps.trans {a b c : Assign} (h₁ : Keeps a b) (h₂ : Keeps b c) : Keeps a c :=
  fun w hw => (h₂ w ((h₁ w hw).symm ▸ hw)).trans (h₁ w hw)

/-- A search step `s` starting from `m₀` preserves memo soundness, monotonicity, and visited
coverage. -/
private abbrev StepOK (log : LRATLog φ) (reasonCode : ℕ → ℕ) (inC : ℕ → Bool)
    (m₀ : Assign) (s : MinStep) : Prop :=
  MemoSound log reasonCode inC s.memo ∧ Keeps m₀ s.memo ∧ VisitedCovers s.memo s.visited

/-- Updating a variable not currently recorded as derived keeps the memo sound provided any new
`some true` entry is justified by a sound reason. -/
private theorem MemoSound.set {log : LRATLog φ} {reasonCode : ℕ → ℕ} {inC : ℕ → Bool}
    {memo : Assign} (h : MemoSound log reasonCode inC memo) {v : ℕ} {x : Option Bool}
    (hv : memo.value v ≠ some true)
    (hx : x = some true → ∃ r R, reasonCode v = r + 1 ∧ log.clause? r = some R ∧
      ∀ z ∈ R, z.1 ≠ v → inC z.1 = true ∨ memo.value z.1 = some true) :
    MemoSound log reasonCode inC (memo.set v x) := fun w hw => by
  rw [Assign.value_set] at hw
  obtain ⟨r, R, hr, hR, hz⟩ :=
    if hwf : w = v then hwf ▸ hx (by simpa [hwf] using hw) else h w (by simpa [hwf] using hw)
  exact ⟨r, R, hr, hR, fun z hz' hne => (hz z hz' hne).imp id fun hu => by grind [Assign.value_set]⟩

/-- **The search for derived literals is sound**: it keeps the memo sound, only fills entries,
records every written variable in `visited`, and records a literal found derived. -/
private theorem derived_spec {log : LRATLog φ} {reasonCode : ℕ → ℕ} {inC : ℕ → Bool}
    {deep : ℕ → Bool} : ∀ (fuel : ℕ) (memo : Assign) (visited : List ℕ) (v : ℕ),
      MemoSound log reasonCode inC memo → VisitedCovers memo visited →
      let s := derived log reasonCode inC deep fuel memo visited v
      StepOK log reasonCode inC memo s ∧ (s.ok = true → s.memo.value v = some true)
  | 0, memo, visited, _, h, hc => ⟨⟨h, fun _ _ => rfl, hc⟩, by simp [derived]⟩
  | fuel + 1, memo, visited, v, h, hc => by
    simp only [derived]
    split
    · exact ⟨⟨h, fun _ _ => rfl, hc⟩, by grind⟩
    · rename_i hv
      have h₀ : StepOK log reasonCode inC memo ⟨false, memo.set v (some false), v :: visited⟩ :=
        ⟨h.set (by simp [hv]) (by simp), fun w hw => by grind [Assign.value_set],
          fun w hw => by grind [Assign.value_set, hc w]⟩
      split <;> try exact ⟨h₀, by simp⟩
      rename_i r hr
      split <;> try exact ⟨h₀, by simp⟩
      rename_i R hRr
      let step : MinStep → Literal ℕ → MinStep := fun acc z =>
        if !acc.ok then acc else if z.1 == v || inC z.1 then acc
        else if deep z.1 then derived log reasonCode inC deep fuel acc.memo acc.visited z.1
        else ⟨false, acc.memo, acc.visited⟩
      have hfold : ∀ (Rs : Clause ℕ) (acc : MinStep),
          MemoSound log reasonCode inC acc.memo → VisitedCovers acc.memo acc.visited →
          let res := Rs.foldl step acc
          StepOK log reasonCode inC acc.memo res ∧ (res.ok = true → acc.ok = true ∧
            ∀ z ∈ Rs, z.1 ≠ v → inC z.1 = true ∨ res.memo.value z.1 = some true) := by
        intro Rs
        induction Rs with
        | nil => exact fun _ ha hcv => ⟨⟨ha, fun _ _ => rfl, hcv⟩, fun h => ⟨h, by simp⟩⟩
        | cons z Rs ih =>
          intro acc ha hcv
          have hst : StepOK log reasonCode inC acc.memo (step acc z) ∧
              ((step acc z).ok = true → acc.ok = true ∧
                (z.1 ≠ v → inC z.1 = true ∨ (step acc z).memo.value z.1 = some true)) := by
            dsimp only [step]
            split_ifs <;> try exact ⟨⟨ha, fun _ _ => rfl, hcv⟩, by grind⟩
            obtain ⟨d, d₄⟩ := derived_spec fuel acc.memo acc.visited z.1 ha hcv
            exact ⟨d, fun h => ⟨by grind, fun _ => .inr (d₄ h)⟩⟩
          obtain ⟨⟨i₁, i₂, i₃⟩, i₄⟩ := ih (step acc z) hst.1.1 hst.1.2.2
          exact ⟨⟨i₁, hst.1.2.1.trans i₂, i₃⟩, fun h => ⟨(hst.2 (i₄ h).1).1, fun z' hz' hne =>
            (List.mem_cons.1 hz').elim
              (fun | rfl => ((hst.2 (i₄ h).1).2 hne).imp id fun ht =>
                (i₂ z'.1 (by simp [ht])).trans ht)
              fun hz' => (i₄ h).2 z' hz' hne⟩⟩
      obtain ⟨⟨f₁, f₂, f₃⟩, f₄⟩ := hfold R ⟨true, memo.set v (some false), v :: visited⟩ h₀.1 h₀.2.2
      have hvres := f₂ v (by simp [Assign.value_set])
      simp only [Assign.value_set, ↓reduceIte] at hvres
      split_ifs with hok
      · exact ⟨⟨f₁.set (by simp [hvres]) fun _ => ⟨r, R, hr, hRr, (f₄ hok).2⟩,
          fun w hw => by grind [Assign.value_set, (h₀.2.1.trans f₂) w hw],
          fun w hw => by grind [Assign.value_set, f₃ w hw]⟩, fun _ => by simp [Assign.value_set]⟩
      · exact ⟨⟨f₁, h₀.2.1.trans f₂, f₃⟩, fun h' => absurd h' hok⟩

/-- **The redundant search is sound**: it keeps the memo sound and tracks every written variable in
`visited`. -/
private theorem redundant_spec {log : LRATLog φ} {reasonCode : ℕ → ℕ} {inC : ℕ → Bool}
    {deep : ℕ → Bool} {fuel : ℕ} {lit : Literal ℕ} {C : Clause ℕ} {memo : Assign}
    (h : MemoSound log reasonCode inC memo) (h0 : ∀ w, memo.value w = none) :
    let s := redundant log reasonCode inC deep fuel lit C memo
    MemoSound log reasonCode inC s.memo ∧ VisitedCovers s.memo s.visited :=
  List.foldlRecOn (motive := fun (s : MinStep) =>
      MemoSound log reasonCode inC s.memo ∧ VisitedCovers s.memo s.visited)
    C _ ⟨h, fun w _ => h0 w⟩ fun acc ⟨ha, hc⟩ y _ => by
    dsimp only
    split_ifs
    · exact ⟨ha, hc⟩
    · obtain ⟨⟨d₁, -, d₃⟩, -⟩ := derived_spec (deep := deep) fuel acc.memo acc.visited y.1 ha hc
      exact ⟨d₁, d₃⟩

/-- **Propagating the derived literals**: if no decision is recorded as derived, and the reason of
each derived literal has its other literals false under `τ` or derived, then unit propagation from
`τ` along the reasons of the derived literals, oldest first, propagates every derived literal, and
continues with `hs`. -/
private theorem propagate_derivedHints {log : LRATLog φ} {memo : Assign} {τ : List (Literal ℕ)} :
    ∀ (T : XTrail) (hs : List ℕ), Reasons log T →
      (∀ d, XEntry.decision d ∈ T → memo.value d.1 ≠ some true) →
      (∀ l r R, XEntry.implied l r ∈ T → memo.value l.1 = some true → log.clause? r = some R →
        ∀ z ∈ R, z ≠ l → z.negate ∈ τ ∨ memo.value z.1 = some true) →
      (∀ t, (∀ y ∈ τ, y ∈ t) →
        (∀ y ∈ Trail.lits (XTrail.trail T), memo.value y.1 = some true → y ∈ t) →
        propagateHints log.db t hs = true) →
      propagateHints log.db τ (derivedHints T memo ++ hs) = true
  | [], hs, _, _, _, h => h τ (fun _ h => h) (by simp [Trail.lits])
  | x :: T, hs, hreasons, hdec, hred, h => by
    have hdec' := fun d hd => hdec d (List.mem_cons_of_mem _ hd)
    have hred' := fun l r R hx => hred l r R (List.mem_cons_of_mem _ hx)
    by_cases hm : memo.value x.entry.lit.1 = some true
    · cases x with
      | decision d => exact absurd hm (hdec d List.mem_cons_self)
      | implied l r =>
        simp only [XEntry.entry] at hm
        rw [show derivedHints (.implied l r :: T) memo ++ hs = derivedHints T memo ++ r :: hs by
          simp [derivedHints, hm]]
        obtain ⟨R, hR⟩ := Option.isSome_iff_exists.1 hreasons.isSome
        refine propagate_derivedHints T (r :: hs) hreasons.tail hdec' hred' fun t hτ hd =>
          propagateHints_cons_unit (l := l) (LRATLog.find?_of_clause? hR)
            (fun z hz hne => (hred l r R List.mem_cons_self hm hR z hz hne).elim (hτ _) fun hm' =>
              hd _ ((hreasons.reason hR).2 z hz hne) (by simpa [Std.Internal.Sat.Literal.negate]))
            (h _ (fun y hy => List.mem_cons_of_mem _ (hτ y hy)) fun y hy hm' =>
              (mem_lits_cons.1 hy).elim (· ▸ List.mem_cons_self) fun hy =>
                List.mem_cons_of_mem _ (hd y hy hm'))
    · rw [show derivedHints (x :: T) memo = derivedHints T memo by
        cases x <;> simp_all [derivedHints, XEntry.entry]]
      exact propagate_derivedHints T hs hreasons.tail hdec' hred' fun t hτ hd =>
        h t hτ fun y hy hm' =>
          (mem_lits_cons.1 hy).elim (fun e => absurd (e ▸ hm') hm) fun hy => hd y hy hm'

/-- The other literals of a reason are on variables other than its literal's, on a trail assigning
each variable once. -/
private theorem Reasons.var_ne {log : LRATLog φ} {T : XTrail} (h : Reasons log T)
    (hnd : (Trail.vars (XTrail.trail T)).Nodup) {l : Literal ℕ} {r : ℕ} {R : Clause ℕ}
    (hx : XEntry.implied l r ∈ T) (hR : log.clause? r = some R) :
    ∀ z ∈ R, z ≠ l → z.negate ∈ Trail.lits (XTrail.trail T) ∧ z.1 ≠ l.1 := by
  induction h with
  | nil => simp at hx
  | decision _ _ ih =>
    exact fun z hz hne => (ih (List.nodup_cons.1 hnd).2 (by simpa using hx) z hz hne).imp_left
      (mem_lits_cons.2 ∘ .inr)
  | @implied _ _ _ _ _ hr' _ hfalse ih =>
    simp only [XTrail.trail_cons, Trail.vars, List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      cases hr'.symm.trans hR
      exact fun z hz hne => ⟨mem_lits_cons.2 (.inr (hfalse z hz hne)), fun hzl =>
        hnd.1 (by simpa [Trail.vars, hzl] using Trail.mem_vars_of_negate_mem (hfalse z hz hne))⟩
    · exact fun z hz hne => (ih hnd.2 hx z hz hne).imp_left (mem_lits_cons.2 ∘ .inr)

/-- On a trail assigning each variable once, two entries on one variable are equal. -/
private theorem XTrail.eq_of_var_eq {T : XTrail} (hnd : (Trail.vars (XTrail.trail T)).Nodup)
    {x y : XEntry}
    (hx : x ∈ T) (hy : y ∈ T) (h : x.entry.lit.1 = y.entry.lit.1) : x = y :=
  List.inj_on_of_nodup_map (by simpa [Trail.vars, XTrail.trail, List.map_map] using hnd) hx hy h

variable {log₀ : LRATLog φ} {A : Trail}

/-- **Removing derived literals yields a RUP clause**, for any sound reason lookup `reasonCode`,
clause-variable predicate `inC`, depth filter `deep`, fuel, and empty initial `memo₀`. -/
theorem Learned.propagateHints_redundant {T : XTrail} (L : Learned log₀ A (XTrail.trail T))
    (hreasons : Reasons log₀ T) (hnd : (Trail.vars (XTrail.trail T)).Nodup)
    {reasonCode : ℕ → ℕ} (hrc : ∀ v r, reasonCode v = r + 1 → ∃ b, XEntry.implied (v, b) r ∈ T)
    {inC : ℕ → Bool} (hinC : ∀ w, inC w = true → ∃ y ∈ L.clause, y.1 = w)
    (deep : ℕ → Bool) (fuel : ℕ) {memo₀ : Assign} (hmemo₀ : ∀ w, memo₀.value w = none) :
    let C := L.clause
    let r := redundant log₀ reasonCode inC deep fuel L.lit C memo₀
    propagateHints log₀.db
      ((L.lit :: C.filter fun y => !(y == L.lit) && !r.memo.holds (y.1, true)).map
        Std.Internal.Sat.Literal.negate)
      (derivedHints T r.memo ++ L.hints) = true := by
  intro C r
  let D := L.lit :: C.filter fun y => !(y == L.lit) && !r.memo.holds (y.1, true)
  change propagateHints log₀.db (D.map Std.Internal.Sat.Literal.negate) _ = true
  have hspec := (redundant_spec (log := log₀) (reasonCode := reasonCode) (inC := inC)
    (deep := deep) (fuel := fuel) (lit := L.lit) (C := C)
    (fun w hw => absurd hw (by simp [hmemo₀ w])) hmemo₀).1
  have hD : ∀ y ∈ C, y ∈ D ∨ (y ≠ L.lit ∧ r.memo.value y.1 = some true) := fun y hy => by
    have := Assign.holds_eq_true r.memo (y.1, true)
    by_cases hyl : y = L.lit <;> by_cases hyr : r.memo.value y.1 = some true <;> simp_all [D]
  refine propagate_derivedHints T L.hints hreasons
    (fun d hd hm => by
      obtain ⟨r', -, hr', -⟩ := hspec d.1 hm
      obtain ⟨b, hx⟩ := hrc d.1 r' hr'
      exact absurd (XTrail.eq_of_var_eq hnd hd hx rfl) (by simp))
    (fun l r' R hx hm hR z hz hne => ?_)
    fun t hτ hd => propagateHints_mono (fun x hx => ?_) L.rup
  · obtain ⟨r'', R', hr'', hR', hz'⟩ := hspec l.1 hm
    obtain ⟨b, hb⟩ := hrc l.1 r'' hr''
    obtain ⟨hzT, hzl⟩ := hreasons.var_ne hnd hx hR z hz hne
    cases (XEntry.implied.inj (XTrail.eq_of_var_eq hnd hx hb rfl)).2
    cases hR.symm.trans hR'
    exact (hz' z hz hzl).elim (fun hC => by
      obtain ⟨y, hy, hyz⟩ := hinC z.1 hC
      have hyz' : y = z := negate_inj (eq_of_mem_lits hnd
        (L.false_below y hy fun h => L.undef (h ▸ hyz ▸ Trail.mem_vars_of_negate_mem hzT))
        hzT (by simpa [Std.Internal.Sat.Literal.negate] using hyz))
      exact hyz' ▸ (hD y hy).imp
        (List.mem_map_of_mem (f := Std.Internal.Sat.Literal.negate)) And.right) .inr
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hD y hy).elim (fun h' => hτ _ (List.mem_map_of_mem h')) fun ⟨hyl, h'⟩ =>
      hd _ (L.false_below y hy hyl) (by simpa [Std.Internal.Sat.Literal.negate] using h')

/-- `derivedHints` of the entries below position `p`, read in one pass from the arrays of the
trail. -/
def ATrail.derivedHintsBelow (T : ATrail) (p : ℕ) (memo : Assign) : List ℕ :=
  T.foldDown (fun acc c r => match r with
    | 0 => acc
    | r + 1 => if memo.holds (c / 2, true) then r :: acc else acc) 0 p []

private theorem ATrail.derivedHintsBelow_eq (T : ATrail) (p : ℕ) (memo : Assign) :
    T.derivedHintsBelow p memo = derivedHints (T.seg 0 p) memo := by
  rw [derivedHintsBelow, foldDown_eq, ← List.append_nil (derivedHints _ _), ← foldl_derivedHints]
  exact congrArg (List.foldl · [] _) (funext₂ fun _ x => by
    cases x <;> simp only [XEntry.rsnCode, XEntry.lit, litCode_div_two])

/-- **Minimizing a learned clause**, whose false literals are on the entries of the trail `T` below
position `p`, recursively if `recursive` (MiniSat's `ccmin_mode = 2`) and otherwise in the basic
way (`ccmin_mode = 1`): the learned clause without its redundant literals, together with the
restored scratch memo array. Reasons are looked up in constant time through `ATrail.reasonAt vpos
p`, `L.seenMarks` is detached first so the clause variables are marked and cleared in place when
unshared and within bounds, and the memo is cleared along `res.visited`. -/
def Learned.minimize (T : ATrail) (vpos : Array ℕ) (p : ℕ)
    (L : Learned log₀ A (XTrail.trail (T.seg 0 p)))
    (memoClean : {A : Assign // ∀ v, A.value v = none})
    (hreasons : Reasons log₀ (T.seg 0 p)) (hnd : (Trail.vars (XTrail.trail (T.seg 0 p))).Nodup)
    (recursive : Bool := true) :
    Learned log₀ A (XTrail.trail (T.seg 0 p)) × {A : Assign // ∀ v, A.value v = none} :=
  let C := L.clause
  let seen₀ := L.seenMarks
  let L₀ : Learned log₀ A (XTrail.trail (T.seg 0 p)) :=
    { L with seenMarks := ⟨⟨#[]⟩, fun v => by simp [Assign.value]⟩ }
  let inCArr := seen₀.val.markLits C
  have hinC : ∀ w, inCArr.assigned w = true → ∃ y ∈ C, y.1 = w := fun w hw => by
    have hw' : w ∈ C.map Prod.fst ∨ seen₀.val.assigned w = true := by
      simpa only [inCArr, Assign.markLits_eq, Assign.assigned_mark] using hw
    rcases hw' with hw' | hw'
    · exact List.mem_map.1 hw'
    · rw [Assign.assigned_eq_isSome, seen₀.property w] at hw'
      exact absurd hw' (by decide)
  let deep : ℕ → Bool :=
    if recursive then fun _ => true
    else
      let r0 := T.firstDecGo 0 p
      fun v =>
        let i := vpos.getD v 0
        i < r0 && T.lits.getD i 0 / 2 == v
  let res := redundant log₀ (T.reasonAt vpos p) inCArr.assigned deep (T.size + 1) L₀.lit C
    memoClean.val
  have hmemo' : ∀ v, (res.memo.unassign res.visited).value v = none := by
    have hres := redundant_spec (log := log₀) (reasonCode := T.reasonAt vpos p)
      (inC := inCArr.assigned) (deep := deep) (fuel := T.size + 1) (lit := L₀.lit) (C := C)
      (fun w hw => absurd hw (by simp [memoClean.property w])) memoClean.property
    exact Assign.value_unassign_eq_none hres.2
  let seen' : {A : Assign // ∀ v, A.value v = none} :=
    ⟨inCArr.unassignLits C, Assign.unassignLits_eq inCArr C ▸
      Assign.value_unassign_eq_none fun v hv => by
        rw [show inCArr = seen₀.val.mark (C.map Prod.fst) from Assign.markLits_eq _ _,
          Assign.value_mark, ite_eq_right_iff.2 fun h => absurd h hv]
        exact seen₀.property v⟩
  if !res.ok then
    ({ L₀ with seenMarks := seen' }, ⟨res.memo.unassign res.visited, hmemo'⟩)
  else
    let D := L₀.lit :: C.filter fun y => !(y == L₀.lit) && !res.memo.holds (y.1, true)
    let hints := T.derivedHintsBelow p res.memo ++ L₀.hints
    let memo' : {A : Assign // ∀ v, A.value v = none} :=
      ⟨res.memo.unassign res.visited, hmemo'⟩
    have hsub : ∀ y ∈ D, y ∈ L₀.clause := fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact L₀.mem
      · exact (List.mem_filter.1 hy).1
    ({ L₀ with
      clause := D
      hints := hints
      rup := by
        have h := L₀.propagateHints_redundant hreasons hnd
          (fun _ _ => T.mem_seg_of_reasonAt vpos) hinC deep (T.size + 1) memoClean.property
        dsimp only [D, hints, res, C]
        rw [ATrail.derivedHintsBelow_eq]
        exact h
      vars_mem := fun l hl => L₀.vars_mem l (hsub l hl)
      mem := List.mem_cons_self
      false_below := fun y hy hne => L₀.false_below y (hsub y hy) hne
      seenMarks := seen'
      nodup := List.nodup_cons.2 ⟨fun h => by
        have := (List.mem_filter.1 h).2
        simp at this, L₀.nodup.filter _⟩
      head := rfl }, memo')

end Cslib.Algorithms.Lean.CDCL
