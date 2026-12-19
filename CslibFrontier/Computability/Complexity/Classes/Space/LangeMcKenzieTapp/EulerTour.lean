/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.CheckInit
import Mathlib.Tactic.Ring

/-!
# Finite Fenced Configuration Tree and Reversible Euler Tour

Formalizes the finite configuration forest `FencedCfg` inside fence `[-S, S]` and proves that one
round of `lmtTM M emptyAns` performs an exact reversible Euler tour of the component rooted at the
trajectory of `fcInit` [LangeMcKenzieTapp2000]:

1. **Fenced configurations (`FencedCfg`, `fcParent?`, `fcIterParent`)**: restricts
   `paddedBoundaryTM` configurations to work-tape coordinates `[-S, S]` via `fcToInt` / `fcOfInt`,
   defining the partial parent map `fcParent?` and lifting into `lmtCfg` via `fcLift`.
2. **Single-edge Euler tour primitives**: backward probe hit/miss characterization
   (`lmt_euler_probe_step`), upward parent step (`lmt_euler_step_up`), and fence-boundary/halt
   root turnaround (`lmt_euler_root_turn`).
3. **Full reversible tour (`lmt_euler_round`)**: off-spine subtrees traverse and unwind cleanly by
   well-founded induction on subtree cardinality (`lmt_euler_subtree_tour`); combining spine ascent,
   root turnaround, spine descent, and `checkInit` carries `atChild .init 0 none` at `c_init` to
   `atCInit (toggleIfHalt r.q none)` at `c_init` within `InRange (S + 1)`.

## Main definitions

* `Cslib.Complexity.LangeMcKenzieTapp.FencedCfg`: finite configuration inside fence `[-S, S]`.
* `Cslib.Complexity.LangeMcKenzieTapp.fcTape`, `fcHeads`, `fcInit`, `fcLift`: lifting fenced
  configurations to `lmtTM` configurations.
* `Cslib.Complexity.LangeMcKenzieTapp.fcParent?`, `fcIterParent`: single-step and iterated
  parent maps in the fenced configuration forest `G_S`.

## Main results

* `Cslib.Complexity.LangeMcKenzieTapp.fcParent?_eq_some_iff`
* `Cslib.Complexity.LangeMcKenzieTapp.lmt_euler_round`

## Implementation notes

* `FencedCfg.inputSym`, `FencedCfg.workSyms`, `FencedCfg.action`, and `fcStepOf` eliminate
  repeated inline `let`-bindings and transition expressions across the Euler-tour lemmas.
* `fcIterParent_ne_self_of_acyclic` factors out the no-cycle argument shared by
  `fc_card_sub_lt` and `lmt_euler_non_spine_step`.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Finite fenced configurations `FencedCfg` -/

/-- Finite configuration of `paddedBoundaryTr` restricted to work-tape coordinates `[-S, S]`. -/
structure FencedCfg (K : ℕ) (State : Type) (input : List Bool) (S : ℕ) where
  /-- Control state of `paddedBoundaryTM`. -/
  q : PaddedBdState State
  /-- Position of the read-only input head in `[0, input.length + 1]`. -/
  inPos : Fin (input.length + 2)
  /-- Work-tape contents on `[-S, S]`, indexed by `Fin (2 * S + 1)`. -/
  tape : Fin K → Fin (2 * S + 1) → Option Bool
  /-- Work-tape head positions on `[-S, S]`, indexed by `Fin (2 * S + 1)`. -/
  head : Fin K → Fin (2 * S + 1)

noncomputable instance instFintypeFencedCfg {K : ℕ} {State : Type} [Fintype State]
    {input : List Bool} {S : ℕ} : Fintype (FencedCfg K State input S) :=
  Fintype.ofEquiv
    (PaddedBdState State × Fin (input.length + 2) × (Fin K → Fin (2 * S + 1) → Option Bool) ×
      (Fin K → Fin (2 * S + 1)))
    { toFun := fun ⟨q, p, t, h⟩ => ⟨q, p, t, h⟩
      invFun := fun c => ⟨c.q, c.inPos, c.tape, c.head⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

section FencedCoords

/-- Map a finite fence coordinate `x : Fin (2 * S + 1)` to its integer tape offset in `[-S, S]`. -/
@[expose] def fcToInt (S : ℕ) (x : Fin (2 * S + 1)) : ℤ := (x.val : ℤ) - (S : ℤ)

/-- Map an integer tape offset `z ∈ [-S, S]` back to its finite fence coordinate. -/
@[expose] def fcOfInt (S : ℕ) (z : ℤ) (h1 : -(S : ℤ) ≤ z) (h2 : z ≤ (S : ℤ)) : Fin (2 * S + 1) :=
  ⟨(z + (S : ℤ)).toNat, by omega⟩

private theorem fcToInt_bounds (S : ℕ) (x : Fin (2 * S + 1)) :
    -(S : ℤ) ≤ fcToInt S x ∧ fcToInt S x ≤ (S : ℤ) := by
  have hx := x.isLt
  unfold fcToInt
  omega

@[simp] theorem fcToInt_ofInt (S : ℕ) (z : ℤ) (h1 : -(S : ℤ) ≤ z) (h2 : z ≤ (S : ℤ)) :
    fcToInt S (fcOfInt S z h1 h2) = z := by
  unfold fcToInt fcOfInt
  dsimp only
  rw [Int.toNat_of_nonneg (by omega)]
  omega

private theorem fcOfInt_toInt (S : ℕ) (x : Fin (2 * S + 1)) :
    fcOfInt S (fcToInt S x) (fcToInt_bounds S x).1 (fcToInt_bounds S x).2 = x := by
  apply Fin.ext
  unfold fcOfInt fcToInt
  dsimp only
  omega

end FencedCoords

section FencedForest

variable {K : ℕ} {State : Type} {input : List Bool} {S : ℕ}

/-- Input symbol read at `u.inPos`. -/
abbrev FencedCfg.inputSym (u : FencedCfg K State input S) : Option Bool :=
  inputAt input u.inPos.val

/-- Work-tape symbols currently under all `K` heads of `u`. -/
abbrev FencedCfg.workSyms (u : FencedCfg K State input S) : Fin K → Option Bool :=
  fun i => u.tape i (u.head i)

/-- Action of `paddedBoundaryTr M` on fenced configuration `u`. -/
noncomputable abbrev FencedCfg.action (M : MultiTapeTM K Bool State)
    (u : FencedCfg K State input S) : Action K Bool (PaddedBdState State) :=
  paddedBoundaryTr M u.q u.inputSym u.workSyms

/-- Local transition record extracted from `u` when `lmtInpOk u.q u.inputSym = true`. -/
private def fcStepOf (u : FencedCfg K State input S) (hok : lmtInpOk u.q u.inputSym = true) :
    LmtStep K State :=
  ⟨u.q, u.inputSym, u.workSyms, hok⟩

/-- Work-tape contents of `u` extended by `none` outside `[-S, S]`. -/
@[expose] def fcTape (u : FencedCfg K State input S) (i : Fin K) (z : ℤ) : Option Bool :=
  if h : -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) then u.tape i (fcOfInt S z h.1 h.2) else none

/-- Integer work-tape head coordinates of `u`. -/
@[expose] def fcHeads (u : FencedCfg K State input S) (i : Fin K) : ℤ :=
  fcToInt S (u.head i)

@[simp] theorem fcTape_at_head (u : FencedCfg K State input S) (i : Fin K) :
    fcTape u i (fcHeads u i) = u.tape i (u.head i) := by
  unfold fcTape fcHeads
  rw [dite_eq_left (fcToInt_bounds S (u.head i)), fcOfInt_toInt]

/-- Initial fenced configuration `c_init` for non-empty `input` (`1 ≤ input.length`). -/
@[expose] def fcInit (hne : 1 ≤ input.length) (S : ℕ) : FencedCfg K State input S where
  q := .init
  inPos := ⟨1, by omega⟩
  tape := fun _ _ => none
  head := fun _ => ⟨S, by omega⟩

theorem fcTape_fcInit (hne : 1 ≤ input.length) (S : ℕ) :
    fcTape (fcInit (K := K) (State := State) hne S) = fun _ _ => none := by
  funext i z
  unfold fcTape fcInit
  split_ifs <;> rfl

theorem fcHeads_fcInit (hne : 1 ≤ input.length) (S : ℕ) :
    fcHeads (fcInit (K := K) (State := State) hne S) = originHeads K := by
  funext i
  simp [fcHeads, fcInit, fcToInt]

/-- Parent function in the fenced configuration graph `G_S`: `some v` if `u` is locally consistent
and `paddedBoundaryTr` keeps all heads inside `[-S, S]`, else `none` (`u` is a root of `G_S`). -/
@[expose] noncomputable def fcParent? (M : MultiTapeTM K Bool State)
    (u : FencedCfg K State input S) : Option (FencedCfg K State input S) :=
  if _hok : lmtInpOk u.q u.inputSym = true then
    let act := u.action M
    if hin : ∀ i : Fin K, -(S : ℤ) ≤ fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ) ∧
        fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ) ≤ (S : ℤ) then
      some
        { q := paddedBoundaryNext M u.q u.inputSym u.workSyms
          inPos := moveInputPos u.inPos act.inputTape
          tape := fun i x =>
            if x = u.head i then (act.workTapes i).1.getD (u.workSyms i) else u.tape i x
          head := fun i => fcOfInt S (fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ))
            (hin i).1 (hin i).2 }
    else none
  else none

/-- Iterated parent map along the fenced configuration forest `G_S`. -/
@[expose] noncomputable def fcIterParent (M : MultiTapeTM K Bool State) :
    ℕ → FencedCfg K State input S → Option (FencedCfg K State input S)
  | 0, u => some u
  | d + 1, u => (fcIterParent M d u).bind (fcParent? M)

private theorem fcIterParent_add (M : MultiTapeTM K Bool State) (a b : ℕ)
    (u : FencedCfg K State input S) :
    fcIterParent M (a + b) u = (fcIterParent M a u).bind (fcIterParent M b) := by
  induction b with
  | zero => simp [fcIterParent]
  | succ b ih =>
    rw [← Nat.add_assoc, fcIterParent, ih]
    cases fcIterParent M a u <;> rfl

private theorem fcIterParent_none_of_le (M : MultiTapeTM K Bool State) {d₁ d₂ : ℕ}
    {u : FencedCfg K State input S} (hle : d₁ ≤ d₂) (h : fcIterParent M d₁ u = none) :
    fcIterParent M d₂ u = none := by
  rw [← Nat.add_sub_of_le hle, fcIterParent_add, h]
  rfl

/-- `u` reaches `v` in the fenced forest `G_S`. -/
private def fcReaches (M : MultiTapeTM K Bool State) (u v : FencedCfg K State input S) : Prop :=
  ∃ d : ℕ, fcIterParent M d u = some v

private theorem fcReaches_trans {M : MultiTapeTM K Bool State} {u v w : FencedCfg K State input S}
    (h1 : fcReaches M u v) (h2 : fcReaches M v w) : fcReaches M u w := by
  obtain ⟨d₁, hd₁⟩ := h1
  obtain ⟨d₂, hd₂⟩ := h2
  refine ⟨d₁ + d₂, ?_⟩
  rw [fcIterParent_add, hd₁]
  exact hd₂

/-- Any node in an acyclic component (`∃ D, fcIterParent M D u = none`) cannot lie on a positive
cycle. -/
private theorem fcIterParent_ne_self_of_acyclic {M : MultiTapeTM K Bool State}
    {u : FencedCfg K State input S} (hacyc : ∃ D, fcIterParent M D u = none) {p : ℕ}
    (hp : 0 < p) : fcIterParent M p u ≠ some u := by
  intro hcyc
  obtain ⟨D, hD⟩ := hacyc
  have hloop : ∀ m : ℕ, fcIterParent M (m * p) u = some u := by
    intro m
    induction m with
    | zero => simp [fcIterParent]
    | succ m ih =>
      rw [Nat.succ_mul, fcIterParent_add, ih]
      exact hcyc
  have hnone := fcIterParent_none_of_le M (d₂ := D * p) (Nat.le_mul_of_pos_right D hp) hD
  rw [hloop D] at hnone
  cases hnone

open scoped Classical in
/-- Well-founded subtree size decrease: whenever `u` reaches a root, every child `v` of `u` has
strictly fewer descendants in `FencedCfg`. -/
private theorem fc_card_sub_lt [Fintype State] {M : MultiTapeTM K Bool State}
    {u v : FencedCfg K State input S} (hacyc : ∃ D, fcIterParent M D u = none)
    (hp : fcParent? M v = some u) :
    (Finset.univ.filter fun w => fcReaches M w v).card <
      (Finset.univ.filter fun w => fcReaches M w u).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact fcReaches_trans hw ⟨1, hp⟩
  · intro heq
    have hu_in : u ∈ Finset.univ.filter (fun w => fcReaches M w u) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, rfl⟩
    rw [← heq] at hu_in
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_in
    obtain ⟨d, hd⟩ := hu_in
    have hcyc : fcIterParent M (d + 1) u = some u := by
      rw [fcIterParent, hd]
      exact hp
    exact fcIterParent_ne_self_of_acyclic hacyc (Nat.succ_pos d) hcyc

theorem fcParent?_eq_some_iff (M : MultiTapeTM K Bool State) {v u : FencedCfg K State input S} :
    fcParent? M v = some u ↔
      ∃ (_ : lmtInpOk v.q v.inputSym = true),
        ∃ (hin : ∀ i : Fin K, -(S : ℤ) ≤ fcToInt S (v.head i) + (((v.action M).workTapes i).2 : ℤ) ∧
            fcToInt S (v.head i) + (((v.action M).workTapes i).2 : ℤ) ≤ (S : ℤ)),
          u = { q := paddedBoundaryNext M v.q v.inputSym v.workSyms
                inPos := moveInputPos v.inPos (v.action M).inputTape
                tape := fun i x =>
                  if x = v.head i then ((v.action M).workTapes i).1.getD (v.workSyms i)
                  else v.tape i x
                head := fun i => fcOfInt S
                  (fcToInt S (v.head i) + (((v.action M).workTapes i).2 : ℤ))
                  (hin i).1 (hin i).2 } := by
  unfold fcParent?
  constructor
  · intro h
    by_cases hok : lmtInpOk v.q v.inputSym = true
    · rw [dite_eq_left hok] at h
      dsimp only at h
      by_cases hin : ∀ i : Fin K,
          -(S : ℤ) ≤ fcToInt S (v.head i) + (((v.action M).workTapes i).2 : ℤ) ∧
          fcToInt S (v.head i) + (((v.action M).workTapes i).2 : ℤ) ≤ (S : ℤ)
      · rw [dite_eq_left hin] at h
        injection h with heq
        exact ⟨hok, hin, heq.symm⟩
      · rw [dite_eq_right hin] at h
        cases h
    · rw [dite_eq_right hok] at h
      cases h
  · rintro ⟨hok, hin, rfl⟩
    rw [dite_eq_left hok, dite_eq_left hin]

/-- Post-write data tapes at the midpoint of stepping forward from `u` along `u.action M`. -/
@[expose] noncomputable def fcMidTape (M : MultiTapeTM K Bool State)
    (u : FencedCfg K State input S) : Fin K → ℤ → Option Bool :=
  fun i z => if z = fcHeads u i then ((u.action M).workTapes i).1.getD (fcTape u i z)
    else fcTape u i z

/-- Stepping from `u` to its parent `p` updates `fcTape` exactly to `fcMidTape M u`. -/
theorem fcTape_of_fcParent? (M : MultiTapeTM K Bool State) {u p : FencedCfg K State input S}
    (hp : fcParent? M u = some p) : fcTape p = fcMidTape M u := by
  obtain ⟨_, _, hp_eq⟩ := (fcParent?_eq_some_iff M).mp hp
  funext i z
  rw [hp_eq]
  dsimp only [fcMidTape, fcTape, fcHeads]
  by_cases hz : z = fcToInt S (u.head i)
  · subst hz
    simp only [dite_eq_left (fcToInt_bounds S (u.head i)), fcOfInt_toInt, ↓reduceIte]
  · simp only [hz, ↓reduceIte]
    by_cases h1 : -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ)
    · simp only [h1, and_self, ↓reduceDIte]
      have hne : fcOfInt S z h1.1 h1.2 ≠ u.head i := by
        intro heq
        have hval := congrArg (fcToInt S) heq
        rw [fcToInt_ofInt] at hval
        exact hz hval
      simp only [hne, ↓reduceIte]
    · simp only [h1, ↓reduceDIte]

private theorem fcHeads_shift_inRange (u : FencedCfg K State input S) (dW : Fin K → SignType)
    (i : Fin K) :
    -((S + 1 : ℕ) : ℤ) ≤ fcHeads u i + (dW i : ℤ) ∧
      fcHeads u i + (dW i : ℤ) ≤ ((S + 1 : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := fcToInt_bounds S (u.head i)
  have hd : -1 ≤ (dW i : ℤ) ∧ (dW i : ℤ) ≤ 1 := by cases dW i <;> decide
  dsimp only [fcHeads]
  push_cast
  omega

private theorem fcIterParent_succ_eq_some (M : MultiTapeTM K Bool State) {m : ℕ}
    {c u : FencedCfg K State input S} (h : fcIterParent M (m + 1) c = some u) :
    ∃ u', fcIterParent M m c = some u' ∧ fcParent? M u' = some u := by
  rw [fcIterParent] at h
  cases hm : fcIterParent M m c with
  | none =>
    rw [hm] at h
    cases h
  | some u' =>
    rw [hm] at h
    exact ⟨u', rfl, h⟩

private theorem fc_iterParent_bdWeakQ (M : MultiTapeTM K Bool State) (hne : 1 ≤ input.length) :
    ∀ m (u : FencedCfg K State input S),
      fcIterParent M m (fcInit hne S) = some u → BdWeakQ u.q u.inPos := by
  intro m
  induction m with
  | zero =>
    intro u hu
    injection hu with h
    subst h
    simp [fcInit, BdWeakQ, hne]
  | succ m ih =>
    intro u hu
    obtain ⟨u', hm, hpar⟩ := fcIterParent_succ_eq_some M hu
    obtain ⟨hok', _, heq⟩ := (fcParent?_eq_some_iff M).mp hpar
    rw [heq]
    exact (bdWeakQ_forward M hne (w := u'.workSyms) (ih u' hm) hok').2

private theorem fc_parent_ne_init (M : MultiTapeTM K Bool State)
    {a b : FencedCfg K State input S} (hab : fcParent? M a = some b) : b.q ≠ .init := by
  obtain ⟨_, _, heq⟩ := (fcParent?_eq_some_iff M).mp hab
  rw [heq]
  exact paddedBoundaryNext_ne_init M _ _ _

private theorem fc_parent_step_q (M : MultiTapeTM K Bool State)
    {a b : FencedCfg K State input S} (hab : fcParent? M a = some b)
    (hok : lmtInpOk a.q a.inputSym = true) :
    lmtStepNext M (fcStepOf a hok) = b.q := by
  obtain ⟨_, _, heq⟩ := (fcParent?_eq_some_iff M).mp hab
  rw [heq]
  rfl

/-- Local backward injectivity of `fcParent?`: two `BdWeakQ` configurations sharing the same parent
`u` and the same local transition record `(q, inputSym, workSyms)` are identical. -/
private theorem fc_unique_child_of_step (M : MultiTapeTM K Bool State) (hne : 1 ≤ input.length)
    {v u' u : FencedCfg K State input S}
    (hv_wk : BdWeakQ v.q v.inPos) (hu'_wk : BdWeakQ u'.q u'.inPos)
    (hv_par : fcParent? M v = some u) (hu'_par : fcParent? M u' = some u)
    (hv_q : v.q = u'.q) (hv_inp : v.inputSym = u'.inputSym) (hv_sym : v.workSyms = u'.workSyms) :
    v = u' := by
  obtain ⟨hok_v, _, hvu⟩ := (fcParent?_eq_some_iff M).mp hv_par
  obtain ⟨hok_u', _, huu⟩ := (fcParent?_eq_some_iff M).mp hu'_par
  have hact_eq : v.action M = u'.action M := by
    dsimp only [FencedCfg.action]
    rw [hv_q, hv_inp, hv_sym]
  -- Input head positions agree by injectivity of non-clamping moves.
  have hpos_eq : v.inPos = u'.inPos := by
    have hmv : moveInputPos v.inPos (u'.action M).inputTape =
        moveInputPos u'.inPos (u'.action M).inputTape := by
      have h1 := congrArg FencedCfg.inPos hvu.symm
      dsimp only at h1
      rw [hact_eq] at h1
      have h2 := congrArg FencedCfg.inPos huu.symm
      dsimp only at h2
      exact h1.trans h2.symm
    have hfw1 := bdWeakQ_forward M hne (w := v.workSyms) hv_wk hok_v
    have hfw2 := bdWeakQ_forward M hne (w := u'.workSyms) hu'_wk hok_u'
    change ((v.inPos.val = 0 → (v.action M).inputTape ≠ .neg) ∧
        (v.inPos.val = input.length + 1 → (v.action M).inputTape ≠ .pos)) ∧ _ at hfw1
    rw [hact_eq] at hfw1
    exact moveInputPos_injective_of_noClamp hfw1.1 hfw2.1 hmv
  -- Work-tape head positions agree by canceling the shared head shifts.
  have hhd_eq : v.head = u'.head := funext fun i => by
    have h1 := congrFun (congrArg FencedCfg.head hvu.symm) i
    have h2 := congrFun (congrArg FencedCfg.head huu.symm) i
    dsimp only at h1 h2
    have h3 := congrArg (fcToInt S) (h1.trans h2.symm)
    rw [fcToInt_ofInt, fcToInt_ofInt, hact_eq] at h3
    have h4 : fcToInt S (v.head i) = fcToInt S (u'.head i) := by omega
    apply Fin.ext
    unfold fcToInt at h4
    omega
  -- Work-tape contents agree at the head by `hv_sym` and off the head from the shared parent `u`.
  have htp_eq : v.tape = u'.tape := funext fun i => funext fun x => by
    by_cases hx : x = u'.head i
    · subst hx
      have hhi := congrFun hhd_eq i
      rw [← hhi]
      exact (congrFun hv_sym i).trans (congrArg (u'.tape i) hhi.symm)
    · have h1 := congrFun (congrFun (congrArg FencedCfg.tape (hvu.symm.trans huu)) i) x
      dsimp only at h1
      rw [hhd_eq, ite_eq_right hx, ite_eq_right hx] at h1
      exact h1
  cases v
  cases u'
  congr 1

private theorem not_cInit_of_ne_fcInit (hne : 1 ≤ input.length) {v : FencedCfg K State input S}
    (hvq : v.q = .init) (hne_init : v ≠ fcInit hne S) :
    ¬ (fcHeads v = originHeads K ∧ v.inPos.val = 1 ∧
      ∀ i : Fin K, TapeBlankOn S (fcTape v i)) := by
  rintro ⟨hh, hip, hbl⟩
  apply hne_init
  cases v with
  | mk vq vp vt vh =>
    dsimp only at hvq hh hip hbl
    subst hvq
    congr 1
    · exact Fin.ext hip
    · funext i x
      have hx := hbl i (fcToInt S x) (fcToInt_bounds S x).1 (fcToInt_bounds S x).2
      unfold fcTape at hx
      rwa [dite_eq_left (fcToInt_bounds S x), fcOfInt_toInt] at hx
    · funext i
      have hi := congrFun hh i
      dsimp only [fcHeads, fcToInt, originHeads] at hi
      apply Fin.ext
      dsimp only [fcInit]
      omega

end FencedForest

/-! ### Single-edge Euler tour steps -/

section EulerPrimitives

variable {k : ℕ} {State : Type} [Fintype State]
variable (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {S : ℕ}

/-- Lifting `FencedCfg` into a configuration of `lmtTM M emptyAns` at state `st`. -/
@[expose] def fcLift (st : Option (LmtState (k + 1) State M))
    (u : FencedCfg (k + 1) State input S) :
    Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input :=
  lmtCfg M st u.inPos (fcTape u) (fun _ => fenceTape S) (fcHeads u) []

private theorem inRange_fcLift {B : ℕ} (hSB : S ≤ B) (st : Option (LmtState (k + 1) State M))
    (u : FencedCfg (k + 1) State input S) : InRange B (fcLift M st u) :=
  inRange_lmtCfg fun i => by
    dsimp only [fcHeads]
    obtain ⟨h1, h2⟩ := fcToInt_bounds S (u.head i)
    have hSB' : (S : ℤ) ≤ (B : ℤ) := by exact_mod_cast hSB
    omega

private theorem isSome_fenceTape_iff (S : ℕ) (z : ℤ) :
    (fenceTape S z).isSome = true ↔ -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) := by
  unfold fenceTape
  split_ifs with h0 hin
  · subst h0
    simp
  · simp [hin]
  · simp [hin]

private theorem inFenceBool_fcLift (st : Option (LmtState (k + 1) State M))
    (u : FencedCfg (k + 1) State input S) :
    inFenceBool (lmtCfg M st u.inPos (fcTape u) (fun _ => fenceTape S)
      (fcHeads u) []).workTapeSymbols = true := by
  simp only [inFenceBool, decide_eq_true_eq, lmtCfg_wMark, isSome_fenceTape_iff]
  intro i
  exact fcToInt_bounds S (u.head i)

/-- Shifted probe input-head position reached from `u` by applying `-(r.action M).inputTape`. -/
private noncomputable abbrev probeInPos (u : FencedCfg (k + 1) State input S)
    (r : LmtStep (k + 1) State) : Fin (input.length + 2) :=
  moveInputPos u.inPos (-(r.action M).inputTape)

/-- Shifted probe work-tape head coordinates reached from `u` by applying `-r`. -/
private noncomputable abbrev probeHeads (u : FencedCfg (k + 1) State input S)
    (r : LmtStep (k + 1) State) : Fin (k + 1) → ℤ :=
  fun i => fcHeads u i + ((-((r.action M).workTapes i).2 : SignType) : ℤ)

/-- Shifted probe configuration reached from `u` by applying `-r` in lockstep. -/
private noncomputable def probeCfg (u : FencedCfg (k + 1) State input S)
    (r : LmtStep (k + 1) State) (st : Option (LmtState (k + 1) State M)) :
    Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input :=
  lmtCfg M st (probeInPos M u r) (fcTape u) (fun _ => fenceTape S) (probeHeads M u r) []

private theorem inRange_probeCfg (u : FencedCfg (k + 1) State input S)
    (r : LmtStep (k + 1) State) (st : Option (LmtState (k + 1) State M)) :
    InRange (S + 1) (probeCfg M u r st) :=
  inRange_lmtCfg fun i => fcHeads_shift_inRange u (fun j => -((r.action M).workTapes j).2) i

private theorem inRange_lmtCfg_fcHeads (u : FencedCfg (k + 1) State input S)
    (st : Option (LmtState (k + 1) State M)) (dT : Fin (k + 1) → ℤ → Option Bool) :
    InRange (S + 1) (lmtCfg M st u.inPos dT (fun _ => fenceTape S) (fcHeads u) []) :=
  inRange_lmtCfg fun i => by
    dsimp only [fcHeads]
    obtain ⟨h1, h2⟩ := fcToInt_bounds S (u.head i)
    push_cast
    omega

/-- Pre-image reconstruction from a matching `probeMatchBool`: constructs the unique in-fence
child `v` of `u` transitioning via `r` and records its head coordinates and input/work symbols. -/
private theorem fcParent?_of_probeMatch
    (u : FencedCfg (k + 1) State input S) (r : LmtStep (k + 1) State) (f : Option Bool)
    (hq_r : lmtStepNext M r = u.q) (hwk : BdWeakQ u.q u.inPos)
    (hmat : probeMatchBool M r (probeCfg M u r (some (.fromProbe r f))).inputSymbol
      (probeCfg M u r (some (.fromProbe r f))).workTapeSymbols = true) :
    ∃ v : FencedCfg (k + 1) State input S,
      fcParent? M v = some u ∧ v.q = r.state ∧ v.inPos = probeInPos M u r ∧
      v.inputSym = r.input ∧ v.workSyms = r.work ∧ BdWeakQ v.q v.inPos ∧
      (∀ i, fcHeads v i = probeHeads M u r i) ∧
      (∀ i, fcTape u i (probeHeads M u r i) = lmtPostWork M r i) ∧
      (∀ i z, (if z = probeHeads M u r i then r.work i else fcTape u i z) = fcTape v i z) := by
  let act := r.action M
  let pos' := probeInPos M u r
  let heads' := probeHeads M u r
  have hbw := bdWeakQ_backward M r (by rwa [hq_r])
  have hmat' : (∀ i : Fin (k + 1), (fenceTape S (heads' i)).isSome = true) ∧
      inputAt input pos'.val = r.input ∧
      ∀ i : Fin (k + 1), fcTape u i (heads' i) = lmtPostWork M r i := by
    simp only [probeCfg, probeMatchBool, inFenceBool, Bool.and_eq_true, decide_eq_true_eq,
      Cfg.inputSymbol_eq_inputAt, lmtCfg_wMark, lmtCfg_wData] at hmat
    obtain ⟨h1, h2, h3⟩ := hmat
    exact ⟨h1, h2, h3⟩
  obtain ⟨hmark_some, hinp_eq, hpost_eq⟩ := hmat'
  have hin_h : ∀ i : Fin (k + 1), -(S : ℤ) ≤ heads' i ∧ heads' i ≤ (S : ℤ) := fun i => by
    have hs := hmark_some i
    unfold fenceTape at hs
    split_ifs at hs with h0 hin
    · omega
    · exact hin
    · cases hs
  -- Construct the pre-image fenced configuration `v` by restoring `r.work` under `heads'`.
  let v : FencedCfg (k + 1) State input S :=
    { q := r.state
      inPos := pos'
      tape := fun i x => if x = fcOfInt S (heads' i) (hin_h i).1 (hin_h i).2 then r.work i
        else u.tape i x
      head := fun i => fcOfInt S (heads' i) (hin_h i).1 (hin_h i).2 }
  have hv_hd : ∀ i, fcHeads v i = heads' i :=
    fun i => fcToInt_ofInt S (heads' i) (hin_h i).1 (hin_h i).2
  have hv_sym : v.workSyms = r.work := funext fun i => by simp [FencedCfg.workSyms, v]
  have hact_eq : v.action M = act := by
    dsimp only [FencedCfg.action, FencedCfg.inputSym]
    rw [hv_sym]
    simp only [v, hinp_eq, act, LmtStep.action]
  have hstep_back : ∀ i, fcToInt S (v.head i) + ((act.workTapes i).2 : ℤ) = fcToInt S (u.head i) :=
    fun i => by
      have hvi : fcToInt S (v.head i) = heads' i := hv_hd i
      rw [hvi]
      simp only [heads', probeHeads, fcHeads, SignType.coe_neg, act]
      ring
  -- Verify `fcParent? M v = some u`.
  have hv_par : fcParent? M v = some u := by
    rw [fcParent?_eq_some_iff]
    refine ⟨?_, fun i => ?_, ?_⟩
    · simp only [v, FencedCfg.inputSym, hinp_eq]
      exact r.inpOk
    · rw [hact_eq, hstep_back i]
      exact fcToInt_bounds S (u.head i)
    · cases u with
      | mk uq up ut uh =>
        congr 1
        · dsimp only [FencedCfg.inputSym]
          rw [hv_sym]
          simpa only [v, hinp_eq, lmtStepNext] using hq_r.symm
        · rw [hact_eq]
          exact hbw.move_cancel.symm
        · funext i x
          by_cases hx : x = v.head i
          · subst hx
            rw [hact_eq, hv_sym]
            simp only [↓reduceIte, v]
            have hpw := hpost_eq i
            unfold fcTape at hpw
            rw [dite_eq_left (hin_h i)] at hpw
            exact hpw
          · simp only [hx, ↓reduceIte, v]
        · funext i
          apply Fin.ext
          simp only [hact_eq, hstep_back i]
          exact (congrArg Fin.val (fcOfInt_toInt S (uh i))).symm
  refine ⟨v, hv_par, rfl, rfl, hinp_eq, hv_sym, hbw.bdWeakQ_pre hinp_eq, hv_hd, hpost_eq,
    fun i z => ?_⟩
  by_cases hz : z = heads' i
  · subst hz
    rw [ite_eq_left rfl]
    unfold fcTape
    rw [dite_eq_left (hin_h i)]
    simp only [v, ↓reduceIte]
  · rw [ite_eq_right hz]
    unfold fcTape
    split_ifs with h1
    · have hne_x : fcOfInt S z h1.1 h1.2 ≠ fcOfInt S (heads' i) (hin_h i).1 (hin_h i).2 := by
        intro heq
        have hval := congrArg (fcToInt S) heq
        rw [fcToInt_ofInt, fcToInt_ofInt] at hval
        exact hz hval
      simp only [v, hne_x, ↓reduceIte]
    · rfl

/-- Probe-hit branch of `lmt_euler_probe_step`: when `probeMatchBool` holds at `probeCfg`,
constructs the in-fence child `v` with `fcParent? M v = some u` and reaches child entry. -/
private theorem lmt_euler_probe_hit (u : FencedCfg (k + 1) State input S)
    (r : LmtStep (k + 1) State) (f : Option Bool) (hq_r : lmtStepNext M r = u.q)
    (hwk : BdWeakQ u.q u.inPos)
    (hmat : probeMatchBool M r (probeCfg M u r (some (.fromProbe r f))).inputSymbol
      (probeCfg M u r (some (.fromProbe r f))).workTapeSymbols = true) :
    ∃ v : FencedCfg (k + 1) State input S,
      fcParent? M v = some u ∧ v.q = r.state ∧ v.inputSym = r.input ∧ v.workSyms = r.work ∧
      BdWeakQ v.q v.inPos ∧
      ReachesWithin M emptyAns (S + 1) (probeCfg M u r (some (.fromProbe r f)))
        (fcLift M (some (match v.q with
          | .init => .chk0 f
          | q => .atChild q ⟨0, Nat.succ_pos _⟩ f)) v) := by
  obtain ⟨v, hv_par, hv_q, hv_pos, hv_inp, hv_sym, hv_wk, hv_hd, hpw, hv_tape⟩ :=
    fcParent?_of_probeMatch M u r f hq_r hwk hmat
  have hs3 := lmt_reaches_noop M emptyAns (q := .fromProbe r f) (q' := .enterChild r f)
    (inRange_probeCfg M u r _) (by
      dsimp only [lmtTr]
      rw [ite_eq_left (by simpa only [probeCfg] using hmat)])
  have hs4 : ReachesWithin M emptyAns (S + 1) (probeCfg M u r (some (.enterChild r f)))
      (fcLift M (some (match v.q with | .init => .chk0 f | q => .atChild q ⟨0, Nat.succ_pos _⟩ f))
        v) := by
    refine ReachesWithin.step ?_ (inRange_probeCfg M u r _) (inRange_fcLift M (by omega) _ v)
    rw [step_of_state (q := .enterChild r f) rfl, lmtTM_tr]
    dsimp only [lmtTr, probeCfg]
    have hcond : (lmtCfg M (some (.enterChild r f)) v.inPos (fcTape u) (fun _ => fenceTape S)
        (fcHeads v) []).inputSymbol = r.input ∧
        ∀ i : Fin (k + 1), wData (lmtCfg M (some (.enterChild r f)) v.inPos (fcTape u)
          (fun _ => fenceTape S) (fcHeads v) []).workTapeSymbols i = lmtPostWork M r i := by
      refine ⟨?_, fun i => ?_⟩
      · rw [Cfg.inputSymbol_eq_inputAt]
        exact hv_inp
      · rw [lmtCfg_wData, hv_hd i]
        exact hpw i
    have hcond' : (lmtCfg M (some (.enterChild r f)) (probeInPos M u r) (fcTape u)
        (fun _ => fenceTape S) (probeHeads M u r) []).inputSymbol = r.input ∧
        ∀ i : Fin (k + 1), wData (lmtCfg M (some (.enterChild r f)) (probeInPos M u r) (fcTape u)
          (fun _ => fenceTape S) (probeHeads M u r) []).workTapeSymbols i = lmtPostWork M r i := by
      simpa only [hv_pos, funext hv_hd] using hcond
    rw [ite_eq_left hcond', apply_dataWriteAct_lmtCfg]
    unfold fcLift
    rw [hv_q, hv_pos]
    congr 1
    · funext i z
      simpa only [Option.getD_some] using hv_tape i z
    · exact funext fun i => (hv_hd i).symm
  exact ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, hs3.trans hs4⟩

/-- Probe-miss branch of `lmt_euler_probe_step`: when `probeMatchBool` is false at `probeCfg`, no
`BdWeakQ` child `v` transitions to `u` via `r`, and `lmtTM` returns cleanly to
`atChild u.q (j + 1)`. -/
private theorem lmt_euler_probe_miss (hne : 1 ≤ input.length)
    (u : FencedCfg (k + 1) State input S) (hwk : BdWeakQ u.q u.inPos)
    (j : Fin (inSteps M u.q).length) (f : Option Bool)
    (hmat : ¬ probeMatchBool M ((inSteps M u.q)[j.val]'j.isLt)
      (probeCfg M u ((inSteps M u.q)[j.val]'j.isLt)
        (some (.fromProbe ((inSteps M u.q)[j.val]'j.isLt) f))).inputSymbol
      (probeCfg M u ((inSteps M u.q)[j.val]'j.isLt)
        (some (.fromProbe ((inSteps M u.q)[j.val]'j.isLt) f))).workTapeSymbols = true) :
    (∀ v : FencedCfg (k + 1) State input S,
      BdWeakQ v.q v.inPos → fcParent? M v = some u →
        ¬ (v.q = ((inSteps M u.q)[j.val]'j.isLt).state ∧
          v.inputSym = ((inSteps M u.q)[j.val]'j.isLt).input ∧
          v.workSyms = ((inSteps M u.q)[j.val]'j.isLt).work)) ∧
    ReachesWithin M emptyAns (S + 1)
      (probeCfg M u ((inSteps M u.q)[j.val]'j.isLt)
        (some (.fromProbe ((inSteps M u.q)[j.val]'j.isLt) f)))
      (fcLift M (some (.atChild u.q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ f)) u) := by
  let r := (inSteps M u.q)[j.val]'j.isLt
  have hq_r : lmtStepNext M r = u.q := (mem_inSteps M u.q r).mp (List.getElem_mem j.isLt)
  have hj_r : (stepIdx M r).val = j.val := stepIdx_getElem M u.q j
  have hbw := bdWeakQ_backward M r (by rwa [hq_r])
  let act := r.action M
  let pos' := probeInPos M u r
  let heads' := probeHeads M u r
  -- No `BdWeakQ` child `v` of `u` can match `r`, otherwise `probeMatchBool` would be `true`.
  have hno_child : ∀ v : FencedCfg (k + 1) State input S,
      BdWeakQ v.q v.inPos → fcParent? M v = some u →
      ¬ (v.q = r.state ∧ v.inputSym = r.input ∧ v.workSyms = r.work) := by
    intro v hv_bd hvp ⟨hvq, hvinp, hvw⟩
    apply hmat
    obtain ⟨hok_v, hin_v, hu_eq⟩ := (fcParent?_eq_some_iff M).mp hvp
    have hact_v : v.action M = act := by
      dsimp only [FencedCfg.action, act, LmtStep.action]
      rw [hvq, hvinp, hvw]
    have hfw := bdWeakQ_forward M hne (w := v.workSyms) hv_bd hok_v
    have hnc_v : (v.inPos.val = 0 → act.inputTape ≠ .neg) ∧
        (v.inPos.val = input.length + 1 → act.inputTape ≠ .pos) := by
      simpa only [FencedCfg.action, hact_v] using hfw.1
    have hpos_v : pos' = v.inPos := by
      have hup : u.inPos = moveInputPos v.inPos act.inputTape := by
        simpa only [hact_v] using congrArg FencedCfg.inPos hu_eq
      dsimp only [pos', probeInPos]
      rw [hup]
      exact moveInputPos_neg_moveInputPos hnc_v
    have hhd_v : ∀ i : Fin (k + 1), heads' i = fcHeads v i := fun i => by
      have huh := congrFun (congrArg FencedCfg.head hu_eq) i
      dsimp only [heads', probeHeads, fcHeads] at huh ⊢
      rw [huh, fcToInt_ofInt, hact_v]
      simp only [SignType.coe_neg]
      ring
    simp only [probeCfg, probeMatchBool, inFenceBool, Bool.and_eq_true, decide_eq_true_eq,
      Cfg.inputSymbol_eq_inputAt, lmtCfg_wMark, lmtCfg_wData]
    dsimp only [pos', act, r] at hpos_v
    dsimp only [heads', act, r] at hhd_v
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · rw [hhd_v i, isSome_fenceTape_iff]
      exact fcToInt_bounds S (v.head i)
    · rw [hpos_v]
      exact hvinp
    · rw [hhd_v i]
      unfold fcTape fcHeads
      rw [dite_eq_left (fcToInt_bounds S (v.head i)), fcOfInt_toInt]
      have htp_u := congrFun (congrFun (congrArg FencedCfg.tape hu_eq) i) (v.head i)
      dsimp only at htp_u
      rw [htp_u, ite_eq_left rfl, hact_v, congrFun hvw i]
      rfl
  -- Execute the 3-step return: `fromProbe → moveFwd → afterMoveFwd → atChild u.q (j + 1)`.
  have hs3 : ReachesWithin M emptyAns (S + 1) (probeCfg M u r (some (.fromProbe r f)))
      (probeCfg M u r (some (.moveFwd r f))) :=
    lmt_reaches_noop M emptyAns (inRange_probeCfg M u r _) (by
      dsimp only [lmtTr]
      rw [ite_eq_right (by simpa only [probeCfg] using hmat)])
  have hs4 : ReachesWithin M emptyAns (S + 1) (probeCfg M u r (some (.moveFwd r f)))
      (fcLift M (some (.afterMoveFwd r f)) u) :=
    lmt_reaches_lockstep M emptyAns (inRange_probeCfg M u r _) (inRange_fcLift M (by omega) _ u)
      rfl hbw.move_cancel (funext fun i => by
        simp only [probeHeads, SignType.coe_neg]
        ring)
  have hs5 : ReachesWithin M emptyAns (S + 1) (fcLift M (some (.afterMoveFwd r f)) u)
      (fcLift M (some (.atChild u.q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ f)) u) :=
    lmt_reaches_noop M emptyAns (inRange_fcLift M (by omega) _ u) (by
      dsimp only [lmtTr]
      rw [inFenceBool_fcLift, ite_eq_left rfl]
      exact congrArg (fun x => noopAct (some x)) (atChild_congr hq_r (by simp [hj_r])))
  exact ⟨hno_child, (hs3.trans hs4).trans hs5⟩

/-- Exact characterization of when a candidate `r = (inSteps M u.q)[j]` yields a valid in-fence
child `v` of `u`: either `lmtTM` enters that child `v`, or no `BdWeakQ` child uses `r` and
`lmtTM` advances to `atChild u.q (j + 1)`. -/
private theorem lmt_euler_probe_step (hne : 1 ≤ input.length)
    (u : FencedCfg (k + 1) State input S) (hwk : BdWeakQ u.q u.inPos)
    (j : Fin (inSteps M u.q).length) (f : Option Bool) :
    (∃ v : FencedCfg (k + 1) State input S,
        fcParent? M v = some u ∧ v.q = ((inSteps M u.q)[j.val]'j.isLt).state ∧
        v.inputSym = ((inSteps M u.q)[j.val]'j.isLt).input ∧
        v.workSyms = ((inSteps M u.q)[j.val]'j.isLt).work ∧
        BdWeakQ v.q v.inPos ∧
        ReachesWithin M emptyAns (S + 1)
          (fcLift M (some (.atChild u.q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ f)) u)
          (fcLift M (some (match v.q with
            | .init => .chk0 f
            | q => .atChild q ⟨0, Nat.succ_pos _⟩ f)) v)) ∨
    ((∀ v : FencedCfg (k + 1) State input S,
        BdWeakQ v.q v.inPos → fcParent? M v = some u →
          ¬ (v.q = ((inSteps M u.q)[j.val]'j.isLt).state ∧
            v.inputSym = ((inSteps M u.q)[j.val]'j.isLt).input ∧
            v.workSyms = ((inSteps M u.q)[j.val]'j.isLt).work)) ∧
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (.atChild u.q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ f)) u)
        (fcLift M (some (.atChild u.q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ f)) u)) := by
  let r := (inSteps M u.q)[j.val]'j.isLt
  have hq_r : lmtStepNext M r = u.q := (mem_inSteps M u.q r).mp (List.getElem_mem j.isLt)
  have hs1 : ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ f)) u)
      (fcLift M (some (.moveBack r f)) u) :=
    lmt_reaches_noop M emptyAns (inRange_fcLift M (by omega) _ u) (by
      dsimp only [lmtTr]
      rw [dite_eq_left j.isLt, inFenceBool_fcLift, ite_eq_left rfl])
  have hs2 : ReachesWithin M emptyAns (S + 1) (fcLift M (some (.moveBack r f)) u)
      (probeCfg M u r (some (.fromProbe r f))) :=
    lmt_reaches_lockstep M emptyAns (inRange_fcLift M (by omega) _ u) (inRange_probeCfg M u r _)
      rfl rfl rfl
  let cfgP := probeCfg M u r (some (.fromProbe r f))
  by_cases hmat : probeMatchBool M r cfgP.inputSymbol cfgP.workTapeSymbols = true
  · left
    obtain ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, hhit⟩ :=
      lmt_euler_probe_hit M emptyAns u r f hq_r hwk hmat
    exact ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, (hs1.trans hs2).trans hhit⟩
  · right
    obtain ⟨hno, hmiss⟩ := lmt_euler_probe_miss M emptyAns hne u hwk j f hmat
    exact ⟨hno, (hs1.trans hs2).trans hmiss⟩

/-- Single data-write step from `atChild u.q len f` to `fromUp (fcStepOf u hok) f` when `lmtInpOk`
holds at `u`. -/
private theorem lmt_atChild_end_to_fromUp (u : FencedCfg (k + 1) State input S)
    (hok : lmtInpOk u.q u.inputSym = true) (f : Option Bool) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
      (lmtCfg M (some (.fromUp (fcStepOf u hok) f)) u.inPos (fcMidTape M u)
        (fun _ => fenceTape S) (fcHeads u) []) := by
  refine ReachesWithin.step ?_ (inRange_fcLift M (by omega) _ u) (inRange_lmtCfg_fcHeads M u _ _)
  rw [step_of_state (q := .atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f) rfl,
    lmtTM_tr]
  dsimp only [lmtTr]
  have hin_sym : (fcLift M (some (.atChild u.q
    ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u).inputSymbol = u.inputSym :=
    Cfg.inputSymbol_eq_inputAt _
  have hwd : wData (fcLift M (some (.atChild u.q
    ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u).workTapeSymbols = u.workSyms :=
    funext fun i => by simp [fcLift]
  rw [dite_eq_right (lt_irrefl _), hin_sym, dite_eq_left hok, hwd]
  unfold fcLift
  rw [apply_dataWriteAct_lmtCfg]
  rfl

/-- `probeMatchBool` holds at the post-write midpoint `(u.inPos, fcMidTape M u, fcHeads u)`. -/
private theorem probeMatchBool_at_mid (u : FencedCfg (k + 1) State input S)
    (hok : lmtInpOk u.q u.inputSym = true) (st : Option (LmtState (k + 1) State M)) :
    probeMatchBool M (fcStepOf u hok)
      (lmtCfg M st u.inPos (fcMidTape M u) (fun _ => fenceTape S) (fcHeads u) []).inputSymbol
      (lmtCfg M st u.inPos (fcMidTape M u) (fun _ => fenceTape S) (fcHeads u) []).workTapeSymbols =
      true := by
  simp only [probeMatchBool, inFenceBool, Bool.and_eq_true, decide_eq_true_eq,
    Cfg.inputSymbol_eq_inputAt, lmtCfg_wMark, lmtCfg_wData]
  refine ⟨fun i => ?_, rfl, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ := fcToInt_bounds S (u.head i)
    unfold fenceTape fcHeads
    split_ifs <;> first | rfl | omega
  · simp [fcMidTape, fcStepOf, lmtPostWork, LmtStep.action]

/-- Stepping UP from `atChild u.q len f` to `atChild p.q (j + 1) f` when `fcParent? M u = some p`
(where `r = fcStepOf u hok` and `j = stepIdx M r`). -/
private theorem lmt_euler_step_up (u p : FencedCfg (k + 1) State input S)
    (hp : fcParent? M u = some p) (f : Option Bool) :
    ∃ (hok : lmtInpOk u.q u.inputSym = true),
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
        (fcLift M (some (.atChild p.q
          ⟨(stepIdx M (fcStepOf u hok)).val + 1, by
            rw [← fc_parent_step_q M hp hok]
            exact Nat.succ_lt_succ (stepIdx M (fcStepOf u hok)).isLt⟩ f)) p) := by
  obtain ⟨hok, hin, hp_eq⟩ := (fcParent?_eq_some_iff M).mp hp
  refine ⟨hok, ?_⟩
  let r : LmtStep (k + 1) State := fcStepOf u hok
  have hpq : lmtStepNext M r = p.q := fc_parent_step_q M hp hok
  -- The post-write data tape at `u` equals the parent tape `fcTape p`.
  have hdTmid_eq : fcMidTape M u = fcTape p := (fcTape_of_fcParent? M hp).symm
  -- Chain `atChild → fromUp → moveFwd → afterMoveFwd → atChild p.q (stepIdx + 1)`.
  have hs1 : ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
      (lmtCfg M (some (.fromUp r f)) u.inPos (fcTape p) (fun _ => fenceTape S) (fcHeads u) []) := by
    rw [← hdTmid_eq]
    exact lmt_atChild_end_to_fromUp M emptyAns u hok f
  have hs2 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.fromUp r f)) u.inPos (fcTape p) (fun _ => fenceTape S) (fcHeads u) [])
      (lmtCfg M (some (.moveFwd r f)) u.inPos (fcTape p) (fun _ => fenceTape S) (fcHeads u) []) :=
    lmt_reaches_noop M emptyAns (inRange_lmtCfg_fcHeads M u _ _) (by
      dsimp only [lmtTr]
      have hmid : probeMatchBool M r
          (lmtCfg M (some (.fromUp r f)) u.inPos (fcTape p) (fun _ => fenceTape S)
            (fcHeads u) []).inputSymbol
          (lmtCfg M (some (.fromUp r f)) u.inPos (fcTape p) (fun _ => fenceTape S)
            (fcHeads u) []).workTapeSymbols = true := by
        rw [← hdTmid_eq]
        exact probeMatchBool_at_mid M u hok (some (.fromUp r f))
      rw [ite_eq_left hmid])
  have hs3 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.moveFwd r f)) u.inPos (fcTape p) (fun _ => fenceTape S) (fcHeads u) [])
      (fcLift M (some (.afterMoveFwd r f)) p) :=
    lmt_reaches_lockstep M emptyAns (inRange_lmtCfg_fcHeads M u _ _)
      (inRange_fcLift M (by omega) _ p) rfl (by
        rw [hp_eq]
        rfl) (funext fun i => by
        rw [hp_eq]
        dsimp only [fcHeads]
        exact (fcToInt_ofInt S _ _ _).symm)
  have hs4 : ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.afterMoveFwd r f)) p)
      (fcLift M (some (.atChild p.q
        ⟨(stepIdx M r).val + 1, by
          rw [← hpq]
          exact Nat.succ_lt_succ (stepIdx M r).isLt⟩ f)) p) :=
    lmt_reaches_noop M emptyAns (inRange_fcLift M (by omega) _ p) (by
      dsimp only [lmtTr]
      rw [inFenceBool_fcLift, ite_eq_left rfl]
      exact congrArg (fun x => noopAct (some x)) (atChild_congr hpq rfl))
  exact ((hs1.trans hs2).trans hs3).trans hs4

/-- Fence-boundary root bounce: when `fcParent? M u = none`, `u.q ≠ .init`, and `lmtInpOk` holds
at `u`, stepping forward leaves `[-S, S]`, bounces off `afterMoveFwd`, and returns cleanly to
`atChild u.q 0 f`. -/
private theorem lmt_euler_root_bounce (hne : 1 ≤ input.length)
    (u : FencedCfg (k + 1) State input S) (hwk : BdWeakQ u.q u.inPos)
    (hne_init : u.q ≠ .init) (hroot : fcParent? M u = none)
    (hok : lmtInpOk u.q u.inputSym = true) (f : Option Bool) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
      (fcLift M (some (.atChild u.q ⟨0, Nat.succ_pos _⟩ f)) u) := by
  let r : LmtStep (k + 1) State := fcStepOf u hok
  let act := u.action M
  have hout_fence : ¬ (∀ i : Fin (k + 1),
      -(S : ℤ) ≤ fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ) ∧
      fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ) ≤ (S : ℤ)) := fun hin => by
    unfold fcParent? at hroot
    rw [dite_eq_left hok, dite_eq_left hin] at hroot
    cases hroot
  let dTmid := fcMidTape M u
  let posNext := moveInputPos u.inPos act.inputTape
  let headsNext : Fin (k + 1) → ℤ := fun i => fcHeads u i + ((act.workTapes i).2 : ℤ)
  have hir_n : ∀ st, InRange (S + 1)
      (lmtCfg M st posNext dTmid (fun _ => fenceTape S) headsNext []) := fun _ =>
    inRange_lmtCfg fun i => fcHeads_shift_inRange u (fun j => (act.workTapes j).2) i
  have hnot_inFence_n : inFenceBool
      (lmtCfg M (some (.afterMoveFwd r f)) posNext dTmid
        (fun _ => fenceTape S) headsNext []).workTapeSymbols = false := by
    simp only [inFenceBool, decide_eq_false_iff_not, lmtCfg_wMark, isSome_fenceTape_iff]
    exact hout_fence
  have hpos_back : moveInputPos posNext (-act.inputTape) = u.inPos :=
    moveInputPos_neg_moveInputPos (bdWeakQ_forward M hne hwk hok).1
  have hmid_noop : ∀ (q q' : LmtState (k + 1) State M),
      (∀ inp ws, probeMatchBool M r inp ws = true → lmtTr M emptyAns q inp ws = noopAct (some q')) →
      ReachesWithin M emptyAns (S + 1)
        (lmtCfg M (some q) u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) [])
        (lmtCfg M (some q') u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) []) :=
    fun q q' htr => lmt_reaches_noop M emptyAns (inRange_lmtCfg_fcHeads M u _ _)
      (htr _ _ (probeMatchBool_at_mid M u hok (some q)))
  -- Phase 1: write `r`, step out of fence, and bounce at `afterMoveFwd`.
  have hs1 := lmt_atChild_end_to_fromUp M emptyAns u hok f
  have hs2 := hmid_noop (.fromUp r f) (.moveFwd r f) fun _ _ h => by
    dsimp only [lmtTr]
    rw [ite_eq_left h]
  have hs3 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.moveFwd r f)) u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) [])
      (lmtCfg M (some (.afterMoveFwd r f)) posNext dTmid (fun _ => fenceTape S) headsNext []) :=
    lmt_reaches_lockstep M emptyAns (inRange_lmtCfg_fcHeads M u _ _) (hir_n _) rfl rfl rfl
  have hs4 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.afterMoveFwd r f)) posNext dTmid (fun _ => fenceTape S) headsNext [])
      (lmtCfg M (some (.moveBack r f)) posNext dTmid (fun _ => fenceTape S) headsNext []) :=
    lmt_reaches_noop M emptyAns (hir_n _) (by
      dsimp only [lmtTr]
      rw [hnot_inFence_n, ite_eq_right (by decide)])
  -- Phase 2: step back to `u`, restore data tapes via `enterChild`, and land in `atChild u.q 0 f`.
  have hs5 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.moveBack r f)) posNext dTmid (fun _ => fenceTape S) headsNext [])
      (lmtCfg M (some (.fromProbe r f)) u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) []) :=
    lmt_reaches_lockstep M emptyAns (hir_n _) (inRange_lmtCfg_fcHeads M u _ _) rfl hpos_back
      (funext fun i => by
        simp only [headsNext, r, fcStepOf, act, LmtStep.action, SignType.coe_neg]
        ring)
  have hs6 := hmid_noop (.fromProbe r f) (.enterChild r f) fun _ _ h => by
    dsimp only [lmtTr]
    rw [ite_eq_left h]
  have hs7 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.enterChild r f)) u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) [])
      (fcLift M (some (.atChild u.q ⟨0, Nat.succ_pos _⟩ f)) u) := by
    refine ReachesWithin.step ?_ (inRange_lmtCfg_fcHeads M u _ _) (inRange_fcLift M (by omega) _ u)
    rw [step_of_state (q := .enterChild r f) rfl, lmtTM_tr]
    dsimp only [lmtTr]
    have hcond : (lmtCfg M (some (.enterChild r f)) u.inPos dTmid
      (fun _ => fenceTape S) (fcHeads u) []).inputSymbol = r.input ∧
      ∀ i : Fin (k + 1), wData (lmtCfg M (some (.enterChild r f)) u.inPos dTmid
        (fun _ => fenceTape S) (fcHeads u) []).workTapeSymbols i = lmtPostWork M r i :=
      ⟨Cfg.inputSymbol_eq_inputAt _, fun i => by
        simp [dTmid, fcMidTape, lmtPostWork, LmtStep.action, r, fcStepOf]⟩
    rw [ite_eq_left hcond, apply_dataWriteAct_lmtCfg]
    unfold fcLift
    have hst : (match r.state with
        | .init => LmtState.chk0 (M := M) f
        | q => .atChild q ⟨0, Nat.succ_pos _⟩ f) =
        LmtState.atChild (M := M) u.q ⟨0, Nat.succ_pos _⟩ f := by
      dsimp only [r, fcStepOf]
      cases hq : u.q with
      | init => exact absurd hq hne_init
      | run _ _ _ | checkBd _ _ _ | halt _ _ => rfl
    congr 1
    · exact congrArg some hst
    · funext i z
      by_cases hz : z = fcHeads u i
      · subst hz
        simp [Option.getD_some, r, fcStepOf]
      · simp [hz, dTmid, fcMidTape]
  exact (((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hs6).trans hs7

/-- Root turn-around at `u` when `fcParent? M u = none` and `u.q ≠ .init`: toggles `f` on `.halt`
roots and bounces off the fence on fence-boundary roots. -/
private theorem lmt_euler_root_turn (hne : 1 ≤ input.length) (u : FencedCfg (k + 1) State input S)
    (hwk : BdWeakQ u.q u.inPos) (hne_init : u.q ≠ .init) (hroot : fcParent? M u = none)
    (f : Option Bool) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
      (fcLift M (some (.atChild u.q ⟨0, Nat.succ_pos _⟩ (toggleIfHalt u.q f))) u) := by
  by_cases hok : lmtInpOk u.q u.inputSym = true
  · have htog : toggleIfHalt u.q f = f := by
      cases hq : u.q with
      | halt ans bd =>
        rw [hq] at hok
        simp [lmtInpOk] at hok
      | init | run _ _ _ | checkBd _ _ _ => rfl
    rw [htog]
    exact lmt_euler_root_bounce M emptyAns hne u hwk hne_init hroot hok f
  · refine lmt_reaches_noop M emptyAns (inRange_fcLift M (by omega) _ u) ?_
    rcases u with ⟨uq, up, ut, uh⟩
    dsimp only [lmtTr] at hne_init hok ⊢
    have hok' : lmtInpOk uq (lmtCfg M
        (some (.atChild uq ⟨(inSteps M uq).length, Nat.lt_succ_self _⟩ f)) up
        (fcTape ⟨uq, up, ut, uh⟩) (fun _ => fenceTape S)
        (fcHeads ⟨uq, up, ut, uh⟩) []).inputSymbol ≠ true := by
      rw [Cfg.inputSymbol_eq_inputAt]
      exact hok
    rw [dite_eq_right (lt_irrefl _), dite_eq_right hok']
    cases uq with
    | init => exact absurd rfl hne_init
    | halt _ _ | run _ _ _ | checkBd _ _ _ => rfl

end EulerPrimitives

/-! ### Subtree tour, spine ascent/descent, and full Euler round -/

section EulerRound

variable {k : ℕ} {State : Type} [Fintype State]
variable (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {S : ℕ}

private theorem match_init_eq_chk0 {q : PaddedBdState State} (heq : q = .init) (f : Option Bool) :
    (match q with | .init => LmtState.chk0 (M := M) f | q => .atChild q ⟨0, Nat.succ_pos _⟩ f) =
      .chk0 f := by
  rw [heq]

private theorem match_init_eq_atChild {q : PaddedBdState State} (hne : q ≠ .init)
    (f : Option Bool) :
    (match q with | .init => LmtState.chk0 (M := M) f | q => .atChild q ⟨0, Nat.succ_pos _⟩ f) =
      .atChild q ⟨0, Nat.succ_pos _⟩ f := by
  cases q with
  | init => exact absurd rfl hne
  | run _ _ _ | checkBd _ _ _ | halt _ _ => rfl

/-- Off-spine `.init` leaf bounce: when `v.q = .init` and `v ≠ fcInit hne S`, `checkInit` returns
directly to `atChild v.q (inSteps M v.q).length fl`. -/
private theorem lmt_euler_init_leaf_bounce (hne : 1 ≤ input.length)
    {v : FencedCfg (k + 1) State input S} (fl : Option Bool)
    (hv_wk : BdWeakQ v.q v.inPos) (hvq : v.q = .init) (hv_noInit : ¬ fcReaches M (fcInit hne S) v) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (match v.q with
        | .init => .chk0 fl
        | q => .atChild q ⟨0, Nat.succ_pos _⟩ fl)) v)
      (fcLift M (some (.atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ fl)) v) := by
  have hbd : 1 ≤ v.inPos.val ∧ v.inPos.val ≤ input.length := by
    simpa only [hvq, BdWeakQ] using hv_wk
  have hchk := lmt_checkInit_ne_cInit M emptyAns S v.inPos hbd.1 hbd.2 (fcTape v) (fcHeads v)
    fl (fun i => fcToInt_bounds S (v.head i))
    (not_cInit_of_ne_fcInit hne hvq fun heq => hv_noInit ⟨0, heq ▸ rfl⟩)
  have hz : LmtState.atChild (M := M) .init (initZeroIdx M) fl =
      .atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ fl :=
    atChild_congr hvq.symm (by simp [initZeroIdx, hvq])
  rw [match_init_eq_chk0 M hvq fl]
  unfold fcLift
  rwa [hz] at hchk

/-- Stepping UP from child `v` matching `(inSteps M u.q)[idx]` directly to
`atChild u.q (idx + 1)`. -/
private theorem lmt_euler_step_up_idx {v u : FencedCfg (k + 1) State input S}
    (hv_par : fcParent? M v = some u) (idx : Fin (inSteps M u.q).length) (f : Option Bool)
    (hv_q : v.q = ((inSteps M u.q)[idx.val]'idx.isLt).state)
    (hv_inp : v.inputSym = ((inSteps M u.q)[idx.val]'idx.isLt).input)
    (hv_sym : v.workSyms = ((inSteps M u.q)[idx.val]'idx.isLt).work) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ f)) v)
      (fcLift M (some (.atChild u.q ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ f)) u) := by
  obtain ⟨hok_v, h_up⟩ := lmt_euler_step_up M emptyAns v u hv_par f
  have hr_eq : fcStepOf v hok_v = (inSteps M u.q)[idx.val]'idx.isLt :=
    LmtStep.ext hv_q hv_inp hv_sym
  have hidx_eq : (stepIdx M (fcStepOf v hok_v)).val = idx.val :=
    hr_eq ▸ stepIdx_getElem M u.q idx
  convert h_up using 3
  exact atChild_congr rfl (by simp [hidx_eq])

/-- Advance `atChild u.q` across any index range `a ≤ b ≤ (inSteps M u.q).length` given
single-index transitions `idx → idx + 1`. -/
private theorem lmt_euler_advance_range (u : FencedCfg (k + 1) State input S) (f : Option Bool)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ (inSteps M u.q).length)
    (hstep : ∀ idx : Fin (inSteps M u.q).length, a ≤ idx.val → idx.val < b →
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (.atChild u.q ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ f)) u)
        (fcLift M (some (.atChild u.q ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ f)) u)) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨a, by omega⟩ f)) u)
      (fcLift M (some (.atChild u.q ⟨b, by omega⟩ f)) u) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact ReachesWithin.refl (inRange_fcLift M (by omega) _ u)
  | succ b ih =>
    by_cases hlt : a ≤ b
    · exact (ih hlt (by omega) fun idx h1 h2 => hstep idx h1 (by omega)).trans
        (hstep ⟨b, by omega⟩ hlt (Nat.lt_succ_self b))
    · obtain rfl : a = b + 1 := by omega
      exact ReachesWithin.refl (inRange_fcLift M (by omega) _ u)

open scoped Classical in
/-- **Off-spine subtree Euler tour**: for any node `u` in an acyclic component with
`fcInit ∉ sub(u)`, starting from `atChild u.q j f` traverses the remaining children of `u` and
returns to `atChild u.q (inSteps M u.q).length f` with `u` and `f` unchanged, staying in
`InRange (S + 1)`. -/
private theorem lmt_euler_subtree_tour (hne : 1 ≤ input.length) :
    ∀ n : ℕ, ∀ (u : FencedCfg (k + 1) State input S) (f : Option Bool),
      (Finset.univ.filter fun w => fcReaches M w u).card ≤ n →
      BdWeakQ u.q u.inPos →
      (∃ D, fcIterParent M D u = none) →
      ¬ fcReaches M (fcInit hne S) u →
      ∀ j : Fin ((inSteps M u.q).length + 1),
        ReachesWithin M emptyAns (S + 1)
          (fcLift M (some (.atChild u.q j f)) u)
          (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u) := by
  intro n
  induction n with
  | zero =>
    intro u _ hcard _ _ _ _
    have hu_in : u ∈ Finset.univ.filter (fun w => fcReaches M w u) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, rfl⟩
    have hpos := Finset.card_pos.mpr ⟨u, hu_in⟩
    omega
  | succ n ih =>
    intro u f hcard hwk hacyc hnoInit j
    refine lmt_euler_advance_range M emptyAns u f (Nat.le_of_lt_succ j.isLt) le_rfl
      fun idx _ _ => ?_
    rcases lmt_euler_probe_step M emptyAns hne u hwk idx f with
      ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, h_enter⟩ | ⟨_, h_miss⟩
    · have hv_card_lt := fc_card_sub_lt hacyc hv_par
      have hv_acyc : ∃ D, fcIterParent M D v = none := by
        obtain ⟨D, hD⟩ := hacyc
        refine ⟨D + 1, ?_⟩
        rw [Nat.add_comm D 1, fcIterParent_add]
        simp [fcIterParent, hv_par, hD]
      have hv_noInit : ¬ fcReaches M (fcInit hne S) v :=
        fun hr => hnoInit (fcReaches_trans hr ⟨1, hv_par⟩)
      have h_sub : ReachesWithin M emptyAns (S + 1)
          (fcLift M (some (match v.q with
            | .init => .chk0 f
            | q => .atChild q ⟨0, Nat.succ_pos _⟩ f)) v)
          (fcLift M (some (.atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ f)) v) := by
        by_cases hvq_case : v.q = .init
        · exact lmt_euler_init_leaf_bounce M emptyAns hne f hv_wk hvq_case hv_noInit
        · rw [match_init_eq_atChild M hvq_case f]
          exact ih v f (by omega) hv_wk hv_acyc hv_noInit ⟨0, Nat.succ_pos _⟩
      exact (h_enter.trans h_sub).trans
        (lmt_euler_step_up_idx M emptyAns hv_par idx f hv_q hv_inp hv_sym)
    · exact h_miss

private theorem lmt_euler_enter_to_end (hne : 1 ≤ input.length)
    (v : FencedCfg (k + 1) State input S) (fl : Option Bool)
    (hv_wk : BdWeakQ v.q v.inPos) (hv_acyc : ∃ D, fcIterParent M D v = none)
    (hv_noInit : ¬ fcReaches M (fcInit hne S) v) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (match v.q with
        | .init => .chk0 fl
        | q => .atChild q ⟨0, Nat.succ_pos _⟩ fl)) v)
      (fcLift M (some (.atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ fl)) v) := by
  classical
  by_cases hvq_c : v.q = .init
  · exact lmt_euler_init_leaf_bounce M emptyAns hne fl hv_wk hvq_c hv_noInit
  · rw [match_init_eq_atChild M hvq_c fl]
    exact lmt_euler_subtree_tour M emptyAns hne
      (Finset.univ.filter fun w => fcReaches M w v).card v fl le_rfl hv_wk hv_acyc
      hv_noInit ⟨0, Nat.succ_pos _⟩

/-- Off-spine sibling probe step along the spine from `fcInit hne S` to root `r`: any non-spine
child index `idx ≠ stepIdx` advances `idx → idx + 1` leaving `u` and flag `fl` unchanged. -/
private theorem lmt_euler_non_spine_step (hne : 1 ≤ input.length) {d m : ℕ}
    {r u' u : FencedCfg (k + 1) State input S}
    (hd : fcIterParent M d (fcInit hne S) = some r) (hroot : fcParent? M r = none)
    (hle : m + 1 ≤ d) (hm : fcIterParent M m (fcInit hne S) = some u')
    (hu : fcParent? M u' = some u) (hok' : lmtInpOk u'.q u'.inputSym = true)
    (fl : Option Bool) (idx : Fin (inSteps M u.q).length)
    (hne_idx : idx.val ≠ (stepIdx M (fcStepOf u' hok')).val) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ fl)) u)
      (fcLift M (some (.atChild u.q ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ fl)) u) := by
  let rStep : LmtStep (k + 1) State := fcStepOf u' hok'
  have hu2 : fcIterParent M (m + 1) (fcInit hne S) = some u := by
    rw [fcIterParent, hm]
    exact hu
  have hu_acyc : ∃ D, fcIterParent M D u = none := by
    refine ⟨(d - (m + 1)) + 1, ?_⟩
    have hadd := fcIterParent_add M (m + 1) (d - (m + 1)) (fcInit hne S)
    rw [Nat.add_sub_of_le hle, hd, hu2] at hadd
    dsimp only [Option.bind] at hadd
    rw [fcIterParent, ← hadd]
    exact hroot
  rcases lmt_euler_probe_step M emptyAns hne u (fc_iterParent_bdWeakQ M hne (m + 1) u hu2) idx fl
    with ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, h_enter⟩ | ⟨_, h_miss⟩
  · -- Any child `v` found at `idx ≠ stepIdx` is distinct from the spine node `u'` and off-spine.
    have hv_ne_u' : v ≠ u' := by
      intro heq
      subst heq
      have hr_eq : rStep = (inSteps M u.q)[idx.val]'idx.isLt := LmtStep.ext hv_q hv_inp hv_sym
      exact hne_idx (by
        change idx.val = (stepIdx M rStep).val
        rw [hr_eq, stepIdx_getElem M u.q idx])
    have hv_noInit : ¬ fcReaches M (fcInit hne S) v := by
      rintro ⟨dv, hdv⟩
      have hu1 : fcIterParent M (dv + 1) (fcInit hne S) = some u := by
        rw [fcIterParent, hdv]
        exact hv_par
      have hdeq : dv = m := by
        by_contra hne_d
        rcases lt_or_gt_of_ne hne_d with hlt | hgt
        · have hle_d : dv + 1 ≤ m + 1 := by omega
          have hadd := fcIterParent_add M (dv + 1) (m - dv) (fcInit hne S)
          have hsum : dv + 1 + (m - dv) = m + 1 := by omega
          rw [hsum, hu2, hu1] at hadd
          exact fcIterParent_ne_self_of_acyclic hu_acyc (by omega) hadd.symm
        · have hadd := fcIterParent_add M (m + 1) (dv - m) (fcInit hne S)
          have hsum : m + 1 + (dv - m) = dv + 1 := by omega
          rw [hsum, hu1, hu2] at hadd
          exact fcIterParent_ne_self_of_acyclic hu_acyc (by omega) hadd.symm
      subst hdeq
      rw [hm] at hdv
      injection hdv with hveq
      exact hv_ne_u' hveq.symm
    have hv_acyc : ∃ D, fcIterParent M D v = none := by
      obtain ⟨D, hD⟩ := hu_acyc
      refine ⟨D + 1, ?_⟩
      rw [Nat.add_comm D 1, fcIterParent_add]
      simp [fcIterParent, hv_par, hD]
    have h_sub := lmt_euler_enter_to_end M emptyAns hne v fl hv_wk hv_acyc hv_noInit
    exact (h_enter.trans h_sub).trans
      (lmt_euler_step_up_idx M emptyAns hv_par idx fl hv_q hv_inp hv_sym)
  · exact h_miss

/-- Spine ascent of `lmt_euler_round`: ascends from `fcInit hne S` (`m = 0`) to any node `u` on
the spine (`m ≤ d`), finishing all right off-spine siblings with flag `none`. -/
private theorem lmt_euler_spine_ascent (hne : 1 ≤ input.length) {d : ℕ}
    {r : FencedCfg (k + 1) State input S}
    (hd : fcIterParent M d (fcInit hne S) = some r) (hroot : fcParent? M r = none) :
    ∀ m ≤ d, ∀ (u : FencedCfg (k + 1) State input S),
      fcIterParent M m (fcInit hne S) = some u →
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (.atChild .init (initZeroIdx M) none)) (fcInit hne S))
        (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ none)) u) := by
  intro m
  induction m with
  | zero =>
    intro _ u hu
    injection hu with h
    subst h
    have h0 : LmtState.atChild (M := M) .init (initZeroIdx M) none =
        .atChild (fcInit (K := k + 1) (State := State) hne S).q
          ⟨(inSteps M (fcInit hne S).q).length, Nat.lt_succ_self _⟩ none :=
      atChild_congr rfl (by simp [initZeroIdx, fcInit])
    rw [h0]
    exact ReachesWithin.refl (inRange_fcLift M (by omega) _ _)
  | succ m ih =>
    intro hle u hu
    obtain ⟨u', hm, hpar⟩ := fcIterParent_succ_eq_some M hu
    have hprev := ih (by omega) u' hm
    obtain ⟨hok', hup⟩ := lmt_euler_step_up M emptyAns u' u hpar none
    let rStep : LmtStep (k + 1) State := fcStepOf u' hok'
    have hpq : lmtStepNext M rStep = u.q := fc_parent_step_q M hpar hok'
    have hj0_le : (stepIdx M rStep).val + 1 ≤ (inSteps M u.q).length := by
      rw [← hpq]
      exact Nat.succ_le_of_lt (stepIdx M rStep).isLt
    have hrest := lmt_euler_advance_range M emptyAns u none hj0_le le_rfl fun idx h1 _ =>
      lmt_euler_non_spine_step M emptyAns hne hd hroot hle hm hpar hok' none idx (by
        dsimp only [rStep] at h1
        omega)
    exact (hprev.trans hup).trans hrest

/-- Spine descent of `lmt_euler_round`: descends from any spine node `u` (`m ≤ d`) down to
`chk0 f'` at `fcInit hne S`, exploring all left off-spine siblings with flag `f'`. -/
private theorem lmt_euler_spine_descent (hne : 1 ≤ input.length) {d : ℕ}
    {r : FencedCfg (k + 1) State input S}
    (hd : fcIterParent M d (fcInit hne S) = some r) (hroot : fcParent? M r = none)
    (f' : Option Bool) :
    ∀ m ≤ d, ∀ (u : FencedCfg (k + 1) State input S),
      fcIterParent M m (fcInit hne S) = some u →
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (match u.q with
          | .init => .chk0 f'
          | q => .atChild q ⟨0, Nat.succ_pos _⟩ f')) u)
        (fcLift M (some (.chk0 f')) (fcInit hne S)) := by
  intro m
  induction m with
  | zero =>
    intro _ u hu
    injection hu with h
    subst h
    exact ReachesWithin.refl (inRange_fcLift M (by omega) _ _)
  | succ m ih =>
    intro hle u hu
    obtain ⟨u', hm, hpar⟩ := fcIterParent_succ_eq_some M hu
    rw [match_init_eq_atChild M (fc_parent_ne_init M hpar) f']
    obtain ⟨hok', _, _⟩ := (fcParent?_eq_some_iff M).mp hpar
    let rStep : LmtStep (k + 1) State := fcStepOf u' hok'
    have hpq : lmtStepNext M rStep = u.q := fc_parent_step_q M hpar hok'
    let jSpine : Fin (inSteps M u.q).length :=
      ⟨(stepIdx M rStep).val, by
        rw [← hpq]
        exact (stepIdx M rStep).isLt⟩
    have hleft := lmt_euler_advance_range M emptyAns u f' (Nat.zero_le jSpine.val)
      (Nat.le_of_lt jSpine.isLt) fun idx _ h2 =>
        lmt_euler_non_spine_step M emptyAns hne hd hroot hle hm hpar hok' f' idx (by
          dsimp only [jSpine, rStep] at h2
          omega)
    have hr_spine : (inSteps M u.q)[jSpine.val]'jSpine.isLt = rStep := by
      have hget := getElem_stepIdx M rStep
      simpa only [jSpine, hpq] using hget
    rcases lmt_euler_probe_step M emptyAns hne u
        (fc_iterParent_bdWeakQ M hne (m + 1) u hu) jSpine f'
      with ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, h_enter⟩ | ⟨hno_c, _⟩
    · rw [hr_spine] at hv_q hv_inp hv_sym
      have hv_eq_u' := fc_unique_child_of_step M hne hv_wk (fc_iterParent_bdWeakQ M hne m u' hm)
        hv_par hpar hv_q hv_inp hv_sym
      rw [hv_eq_u'] at h_enter
      exact (hleft.trans h_enter).trans (ih (by omega) u' hm)
    · exfalso
      rw [hr_spine] at hno_c
      exact hno_c u' (fc_iterParent_bdWeakQ M hne m u' hm) hpar ⟨rfl, rfl, rfl⟩

/-- **Full reversible Euler tour round at fence `S`**: assuming `fcInit hne S` reaches a root `r`
in `d` steps (`fcIterParent M d (fcInit hne S) = some r`, `fcParent? M r = none`), starting from
`atChild .init 0 none` at `c_init` traverses the entire tree `T_S` and arrives cleanly at
`atCInit (toggleIfHalt r.q none)` at `c_init`, staying inside `InRange (S + 1)`. -/
theorem lmt_euler_round (hne : 1 ≤ input.length) {d : ℕ} {r : FencedCfg (k + 1) State input S}
    (hd : fcIterParent M d (fcInit hne S) = some r) (hroot : fcParent? M r = none) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild .init (initZeroIdx M) none)) (fcInit hne S))
      (fcLift M (some (.atCInit (toggleIfHalt r.q none))) (fcInit hne S)) := by
  have hinit_par : (fcParent? M (fcInit hne S)).isSome = true := by
    let ci : FencedCfg (k + 1) State input S := fcInit hne S
    change (fcParent? M ci).isSome = true
    unfold fcParent?
    have hin : ci.inputSym = some (input[0]'(by omega)) := by
      simp [ci, fcInit, inputAt]
    have hok : lmtInpOk ci.q ci.inputSym = true := by
      rw [hin]
      rfl
    rw [dite_eq_left hok]
    dsimp only
    rw [dite_eq_left (fun i => by simp [ci, fcInit, fcToInt, FencedCfg.action, paddedBoundaryTr])]
    rfl
  have hd_pos : 1 ≤ d := by
    cases d with
    | zero =>
      injection hd with hr
      subst hr
      rw [hroot] at hinit_par
      cases hinit_par
    | succ d' => exact Nat.succ_pos d'
  have hr_ne_init : r.q ≠ .init := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨u', _, hpar⟩ := fcIterParent_succ_eq_some M hd
    exact fc_parent_ne_init M hpar
  -- Chain spine ascent, root turnaround, spine descent, and final `checkInit` confirmation.
  let f' := toggleIfHalt r.q none
  have hasc := lmt_euler_spine_ascent M emptyAns hne hd hroot d le_rfl r hd
  have hturn := lmt_euler_root_turn M emptyAns hne r (fc_iterParent_bdWeakQ M hne d r hd)
    hr_ne_init hroot none
  have hdesc := lmt_euler_spine_descent M emptyAns hne hd hroot f' d le_rfl r hd
  rw [match_init_eq_atChild M hr_ne_init f'] at hdesc
  have hchk' : ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.chk0 f')) (fcInit hne S))
      (fcLift M (some (.atCInit f')) (fcInit hne S)) := by
    unfold fcLift
    rw [fcHeads_fcInit]
    exact lmt_checkInit_cInit M emptyAns hne S
      (fcTape (fcInit (K := k + 1) (State := State) hne S)) f'
      (fun _ _ _ _ => by simp [fcTape_fcInit])
  exact (hasc.trans hturn).trans (hdesc.trans hchk')

end EulerRound

end Cslib.Complexity.LangeMcKenzieTapp
