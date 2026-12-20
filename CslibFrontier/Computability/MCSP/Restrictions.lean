/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CountingBound
public import CslibFrontier.Computability.Circuit.Support
public import CslibFrontier.Computability.MCSP.Basic
public import Mathlib.Data.Finset.Piecewise
import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Foundations.Data.BitString.Agree

/-!
# Restrictions and two-corner lower bounds for quadratic MCSP

The two-corner certificate bound and quadratic-slice restriction analysis in this file are
original to this formalization, while [KabanetsCai2000] and [OliveiraPichSanthanam2019] are cited
for the MCSP and GapMCSP definitions and circuit counting.

Every circuit deciding exact MCSP at quadratic cutoff `s m = m ^ 2` accepts at most
`2 ^ descriptionBitBound m` truth tables (`card_accepting_mcspSquare_le`), using
`card_computableFunctions_le_two_pow` [KabanetsCai2000; OliveiraPichSanthanam2019]. In any
restriction around an accepted truth table, inessential free positions span an accepting subcube
(`pow_card_inessential_le`), yielding an `N - descriptionBitBound m - 1` size lower bound
(`mcspSquare_near_linear`).

Tracking backward certificate requests from both constant truth tables (`0^N` and `1^N`) shows
that disjoint input polarities cannot share input demands, while binary gates contribute at most
three distinct argument requests when demanded at both polarities (`CornerCertificates`), giving
the unconditional De Morgan circuit lower bound
`2 * 2 ^ m ≤ complexity interpretation (single (mcspSquare m)) + 1 + 2 * descriptionBitBound m`
(`mcspSquare_two_certificate_lower_bound`), and
`120277 ≤ complexity interpretation (single (mcspSquare 16))` (`mcspSquare_sixteen_lower_bound`).

## Main definitions

* `Cslib.MCSP.Restrictions.mcspSquare`: exact MCSP slice at gate cutoff `m ^ 2` on `2 ^ m` bits.
* `Cslib.MCSP.Restrictions.descriptionBitBound`: binary description bit bound
  `computableFunctionsLogBound m (m ^ 2)`.
* `Cslib.MCSP.Restrictions.CornerCertificates.selectedPins`,
  `Cslib.MCSP.Restrictions.CornerCertificates.cornerValue`,
  `Cslib.MCSP.Restrictions.CornerCertificates.NeededFor`,
  `Cslib.MCSP.Restrictions.CornerCertificates.cornerInputs`,
  `Cslib.MCSP.Restrictions.CornerCertificates.requestedArgumentsFor`: two-corner backward
  certificate demands and per-gate active argument requests for the constant inputs `0^N` and `1^N`.

## Main results

* `Cslib.MCSP.Restrictions.card_univ_sdiff_le_of_accepts_agreeing`: a sparse accepting
  subcube has at most as many free coordinates as the logarithmic bound on accepted tables.
* `Cslib.MCSP.Restrictions.pow_card_inessential_le`: inessential free positions in an accepting
  restriction generate an accepting subcube.
* `Cslib.MCSP.Restrictions.card_accepting_mcspSquare_le`: upper bound on accepted tables of
  `mcspSquare m`.
* `Cslib.MCSP.Restrictions.mcspSquare_near_linear`: near-linear gate lower bound `N - B(m) - 1`.
* `Cslib.MCSP.Restrictions.CornerCertificates.card_cornerInputs_le`,
  `Cslib.MCSP.Restrictions.CornerCertificates.agrees_on_cornerInputs`: combined two-corner input
  demand bound `g + 1` and soundness of corner input certificates.
* `Cslib.MCSP.Restrictions.mcspSquare_two_certificate_lower_bound`: unconditional two-corner
  lower bound `2 * N - 2 * B(m) - 1`.
* `Cslib.MCSP.Restrictions.mcspSquare_sixteen_lower_bound`: finite bound at `m = 16` (`120277`).
* `Cslib.MCSP.Restrictions.CornerCertificates.card_cornerInputsFor_le_of_cover`: restrict
  gate charges to any family covering the active `requestedArgumentsFor`.
* `Cslib.MCSP.Restrictions.CornerCertificates.le_card_cornerInputsFor_add_of_sparse`: sparse
  single-corner input-demand lower bound for any `CornerPinSpec`.

## References

* [V. Kabanets, J.-Y. Cai, *Circuit minimization problem*][KabanetsCai2000]
* [I. C. Oliveira, J. Pich, R. Santhanam, *Hardness magnification near state-of-the-art lower
  bounds*][OliveiraPichSanthanam2019]
-/

public section

namespace Cslib.MCSP.Restrictions

open Cslib.Circuits Cslib.Circuits.Boolean

section Restrictions

variable {n : ℕ}

/-- Subset of `free` coordinates that are essential for `f`. -/
noncomputable def essentialPositions (f : BitString n → Bool) (free : Finset (Fin n)) :
    Finset (Fin n) :=
  open scoped Classical in free.filter (EssentialAt f)

/-- Membership in the essential positions means being free and essential. -/
theorem mem_essentialPositions {f : BitString n → Bool} {free : Finset (Fin n)}
    {i : Fin n} : i ∈ essentialPositions f free ↔ i ∈ free ∧ EssentialAt f i := by
  classical
  simp [essentialPositions]

/-- Finset of all truth tables accepted by `f`. -/
noncomputable def acceptingTables (f : BitString n → Bool) : Finset (BitString n) :=
  Finset.univ.filter fun t => f t = true

/-- Membership in `acceptingTables f` characterizes accepted truth tables. -/
@[simp] theorem mem_acceptingTables {f : BitString n → Bool} {t : BitString n} :
    t ∈ acceptingTables f ↔ f t = true := by
  simp [acceptingTables]

/-- Each assignment to the free coordinates extends to a different accepting table. -/
private theorem pow_card_le_acceptingTables_of_agrees_off {f : BitString n → Bool}
    (center : BitString n) (free : Finset (Fin n))
    (hAccept : ∀ t : BitString n, (∀ i ∉ free, t i = center i) → f t = true) :
    2 ^ free.card ≤ (acceptingTables f).card := by
  classical
  exact (Cslib.BitString.card_filter_forall_notMem_eq free center).symm.trans_le <|
    Finset.card_le_card fun t ht => mem_acceptingTables.mpr (hAccept t (Finset.mem_filter.mp ht).2)

/-- If every table agreeing with `center` on `fixed` is accepted and at most `2 ^ B` tables
are accepted, at most `B` coordinates lie outside `fixed`. -/
theorem card_univ_sdiff_le_of_accepts_agreeing {f : BitString n → Bool} {B : ℕ}
    (hSparse : (acceptingTables f).card ≤ 2 ^ B) (center : BitString n) (fixed : Finset (Fin n))
    (hAccept : ∀ t : BitString n, (∀ i ∈ fixed, t i = center i) → f t = true) :
    (Finset.univ \ fixed).card ≤ B :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
    (pow_card_le_acceptingTables_of_agrees_off center (Finset.univ \ fixed) fun t ht =>
      hAccept t fun i hi => ht i fun hFree => (Finset.mem_sdiff.mp hFree).2 hi).trans hSparse

/-- Inessential coordinates can be changed together without changing the result. -/
private theorem eq_of_agree_off {f : BitString n → Bool} (ignored : Finset (Fin n))
    (h : ∀ i ∈ ignored, ¬ EssentialAt f i) {x y : BitString n}
    (agree : ∀ i ∉ ignored, x i = y i) : f x = f y := by
  induction ignored using Finset.induction_on generalizing x with
  | empty => exact congrArg f (funext fun i => agree i (Finset.notMem_empty i))
  | @insert i tail _ ih =>
    have heq : f x = f (Function.update x i (y i)) :=
      Classical.byContradiction fun hne => h i (Finset.mem_insert_self ..)
        ⟨x, _, fun _ hj => (Function.update_of_ne hj ..).symm, hne⟩
    refine heq.trans (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) fun j hj => ?_)
    rcases eq_or_ne j i with rfl | hji
    · exact Function.update_self ..
    · rw [Function.update_of_ne hji]
      exact agree j (mt Finset.mem_insert.mp (not_or.mpr ⟨hji, hj⟩))

/-- Inessential free positions in an accepting restriction generate an accepting subcube. -/
theorem pow_card_inessential_le (f : BitString n → Bool) (center : BitString n)
    (free : Finset (Fin n)) (hCenter : f center = true) :
    2 ^ (free \ essentialPositions (fun x => f (free.piecewise x center)) free).card ≤
      (acceptingTables f).card := by
  classical
  let restricted := fun x => f (free.piecewise x center)
  refine pow_card_le_acceptingTables_of_agrees_off center
    (free \ essentialPositions restricted free) fun t hAgree => ?_
  have hRestricted : restricted t = restricted center :=
    eq_of_agree_off _ (fun i hi he => (Finset.mem_sdiff.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hi, he⟩)) hAgree
  have hTable : free.piecewise t center = t := funext fun i => by
    by_cases hi : i ∈ free
    · exact Finset.piecewise_eq_of_mem _ _ _ hi
    · exact (Finset.piecewise_eq_of_notMem _ _ _ hi).trans
        (hAgree i (fun h => hi (Finset.sdiff_subset h))).symm
  simpa only [restricted, hTable, Finset.piecewise_same, hCenter] using hRestricted

end Restrictions

/-- The exact MCSP slice with a quadratic cutoff on the represented function's arity. -/
noncomputable def mcspSquare (m : ℕ) : BitString (2 ^ m) → Bool :=
  (GapMCSP.yesSet fun j => j ^ 2).slice (2 ^ m)

/-- Characterization of truth tables accepted by `mcspSquare m`. -/
@[simp] theorem mcspSquare_eq_true_iff (m : ℕ) (T : BitString (2 ^ m)) :
    mcspSquare m T = true ↔
      complexity interpretation (single ((MCSP.truthTable m).symm T)) ≤ m ^ 2 :=
  GapMCSP.slice_yesSet_eq_true_iff

/-- An upper bound on the number of binary digits needed to index the accepted tables. -/
abbrev descriptionBitBound (m : ℕ) : ℕ :=
  computableFunctionsLogBound m (m ^ 2)

/-- The circuit description bound at an arbitrary exact MCSP cutoff. -/
private theorem card_accepting_mcsp_slice_le (s : ℕ → ℕ) (m : ℕ) :
    (acceptingTables ((GapMCSP.yesSet s).slice (2 ^ m))).card ≤
      2 ^ computableFunctionsLogBound m (s m) := by
  have hAccepted :
      (↑(acceptingTables ((GapMCSP.yesSet s).slice (2 ^ m))) : Set (BitString (2 ^ m))) =
      {T | (⟨m, T, s m⟩ : MCSP.Instance) ∈ Cslib.MCSP} := by
    ext T
    simp [MCSP.mem_iff, MCSP.Instance.function]
  rw [← Set.ncard_coe_finset, hAccepted, MCSP.ncard_setOf_mem]
  exact card_computableFunctions_le_two_pow m (s m)

/-- Sparsity upper bound on the accepted tables of `mcspSquare m`. -/
theorem card_accepting_mcspSquare_le (m : ℕ) :
    (acceptingTables (mcspSquare m)).card ≤ 2 ^ descriptionBitBound m :=
  card_accepting_mcsp_slice_le (fun j => j ^ 2) m

/-- Both constant truth tables are accepted by `mcspSquare m` for `1 ≤ m`. -/
theorem mcspSquare_constant_table (m : ℕ) (hm : 1 ≤ m) (b : Bool) :
    mcspSquare m (fun _ => b) = true := by
  rw [mcspSquare_eq_true_iff]
  change complexity interpretation (single (fun _ : BitString m => b)) ≤ m ^ 2
  rw [Boolean.complexity_const]
  exact Nat.one_le_pow _ _ hm

/-- Any `GapMCSP` separator that rejects `GapMCSP.noSet s₂` accepts at most
`2 ^ computableFunctionsLogBound m (s₂ m)` truth tables. -/
theorem card_accepting_le_of_rejects_noSet {s₂ : ℕ → ℕ} {m : ℕ}
    {F : BitString (2 ^ m) → Bool}
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false) :
    (acceptingTables F).card ≤ 2 ^ computableFunctionsLogBound m (s₂ m) := by
  have hsub : (↑(acceptingTables F) : Set (BitString (2 ^ m))) ⊆
      {T | (⟨m, T, s₂ m⟩ : Cslib.MCSP.Instance) ∈ Cslib.MCSP} := fun T hT => by
    by_contra hlt
    have hno := hNo T (GapMCSP.ofFn_mem_noSet_iff.mpr (Nat.lt_of_not_ge hlt))
    have hFT := mem_acceptingTables.mp (Finset.mem_coe.mp hT)
    simp_all
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans <|
    (Cslib.MCSP.ncard_setOf_mem m (s₂ m)).trans_le (card_computableFunctions_le_two_pow m (s₂ m))

/-- Any `GapMCSP` separator that accepts `GapMCSP.yesSet s₁` with `1 ≤ s₁ m` accepts both
constant truth tables. -/
theorem accepts_const_of_accepts_yesSet {s₁ : ℕ → ℕ} {m : ℕ} (hs₁ : 1 ≤ s₁ m)
    {F : BitString (2 ^ m) → Bool}
    (hYes : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.yesSet s₁ → F T = true)
    (b : Bool) : F (fun _ => b) = true :=
  hYes _ (GapMCSP.ofFn_mem_yesSet_iff.mpr <|
    show complexity interpretation (single fun _ : BitString m => b) ≤ s₁ m by
      rwa [complexity_const])

/-- An accepting restriction loses at most the cutoff's circuit-description bit bound. -/
theorem mcsp_slice_restriction_loss (s : ℕ → ℕ) (m : ℕ) (center : BitString (2 ^ m))
    (free : Finset (Fin (2 ^ m))) (accepted : (GapMCSP.yesSet s).slice (2 ^ m) center = true) :
    free.card ≤
      (essentialPositions (fun x => (GapMCSP.yesSet s).slice (2 ^ m) (free.piecewise x center))
        free).card +
        computableFunctionsLogBound m (s m) := by
  classical
  have hLost := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
    (pow_card_inessential_le _ center free accepted).trans (card_accepting_mcsp_slice_le s m)
  have hSub : essentialPositions (fun x => (GapMCSP.yesSet s).slice (2 ^ m)
      (free.piecewise x center)) free ⊆ free := Finset.filter_subset _ _
  have hParts := Finset.card_sdiff_add_card_eq_card hSub
  omega

/-- Essential-coordinate lower bound for any accepting restriction of `mcspSquare m`. -/
theorem mcspSquare_restriction_loss (m : ℕ) (center : BitString (2 ^ m))
    (free : Finset (Fin (2 ^ m))) (accepted : mcspSquare m center = true) :
    free.card ≤
      (essentialPositions (fun x => mcspSquare m (free.piecewise x center)) free).card +
        descriptionBitBound m :=
  mcsp_slice_restriction_loss (fun j => j ^ 2) m center free accepted

/-- A near-linear lower bound in `N = 2^m`, with an explicit `O(m^2 log m)` loss. -/
theorem mcspSquare_near_linear (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m ≤ complexity interpretation (single (mcspSquare m)) + 1 + descriptionBitBound m := by
  classical
  obtain ⟨c, hc, hSize⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (mcspSquare m))
  have hRestricted := mcspSquare_restriction_loss m (fun _ => false) Finset.univ
    (mcspSquare_constant_table m hm false)
  simp only [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at hRestricted
  have hEss : ∀ i ∈ essentialPositions (fun x => mcspSquare m x) Finset.univ,
      EssentialAt (single (mcspSquare m)) i := fun i hi =>
    let ⟨x, y, hxy, hne⟩ := (Finset.mem_filter.mp hi).2
    ⟨x, y, hxy, fun h => hne (congrFun h 0)⟩
  have hCard := (c.essential_le_cost_binaryCost hc hEss).trans
    (Nat.add_le_add_left c.program.cost_binaryCost_le 1)
  omega

namespace CornerCertificates

section Generic

universe u

/-- Per-operation pin selection on a Boolean signature `σ` with interpretation `I`, together with
its agreement soundness lemma. -/
structure CornerPinSpec {σ : Signature.{u}} (I : Interpretation σ Bool) where
  /-- The argument positions that certify the value of `op` at `x`. -/
  selectedPins : (op : σ.Op) → (Fin (σ.Arity op) → Bool) → Finset (Fin (σ.Arity op))
  agrees : ∀ (op : σ.Op) (x y : Fin (σ.Arity op) → Bool),
    (∀ a ∈ selectedPins op x, y a = x a) → I op y = I op x

/-- Source wire–value pairs queried by `spec.selectedPins op x`. -/
@[expose] def argumentStatesFor {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {W : Type*} [DecidableEq W] (op : σ.Op)
    (sources : Fin (σ.Arity op) → W) (x : Fin (σ.Arity op) → Bool) : Finset (W × Bool) :=
  (spec.selectedPins op x).image fun a => (sources a, x a)

/-- Value of wire `w` when every input is set to the constant `b`. -/
@[expose] def cornerValueFor {σ : Signature.{u}} (I : Interpretation σ Bool) {n g : ℕ}
    (p : Program σ n g) (b : Bool) (w : Wire n g) : Bool :=
  p.trace I (fun _ => b) w

/-- Argument `(wire, cornerValueFor)` pairs queried at gate `k` on constant input `b`. -/
@[expose] def cornerArgumentsFor {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g : ℕ} (p : Program σ n g) (k : Fin g) (b : Bool) :
    Finset (Wire n g × Bool) :=
  argumentStatesFor spec (p.lines k).op (p.lines k).wires
    (fun a => cornerValueFor I p b ((p.lines k).wires a))

/-- An input wire has the value of its constant-input corner. -/
@[simp] theorem cornerValueFor_input {σ : Signature.{u}} (I : Interpretation σ Bool) {n g : ℕ}
    (p : Program σ n g) (b : Bool) (i : Fin n) :
    cornerValueFor I p b (.input i) = b := rfl

/-- Unfolding of `cornerValueFor` at a gate wire. -/
theorem cornerValueFor_gate {σ : Signature.{u}} (I : Interpretation σ Bool) {n g : ℕ}
    (p : Program σ n g) (b : Bool) (k : Fin g) :
    cornerValueFor I p b (.gate k) = I (p.lines k).op
      (fun a => cornerValueFor I p b ((p.lines k).wires a)) :=
  p.trace_gate I (fun _ => b) k

/-- Follow the certificates for both constant inputs under `spec`. -/
inductive NeededFor {σ : Signature.{u}} {I : Interpretation σ Bool} (spec : CornerPinSpec I)
    {n g : ℕ} (p : Program σ n g) (root : Wire n g) : Wire n g × Bool → Prop where
  | output : NeededFor spec p root (root, true)
  | argument {k : Fin g} {b : Bool}
      (h : NeededFor spec p root (.gate k, cornerValueFor I p b (.gate k)))
      {a : Fin (σ.Arity (p.lines k).op)}
      (ha : a ∈ spec.selectedPins (p.lines k).op
        (fun j => cornerValueFor I p b ((p.lines k).wires j))) :
      NeededFor spec p root ((p.lines k).wires a, cornerValueFor I p b ((p.lines k).wires a))

private noncomputable def neededStatesFor {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g : ℕ} (p : Program σ n g) (root : Wire n g) :
    Finset (Wire n g × Bool) :=
  open scoped Classical in Finset.univ.filter (NeededFor spec p root)

private noncomputable def neededValuesFor {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g : ℕ} (p : Program σ n g) (root : Wire n g)
    (w : Wire n g) : Finset Bool :=
  open scoped Classical in Finset.univ.filter fun b => NeededFor spec p root (w, b)

/-- Input coordinates whose constant value `b` is needed by a corner certificate under `spec`. -/
noncomputable def cornerInputsFor {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g : ℕ} (p : Program σ n g) (root : Wire n g) (b : Bool) :
    Finset (Fin n) :=
  open scoped Classical in Finset.univ.filter fun i => NeededFor spec p root (.input i, b)

open scoped Classical in
/-- Union of the two argument requests at a gate, with inactive corners omitted. -/
@[expose] noncomputable def requestedArgumentsFor {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g : ℕ} (p : Program σ n g) (root : Wire n g)
    (k : Fin g) : Finset (Wire n g × Bool) :=
  (if NeededFor spec p root (.gate k, cornerValueFor I p false (.gate k)) then
    cornerArgumentsFor spec p k false else ∅) ∪
    (if NeededFor spec p root (.gate k, cornerValueFor I p true (.gate k)) then
      cornerArgumentsFor spec p k true else ∅)

open scoped Classical in
/-- Generic per-gate union bound for corner certificates with per-operation extra cost
`gateExtra : σ.Op → ℕ`. -/
theorem card_cornerArgumentsFor_union_le {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g : ℕ} (p : Program σ n g) (k : Fin g)
    (gateExtra : σ.Op → ℕ)
    (hUnion : (cornerArgumentsFor spec p k false ∪ cornerArgumentsFor spec p k true).card ≤
      (if cornerValueFor I p false (.gate k) = cornerValueFor I p true (.gate k) then 1 else 2) +
        gateExtra (p.lines k).op)
    (active : Bool → Prop) (S : Finset Bool)
    (hActive : ∀ b, active b → cornerValueFor I p b (.gate k) ∈ S) :
    ((if active false then cornerArgumentsFor spec p k false else ∅) ∪
      (if active true then cornerArgumentsFor spec p k true else ∅)).card ≤
      S.card + gateExtra (p.lines k).op := by
  classical
  have hOne (b : Bool) (hb : active b) :
      (cornerArgumentsFor spec p k b).card ≤ S.card + gateExtra (p.lines k).op := by
    have hcard := Finset.card_pos.mpr ⟨_, hActive b hb⟩
    have hsub : cornerArgumentsFor spec p k b ⊆
        cornerArgumentsFor spec p k false ∪ cornerArgumentsFor spec p k true := by
      cases b <;> simp
    split_ifs at hUnion with heq
    · have := Finset.card_le_card hsub
      omega
    · have hlt : (cornerArgumentsFor spec p k b).card <
          (cornerArgumentsFor spec p k false ∪ cornerArgumentsFor spec p k true).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => heq ?_⟩)
        have hnot : cornerArgumentsFor spec p k (!b) ⊆ cornerArgumentsFor spec p k b :=
          hEq ▸ by cases b <;> simp
        have hval : cornerValueFor I p b (.gate k) = cornerValueFor I p (!b) (.gate k) := by
          rw [cornerValueFor_gate, cornerValueFor_gate]
          refine spec.agrees _ _ _ fun a ha => ?_
          obtain ⟨_, _, hpair⟩ := Finset.mem_image.mp (hnot (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
          exact (congrArg (cornerValueFor I p b) (Prod.mk.inj hpair).1.symm).trans
            (Prod.mk.inj hpair).2
        cases b <;> [exact hval; exact hval.symm]
      omega
  by_cases h0 : active false <;> by_cases h1 : active true <;>
    simp only [h0, h1, ↓reduceIte, Finset.union_empty, Finset.empty_union,
      Finset.card_empty, Nat.zero_le]
  · split_ifs at hUnion with heq
    · have := Finset.card_pos.mpr ⟨_, hActive false h0⟩
      omega
    · have := (Finset.card_pair heq).symm.trans_le <| Finset.card_le_card <|
        Finset.insert_subset (hActive false h0) (Finset.singleton_subset_iff.mpr (hActive true h1))
      omega
  · exact hOne false h0
  · exact hOne true h1

open scoped Classical in
/-- Partition a wire–value predicate cardinality into input demands and per-gate counts. -/
theorem card_stateSet {n g : ℕ} (marked : Wire n g × Bool → Prop) :
    (Finset.univ.filter marked).card =
      (Finset.univ.filter fun i => marked (.input i, false)).card +
        (Finset.univ.filter fun i => marked (.input i, true)).card +
        ∑ k : Fin g, (Finset.univ.filter fun b => marked (.gate k, b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_prod_type, ← (Wire.equiv n g).symm.sum_comp, Fintype.sum_sum_type]
  simp only [Wire.equiv, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_comm, Fintype.sum_bool]
  ac_rfl

/-- Charge only gates from `S` if their active argument requests cover all requests outside `S`.
The other gates need no extra credit or per-gate request bounds, even when their own outputs are
requested. -/
theorem card_cornerInputsFor_le_of_cover {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g : ℕ} (p : Program σ n g) (root : Wire n g)
    (gateExtra : σ.Op → ℕ) (S : Finset (Fin g))
    (hUnion : ∀ k ∈ S,
      (cornerArgumentsFor spec p k false ∪ cornerArgumentsFor spec p k true).card ≤
        (if cornerValueFor I p false (.gate k) = cornerValueFor I p true (.gate k) then 1 else 2) +
          gateExtra (p.lines k).op)
    (hcover : ∀ k ∉ S, requestedArgumentsFor spec p root k ⊆
      S.biUnion (requestedArgumentsFor spec p root)) :
    (cornerInputsFor spec p root false).card + (cornerInputsFor spec p root true).card ≤
      (∑ k ∈ S, gateExtra (p.lines k).op) + 1 := by
  classical
  have hSub : neededStatesFor spec p root ⊆
      insert (root, true) (S.biUnion (requestedArgumentsFor spec p root)) := by
    intro key hKey
    induction (Finset.mem_filter.mp hKey).2 with
    | output => exact Finset.mem_insert_self ..
    | @argument k b h a ha =>
      refine Finset.mem_insert_of_mem ?_
      have hArg : ((p.lines k).wires a, cornerValueFor I p b ((p.lines k).wires a)) ∈
          cornerArgumentsFor spec p k b := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hMem : ((p.lines k).wires a, cornerValueFor I p b ((p.lines k).wires a)) ∈
          requestedArgumentsFor spec p root k := by
        cases b <;> simp [requestedArgumentsFor, h, hArg]
      exact if hk : k ∈ S then Finset.mem_biUnion.mpr ⟨k, hk, hMem⟩ else hcover k hk hMem
  have hReq (k : Fin g) (hk : k ∈ S) : (requestedArgumentsFor spec p root k).card ≤
      (neededValuesFor spec p root (.gate k)).card + gateExtra (p.lines k).op :=
    card_cornerArgumentsFor_union_le spec p k gateExtra (hUnion k hk)
      (fun b => NeededFor spec p root (.gate k, cornerValueFor I p b (.gate k)))
      (neededValuesFor spec p root (.gate k))
      fun _ hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  have h1 : (neededStatesFor spec p root).card ≤
      (∑ k : Fin g, (neededValuesFor spec p root (.gate k)).card) +
        (∑ k ∈ S, gateExtra (p.lines k).op) + 1 :=
    (Finset.card_le_card hSub).trans <| (Finset.card_insert_le ..).trans <|
      Nat.add_le_add_right (Finset.card_biUnion_le.trans <| (Finset.sum_le_sum hReq).trans <| by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset (Finset.subset_univ S)) _) 1
  have hCard := card_stateSet (NeededFor spec p root)
  change (neededStatesFor spec p root).card = (cornerInputsFor spec p root false).card +
    (cornerInputsFor spec p root true).card +
    ∑ k : Fin g, (neededValuesFor spec p root (.gate k)).card at hCard
  omega

/-- Generic total input corner-demand bound in terms of `∑ k : Fin g, gateExtra (p.lines k).op`. -/
theorem card_cornerInputsFor_le {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g : ℕ} (p : Program σ n g) (root : Wire n g)
    (gateExtra : σ.Op → ℕ)
    (hUnion : ∀ k, (cornerArgumentsFor spec p k false ∪ cornerArgumentsFor spec p k true).card ≤
      (if cornerValueFor I p false (.gate k) = cornerValueFor I p true (.gate k) then 1 else 2) +
        gateExtra (p.lines k).op) :
    (cornerInputsFor spec p root false).card + (cornerInputsFor spec p root true).card ≤
      (∑ k : Fin g, gateExtra (p.lines k).op) + 1 :=
  card_cornerInputsFor_le_of_cover spec p root gateExtra Finset.univ
    (fun k _ => hUnion k) (fun _ hk => (hk (Finset.mem_univ _)).elim)

/-- Generic soundness: agreeing on `cornerInputsFor` forces the circuit output to `true`. -/
theorem agrees_on_cornerInputsFor {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g : ℕ} (p : Program σ n g) (root : Wire n g) (b : Bool)
    (hRoot : cornerValueFor I p b root = true) (x : BitString n)
    (agree : ∀ i ∈ cornerInputsFor spec p root b, x i = b) : p.trace I x root = true := by
  classical
  have hTrace : ∀ w, NeededFor spec p root (w, cornerValueFor I p b w) →
      p.trace I x w = cornerValueFor I p b w :=
    p.wire_induction
      (fun i hi => agree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      (fun k ih hk => by
        rw [p.trace_gate, cornerValueFor_gate]
        exact spec.agrees _ _ _ fun a ha => ih a (.argument hk ha))
  exact (hTrace root (hRoot.symm ▸ .output)).trans hRoot

/-- If a program computes a sparse function `f` at `root` accepting the constant `b` input,
the `b`-corner certificate under `spec` queries at least `n - B` inputs. -/
theorem le_card_cornerInputsFor_add_of_sparse {σ : Signature.{u}} {I : Interpretation σ Bool}
    (spec : CornerPinSpec I) {n g B : ℕ} (p : Program σ n g) (root : Wire n g)
    {f : BitString n → Bool} (hEval : ∀ x, p.trace I x root = f x)
    (hSparse : (acceptingTables f).card ≤ 2 ^ B) (b : Bool) (hb : f (fun _ => b) = true) :
    n ≤ (cornerInputsFor spec p root b).card + B := by
  have hRoot : cornerValueFor I p b root = true := (hEval _).trans hb
  have hFree := card_univ_sdiff_le_of_accepts_agreeing hSparse (fun _ => b)
    (cornerInputsFor spec p root b) fun x hx =>
    (hEval x).symm.trans (agrees_on_cornerInputsFor spec p root b hRoot x hx)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at hFree
  omega

end Generic

/-- Select argument pins sufficient to certify a gate's value at an assignment. -/
@[expose] def selectedPins :
    (op : Op) → (Fin (signature.Arity op) → Bool) → Finset (Fin (signature.Arity op))
  | .const _, _ => ∅
  | .not, _ => {0}
  | .and, x => if x 0 then (if x 1 then Finset.univ else {1}) else {0}
  | .or, x => if x 0 then {0} else (if x 1 then {1} else Finset.univ)

/-- Agreeing on `selectedPins op x` certifies `interpretation op y = interpretation op x`. -/
theorem agrees_of_selectedPins (op : Op) (x y : Fin (signature.Arity op) → Bool)
    (h : ∀ a ∈ selectedPins op x, y a = x a) : interpretation op y = interpretation op x := by
  cases op with
  | const b => rfl
  | not => simpa [interpretation] using congrArg Bool.not (h 0 (by simp [selectedPins]))
  | and | or =>
    cases hx₀ : x 0 <;> cases hx₁ : x 1 <;>
      simp_all [selectedPins, interpretation, Fin.forall_fin_two]

/-- Corner pin specification for the De Morgan signature `Boolean.signature`. -/
abbrev deMorganPinSpec : CornerPinSpec interpretation :=
  ⟨selectedPins, agrees_of_selectedPins⟩

/-- Source wire–value pairs queried by `selectedPins op x`. -/
abbrev argumentStates {W : Type*} [DecidableEq W] (op : Op)
    (sources : Fin (signature.Arity op) → W) (x : Fin (signature.Arity op) → Bool) :
    Finset (W × Bool) :=
  argumentStatesFor deMorganPinSpec op sources x

/-- At most two argument states are queried by a binary or unary gate. -/
theorem card_argumentStates_le {W : Type*} [DecidableEq W] (op : Op)
    (sources : Fin (signature.Arity op) → W) (x : Fin (signature.Arity op) → Bool) :
    (argumentStates op sources x).card ≤ 2 :=
  Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by cases op <;> simp))

/-- Across two evaluations, at most two (when equal) or three distinct argument states are
queried. -/
private theorem union_bound {W : Type*} [DecidableEq W] (op : Op)
    (sources : Fin (signature.Arity op) → W) (x y : Fin (signature.Arity op) → Bool) :
    (argumentStates op sources x ∪ argumentStates op sources y).card ≤
      if interpretation op x = interpretation op y then 2 else 3 := by
  cases op with
  | const _ => simp [argumentStatesFor, selectedPins]
  | not =>
    have h (z : Fin 1 → Bool) : (argumentStates .not sources z).card ≤ 1 := by
      simp [argumentStatesFor, selectedPins]
    have := (Finset.card_union_le _ _).trans (Nat.add_le_add (h x) (h y))
    split_ifs <;> omega
  | and | or =>
    have hxy : x = ![x 0, x 1] ∧ y = ![y 0, y 1] :=
      ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl⟩
    rw [hxy.1, hxy.2]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
      first
      | simpa only [interpretation, Finset.union_self, ↓reduceIte] using
          card_argumentStates_le _ sources _
      | exact (Finset.card_union_le _ _).trans <|
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by decide)

variable {n g : ℕ}

/-- Value of wire `w` when every input is set to the constant `b`. -/
abbrev cornerValue (p : Program signature n g) (b : Bool) (w : Wire n g) : Bool :=
  cornerValueFor interpretation p b w

/-- Argument `(wire, cornerValue)` pairs queried at gate `k` on constant input `b`. -/
abbrev cornerArguments (p : Program signature n g) (k : Fin g) (b : Bool) :
    Finset (Wire n g × Bool) :=
  cornerArgumentsFor deMorganPinSpec p k b

/-- An input wire has the value of its constant-input corner. -/
theorem cornerValue_input (p : Program signature n g) (b : Bool) (i : Fin n) :
    cornerValue p b (.input i) = b := rfl

/-- Unfolding of `cornerValue` at a gate wire. -/
theorem cornerValue_gate (p : Program signature n g) (b : Bool) (k : Fin g) :
    cornerValue p b (.gate k) = interpretation (p.lines k).op
      (fun a => cornerValue p b ((p.lines k).wires a)) :=
  cornerValueFor_gate interpretation p b k

open scoped Classical in
/-- Input coordinates whose constant value `b` is needed by a corner certificate. -/
noncomputable abbrev cornerInputs (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin n) :=
  cornerInputsFor deMorganPinSpec p root b

private theorem cornerArguments_union_bound (p : Program signature n g) (k : Fin g) :
    (cornerArguments p k false ∪ cornerArguments p k true).card ≤
      (if cornerValue p false (.gate k) = cornerValue p true (.gate k) then 1 else 2) + 1 := by
  refine (union_bound (p.lines k).op (p.lines k).wires
    (fun a => cornerValue p false ((p.lines k).wires a))
    (fun a => cornerValue p true ((p.lines k).wires a))).trans_eq ?_
  rw [cornerValue_gate, cornerValue_gate]
  split_ifs <;> rfl

open scoped Classical in
/-- The selected corners of a gate request at most one more argument state than the number of
gate values in the ledger. -/
theorem card_cornerArguments_union_le (p : Program signature n g) (k : Fin g)
    (active : Bool → Prop) (S : Finset Bool)
    (hActive : ∀ b, active b → cornerValue p b (.gate k) ∈ S) :
    ((if active false then cornerArguments p k false else ∅) ∪
      (if active true then cornerArguments p k true else ∅)).card ≤ S.card + 1 :=
  card_cornerArgumentsFor_union_le deMorganPinSpec p k (fun _ => 1)
    (cornerArguments_union_bound p k) active S hActive

/-- Total input corner demands for both constant inputs are bounded by `g + 1`. -/
theorem card_cornerInputs_le (p : Program signature n g) (root : Wire n g) :
    (cornerInputs p root false).card + (cornerInputs p root true).card ≤ g + 1 := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    card_cornerInputsFor_le deMorganPinSpec p root (fun _ => 1) (cornerArguments_union_bound p)

/-- Agreeing on the needed corner inputs forces the circuit output to `true`. -/
theorem agrees_on_cornerInputs (p : Program signature n g) (root : Wire n g) (b : Bool)
    (hRoot : cornerValue p b root = true) (x : BitString n)
    (agree : ∀ i ∈ cornerInputs p root b, x i = b) : p.trace interpretation x root = true :=
  agrees_on_cornerInputsFor deMorganPinSpec p root b hRoot x agree

end CornerCertificates

open CornerCertificates

/-- Near twice the truth-table length, with an explicit loss of order `m^2 log m`. -/
theorem mcspSquare_two_certificate_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    2 * 2 ^ m ≤ complexity interpretation (single (mcspSquare m)) +
      1 + 2 * descriptionBitBound m := by
  obtain ⟨c, hc, hSize⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (mcspSquare m))
  have hEval : ∀ x, c.program.trace interpretation x (c.outputs 0) = mcspSquare m x :=
    fun x => congrFun (hc x) 0
  have h0 := le_card_cornerInputsFor_add_of_sparse deMorganPinSpec c.program (c.outputs 0)
    hEval (card_accepting_mcspSquare_le m) false (mcspSquare_constant_table m hm false)
  have h1 := le_card_cornerInputsFor_add_of_sparse deMorganPinSpec c.program (c.outputs 0)
    hEval (card_accepting_mcspSquare_le m) true (mcspSquare_constant_table m hm true)
  have hSum := card_cornerInputs_le c.program (c.outputs 0)
  dsimp only [cornerInputs] at hSum
  omega

/-- Finite circuit size lower bound for `mcspSquare 16` (`N = 65536`, cutoff `256`). -/
theorem mcspSquare_sixteen_lower_bound :
    120277 ≤ complexity interpretation (single (mcspSquare 16)) := by
  have h := mcspSquare_two_certificate_lower_bound 16 (by decide)
  have hBits : descriptionBitBound 16 = 5397 := by decide
  rw [hBits] at h
  omega

end Cslib.MCSP.Restrictions
