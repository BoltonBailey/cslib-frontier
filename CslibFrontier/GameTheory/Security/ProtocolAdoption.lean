/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Strategic.Payoff
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Network effects and security protocol adoption games

Following Katz and Shapiro [KatzShapiro1985] and Ozment and Schechter [OzmentSchechter2006]
(surveyed in [AndersonMooreNagarajaOzment2007], §25.2.2, p. 636), many security protocols (such as
DNSSEC or secure routing) exhibit positive network externalities: each agent `i : ι` decides
whether to adopt (`true`) at upfront cost `adoptCost i`, earning standalone / intraorganizational
benefit `intrinsic i` plus network benefit `netBenefit i k` depending on the total number `k` of
adopters (and payoff `0` when not adopting).

When standalone plus single-adopter network benefits fall below cost (`intrinsic i + netBenefit i 1
< adoptCost i`), zero adoption is a strict pure Nash equilibrium (**bootstrapping trap**) even when
universal adoption is Pareto-superior and a Strong Nash equilibrium. Conversely, a single club or
organization controlling a critical-mass coalition `C` can profitably adopt jointly and immediately
tip the rest of the network to universal adoption; likewise, sufficient intraorganizational benefits
(as in SSH, IPsec, or early fax deployment, [AndersonMooreNagarajaOzment2007], p. 636) eliminate
the zero-adoption trap and make universal adoption the unique pure Nash equilibrium via a two-wave
cascade.

## Main definitions

* `Cslib.GameTheory.ProtocolAdoptionSpec`: heterogeneous `ι`-agent network-externalities protocol
  adoption specification (`adoptCost`, `intrinsic`, `netBenefit`).
* `Cslib.GameTheory.symmetricAdoptionSpec`: identical-agent adoption game with parameters
  `(r, c, v)`.
* `Cslib.GameTheory.ProtocolAdoptionSpec.adopterCount`, `otherAdopters`, `toPayoffGame`,
  `toCostGame`: adopter counts and induced strategic games.
* `Cslib.GameTheory.ProtocolAdoptionSpec.bestResponseLow`, `bestResponseHigh`: monotone
  best-response `OrderHom`s on the Boolean profile lattice `ι → Bool` (breaking ties to `false`
  and `true`, respectively).

## Main results

* `Cslib.GameTheory.ProtocolAdoptionSpec.isPureNash_toPayoffGame_iff`,
  `Cslib.GameTheory.ProtocolAdoptionSpec.isStrictPureNash_toPayoffGame_iff`: exact pure and strict
  pure Nash characterizations.
* `Cslib.GameTheory.ProtocolAdoptionSpec.isPureNash_lfp_bestResponseLow`,
  `Cslib.GameTheory.ProtocolAdoptionSpec.isPureNash_gfp_bestResponseHigh`,
  `Cslib.GameTheory.ProtocolAdoptionSpec.lfp_le_of_isPureNash`,
  `Cslib.GameTheory.ProtocolAdoptionSpec.le_gfp_of_isPureNash`: Tarski least and greatest pure
  Nash equilibria bounding every pure Nash equilibrium of any positive-externality adoption game.
* `Cslib.GameTheory.ProtocolAdoptionSpec.bootstrappingTrap_and_strongNash`: coexistence of the
  zero-adoption strict Nash trap and the Pareto-dominant, Strong-Nash universal-adoption
  equilibrium (while zero adoption fails `IsStrongEquilibrium`).
* `Cslib.GameTheory.eq_const_of_isPureNash_symmetricAdoptionSpec`: under strictly increasing
  symmetric network externalities, every pure Nash equilibrium is extreme (`all true` or
  `all false`).
* `Cslib.GameTheory.ProtocolAdoptionSpec.club_bootstrapping_and_tipping`: a critical-mass
  club/organization `C` has a strictly beneficial coalitional deviation from zero adoption that
  tips every remaining agent in one wave to a self-enforcing universal-adoption strict Nash
  equilibrium.
* `Cslib.GameTheory.ProtocolAdoptionSpec.intraorg_bootstrapping_unique_equilibrium`: when an
  initial organization `C` derives sufficient intraorganizational benefit to adopt independently
  and its size exceeds external agents' critical mass, two best-response waves reach universal
  adoption and `fun _ => true` becomes the **unique** pure Nash equilibrium.

## References

* [R. Anderson, T. Moore, S. Nagaraja, and A. Ozment, *Incentives and Information
  Security*][AndersonMooreNagarajaOzment2007], §25.2.2, p. 636
* [M. L. Katz and C. Shapiro, *Network Externalities, Competition, and
  Compatibility*][KatzShapiro1985]
* [A. Ozment and S. E. Schechter, *Bootstrapping the Adoption of Internet Security
  Protocols*][OzmentSchechter2006]
-/

public noncomputable section

open Finset Function

namespace Cslib.GameTheory

/-- Parameters of a finite-player **security protocol adoption game** with network externalities
(formalizing the coordination and bootstrapping model of [AndersonMooreNagarajaOzment2007],
§25.2.2, p. 636; [KatzShapiro1985]; [OzmentSchechter2006]). Each agent `i : ι` chooses `Bool`
(`true` = adopt, `false` = do not adopt). -/
structure ProtocolAdoptionSpec (ι : Type*) where
  /-- Upfront deployment cost `c_i` paid by agent `i` upon adopting. -/
  adoptCost : ι → ℝ
  /-- Standalone / intraorganizational benefit `r_i` gained by `i` upon adopting regardless of
  external network size. -/
  intrinsic : ι → ℝ
  /-- Network-externality benefit `v_i(k)` enjoyed by adopting agent `i` when `k` total agents
  adopt. -/
  netBenefit : ι → ℕ → ℝ

/-- Symmetric protocol adoption game where all agents share standalone benefit `r`, deployment cost
`c`, and network externality curve `v : ℕ → ℝ`. -/
@[expose] def symmetricAdoptionSpec (ι : Type*) (r c : ℝ) (v : ℕ → ℝ) :
    ProtocolAdoptionSpec ι where
  adoptCost := fun _ => c
  intrinsic := fun _ => r
  netBenefit := fun _ => v

namespace ProtocolAdoptionSpec

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ProtocolAdoptionSpec ι)

/-- Total number of adopting agents under profile `s`. -/
@[expose] def adopterCount (s : ι → Bool) : ℕ :=
  (univ.filter fun j => s j = true).card

/-- Number of adopting agents other than `i` under profile `s`. -/
@[expose] def otherAdopters (i : ι) (s : ι → Bool) : ℕ :=
  ((univ.erase i).filter fun j => s j = true).card

omit [DecidableEq ι] in
@[simp] theorem adopterCount_allFalse : adopterCount (fun _ : ι => false) = 0 := by
  simp [adopterCount]

omit [DecidableEq ι] in
@[simp] theorem adopterCount_allTrue : adopterCount (fun _ : ι => true) = Fintype.card ι := by
  simp [adopterCount]

omit [DecidableEq ι] in
theorem adopterCount_le_card (s : ι → Bool) : adopterCount s ≤ Fintype.card ι :=
  (card_filter_le _ _).trans_eq card_univ

private theorem otherAdopters_update_self (i : ι) (s : ι → Bool) (b : Bool) :
    otherAdopters i (update s i b) = otherAdopters i s := by
  simp only [otherAdopters]
  congr 1
  exact filter_congr fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]

private theorem adopterCount_eq_otherAdopters_add_one {i : ι} {s : ι → Bool} (hi : s i = true) :
    adopterCount s = otherAdopters i s + 1 := by
  have hmem : i ∈ univ.filter (fun j => s j = true) :=
    mem_filter.mpr ⟨mem_univ i, hi⟩
  have herase : (univ.filter fun j => s j = true).erase i =
      (univ.erase i).filter (fun j => s j = true) := (filter_erase _ _ _).symm
  rw [adopterCount, otherAdopters, ← herase, card_erase_add_one hmem]

private theorem adopterCount_eq_otherAdopters {i : ι} {s : ι → Bool} (hi : s i = false) :
    adopterCount s = otherAdopters i s := by
  have hnot : i ∉ univ.filter (fun j => s j = true) := by
    simp [hi]
  have herase : (univ.filter fun j => s j = true).erase i =
      (univ.erase i).filter (fun j => s j = true) := (filter_erase _ _ _).symm
  rw [adopterCount, otherAdopters, ← herase, erase_eq_of_notMem hnot]

private theorem adopterCount_update_true (i : ι) (s : ι → Bool) :
    adopterCount (update s i true) = otherAdopters i s + 1 := by
  rw [adopterCount_eq_otherAdopters_add_one (update_self i true s), otherAdopters_update_self]

theorem otherAdopters_mono (i : ι) : Monotone (otherAdopters (ι := ι) i) := fun s t hst => by
  refine card_le_card fun j hj => ?_
  simp only [mem_filter] at hj ⊢
  exact ⟨hj.1, le_antisymm (Bool.le_true _) (hj.2 ▸ hst j)⟩

@[simp] theorem adopterCount_indicator (C : Finset ι) :
    adopterCount (fun i : ι => decide (i ∈ C)) = C.card := by
  simp only [adopterCount, decide_eq_true_eq]
  congr 1
  ext i
  simp

omit [DecidableEq ι] in
private theorem card_add_one_le_of_notMem {C : Finset ι} {i : ι} (hi : i ∉ C) :
    C.card + 1 ≤ Fintype.card ι := by
  have hssub : C ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_univ C, fun heq => hi (heq.symm ▸ mem_univ i)⟩
  exact Nat.succ_le_of_lt ((card_lt_card hssub).trans_eq card_univ)

/-- Strategic payoff game induced by `G`: adopting agent `i` obtains net payoff
`intrinsic i + netBenefit i (adopterCount s) - adoptCost i`, while non-adopters receive `0`. -/
@[expose] def toPayoffGame : PayoffGame ι (fun _ => Bool) where
  payoff i s :=
    if s i then G.intrinsic i + G.netBenefit i (adopterCount s) - G.adoptCost i else 0

/-- Cost-minimization view `G.toPayoffGame.toCostGame` enabling reuse of `CostGame.IsStrongNash`
and `CostGame.IsStrongEquilibrium`. -/
abbrev toCostGame : CostGame ι (fun _ => Bool) :=
  G.toPayoffGame.toCostGame

/-- **Pure Nash characterization** of a protocol adoption game: adopters cover their cost at
`adopterCount s`, and non-adopters cannot profitably join at `adopterCount s + 1`. -/
theorem isPureNash_toPayoffGame_iff (s : ι → Bool) :
    G.toPayoffGame.IsPureNash s ↔
      ∀ i, (s i = true → G.adoptCost i ≤ G.intrinsic i + G.netBenefit i (adopterCount s)) ∧
        (s i = false → G.intrinsic i + G.netBenefit i (adopterCount s + 1) ≤ G.adoptCost i) := by
  refine ⟨fun hN i => ⟨fun hT => ?_, fun hF => ?_⟩, fun h i b => ?_⟩
  · have hle := hN i false
    simp only [toPayoffGame, update_self, Bool.false_eq_true, ↓reduceIte, hT] at hle
    linarith
  · have hle := hN i true
    simp only [toPayoffGame, update_self, ↓reduceIte, hF, Bool.false_eq_true,
      adopterCount_update_true, ← adopterCount_eq_otherAdopters hF] at hle
    linarith
  · obtain ⟨hT, hF⟩ := h i
    cases hs : s i <;> cases b
    · rw [← hs, update_eq_self]
    · simp only [toPayoffGame, update_self, ↓reduceIte, hs, Bool.false_eq_true,
        adopterCount_update_true, ← adopterCount_eq_otherAdopters hs]
      linarith [hF hs]
    · simp only [toPayoffGame, update_self, Bool.false_eq_true, ↓reduceIte, hs]
      linarith [hT hs]
    · rw [← hs, update_eq_self]

/-- **Strict pure Nash characterization** of a protocol adoption game. -/
theorem isStrictPureNash_toPayoffGame_iff (s : ι → Bool) :
    G.toPayoffGame.IsStrictPureNash s ↔
      ∀ i, (s i = true → G.adoptCost i < G.intrinsic i + G.netBenefit i (adopterCount s)) ∧
        (s i = false → G.intrinsic i + G.netBenefit i (adopterCount s + 1) < G.adoptCost i) := by
  refine ⟨fun hN i => ⟨fun hT => ?_, fun hF => ?_⟩, fun h i b hb => ?_⟩
  · have hlt := hN i false (by simp [hT])
    simp only [toPayoffGame, update_self, Bool.false_eq_true, ↓reduceIte, hT] at hlt
    linarith
  · have hlt := hN i true (by simp [hF])
    simp only [toPayoffGame, update_self, ↓reduceIte, hF, Bool.false_eq_true,
      adopterCount_update_true, ← adopterCount_eq_otherAdopters hF] at hlt
    linarith
  · obtain ⟨hT, hF⟩ := h i
    cases hs : s i <;> cases b
    · exact False.elim (hb hs.symm)
    · simp only [toPayoffGame, update_self, ↓reduceIte, hs, Bool.false_eq_true,
        adopterCount_update_true, ← adopterCount_eq_otherAdopters hs]
      linarith [hF hs]
    · simp only [toPayoffGame, update_self, Bool.false_eq_true, ↓reduceIte, hs]
      linarith [hT hs]
    · exact False.elim (hb hs.symm)

theorem isStrictPureNash_allFalse_iff :
    G.toPayoffGame.IsStrictPureNash (fun _ => false) ↔
      ∀ i, G.intrinsic i + G.netBenefit i 1 < G.adoptCost i := by
  rw [G.isStrictPureNash_toPayoffGame_iff]
  simp [adopterCount_allFalse]

theorem isStrictPureNash_allTrue_iff :
    G.toPayoffGame.IsStrictPureNash (fun _ => true) ↔
      ∀ i, G.adoptCost i < G.intrinsic i + G.netBenefit i (Fintype.card ι) := by
  rw [G.isStrictPureNash_toPayoffGame_iff]
  simp [adopterCount_allTrue]

/-! ### Supermodularity and Tarski least/greatest pure Nash equilibria -/

/-- Monotone best-response map breaking ties toward non-adoption (`false`): agent `i` adopts iff
adoption is strictly profitable against `otherAdopters i s`. -/
def bestResponseLow (hMono : ∀ i, Monotone (G.netBenefit i)) : (ι → Bool) →o (ι → Bool) where
  toFun s i := decide (G.adoptCost i < G.intrinsic i + G.netBenefit i (otherAdopters i s + 1))
  monotone' s t hst i := by
    by_cases h : G.adoptCost i < G.intrinsic i + G.netBenefit i (otherAdopters i s + 1)
    · have hle : G.netBenefit i (otherAdopters i s + 1) ≤
          G.netBenefit i (otherAdopters i t + 1) :=
        hMono i (Nat.add_le_add_right (otherAdopters_mono i hst) 1)
      have hlt : G.adoptCost i < G.intrinsic i + G.netBenefit i (otherAdopters i t + 1) := by
        linarith
      simp [h, hlt]
    · simp [h]

/-- Monotone best-response map breaking ties toward adoption (`true`): agent `i` adopts iff
adoption is weakly profitable against `otherAdopters i s`. -/
def bestResponseHigh (hMono : ∀ i, Monotone (G.netBenefit i)) : (ι → Bool) →o (ι → Bool) where
  toFun s i := decide (G.adoptCost i ≤ G.intrinsic i + G.netBenefit i (otherAdopters i s + 1))
  monotone' s t hst i := by
    by_cases h : G.adoptCost i ≤ G.intrinsic i + G.netBenefit i (otherAdopters i s + 1)
    · have hle : G.netBenefit i (otherAdopters i s + 1) ≤
          G.netBenefit i (otherAdopters i t + 1) :=
        hMono i (Nat.add_le_add_right (otherAdopters_mono i hst) 1)
      have hle' : G.adoptCost i ≤ G.intrinsic i + G.netBenefit i (otherAdopters i t + 1) := by
        linarith
      simp [h, hle']
    · simp [h]

@[simp] theorem bestResponseLow_apply (hMono : ∀ i, Monotone (G.netBenefit i))
    (s : ι → Bool) (i : ι) :
    G.bestResponseLow hMono s i =
      decide (G.adoptCost i < G.intrinsic i + G.netBenefit i (otherAdopters i s + 1)) := by rfl

@[simp] theorem bestResponseHigh_apply (hMono : ∀ i, Monotone (G.netBenefit i))
    (s : ι → Bool) (i : ι) :
    G.bestResponseHigh hMono s i =
      decide (G.adoptCost i ≤ G.intrinsic i + G.netBenefit i (otherAdopters i s + 1)) := by rfl

private theorem isPureNash_of_bestResponseLow_eq {hMono : ∀ i, Monotone (G.netBenefit i)}
    {s : ι → Bool} (hfp : G.bestResponseLow hMono s = s) : G.toPayoffGame.IsPureNash s := by
  rw [G.isPureNash_toPayoffGame_iff]
  intro i
  have hi : decide (G.adoptCost i < G.intrinsic i + G.netBenefit i (otherAdopters i s + 1)) = s i :=
    congrFun hfp i
  refine ⟨fun hT => ?_, fun hF => ?_⟩
  · rw [adopterCount_eq_otherAdopters_add_one hT]
    exact (of_decide_eq_true (hi.trans hT)).le
  · rw [adopterCount_eq_otherAdopters hF]
    exact le_of_not_gt (of_decide_eq_false (hi.trans hF))

private theorem isPureNash_of_bestResponseHigh_eq {hMono : ∀ i, Monotone (G.netBenefit i)}
    {s : ι → Bool} (hfp : G.bestResponseHigh hMono s = s) : G.toPayoffGame.IsPureNash s := by
  rw [G.isPureNash_toPayoffGame_iff]
  intro i
  have hi : decide (G.adoptCost i ≤ G.intrinsic i + G.netBenefit i (otherAdopters i s + 1)) = s i :=
    congrFun hfp i
  refine ⟨fun hT => ?_, fun hF => ?_⟩
  · rw [adopterCount_eq_otherAdopters_add_one hT]
    exact of_decide_eq_true (hi.trans hT)
  · rw [adopterCount_eq_otherAdopters hF]
    exact (lt_of_not_ge (of_decide_eq_false (hi.trans hF))).le

/-- **Tarski least pure Nash equilibrium**: under positive network externalities,
`OrderHom.lfp (G.bestResponseLow hMono)` is a pure Nash equilibrium of `G.toPayoffGame`. -/
theorem isPureNash_lfp_bestResponseLow (hMono : ∀ i, Monotone (G.netBenefit i)) :
    G.toPayoffGame.IsPureNash (OrderHom.lfp (G.bestResponseLow hMono)) :=
  G.isPureNash_of_bestResponseLow_eq (OrderHom.map_lfp (G.bestResponseLow hMono))

/-- **Tarski greatest pure Nash equilibrium**: under positive network externalities,
`OrderHom.gfp (G.bestResponseHigh hMono)` is a pure Nash equilibrium of `G.toPayoffGame`. -/
theorem isPureNash_gfp_bestResponseHigh (hMono : ∀ i, Monotone (G.netBenefit i)) :
    G.toPayoffGame.IsPureNash (OrderHom.gfp (G.bestResponseHigh hMono)) :=
  G.isPureNash_of_bestResponseHigh_eq (OrderHom.map_gfp (G.bestResponseHigh hMono))

/-- Every pure Nash equilibrium lies pointwise above `OrderHom.lfp (G.bestResponseLow hMono)`. -/
theorem lfp_le_of_isPureNash (hMono : ∀ i, Monotone (G.netBenefit i)) {s : ι → Bool}
    (hs : G.toPayoffGame.IsPureNash s) :
    OrderHom.lfp (G.bestResponseLow hMono) ≤ s := by
  refine OrderHom.lfp_le (G.bestResponseLow hMono) fun i => ?_
  cases hsi : s i
  · have hF := ((G.isPureNash_toPayoffGame_iff s).mp hs i).2 hsi
    rw [adopterCount_eq_otherAdopters hsi] at hF
    rw [bestResponseLow_apply, decide_eq_false (not_lt.mpr hF)]
  · exact Bool.le_true _

/-- Every pure Nash equilibrium lies pointwise below `OrderHom.gfp (G.bestResponseHigh hMono)`. -/
theorem le_gfp_of_isPureNash (hMono : ∀ i, Monotone (G.netBenefit i)) {s : ι → Bool}
    (hs : G.toPayoffGame.IsPureNash s) :
    s ≤ OrderHom.gfp (G.bestResponseHigh hMono) := by
  refine OrderHom.le_gfp (G.bestResponseHigh hMono) fun i => ?_
  cases hsi : s i
  · exact Bool.false_le _
  · have hT := ((G.isPureNash_toPayoffGame_iff s).mp hs i).1 hsi
    rw [adopterCount_eq_otherAdopters_add_one hsi] at hT
    rw [bestResponseHigh_apply, decide_eq_true hT]

/-! ### Bootstrapping trap, Strong Nash optimality, and club/organizational cascades -/

/-- **Bootstrapping trap vs. Pareto-dominant Strong Nash equilibrium**
([AndersonMooreNagarajaOzment2007], §25.2.2, p. 636; [KatzShapiro1985]): when network
externalities are nondecreasing, no single agent wants to move first
(`intrinsic i + netBenefit i 1 < adoptCost i`), and universal adoption is strictly profitable for
every agent (`adoptCost i < intrinsic i + netBenefit i |ι|`):
1. Zero adoption is a strict pure Nash equilibrium (the bootstrapping trap).
2. Universal adoption is a strict pure Nash equilibrium.
3. Universal adoption strictly Pareto-dominates zero adoption.
4. Universal adoption is a **Strong Nash equilibrium** (`G.toCostGame.IsStrongNash`), whereas
5. Zero adoption fails even `IsStrongEquilibrium` (the grand coalition strictly gains by adopting
   together). -/
theorem bootstrappingTrap_and_strongNash [Nonempty ι]
    (hMono : ∀ i, Monotone (G.netBenefit i))
    (hTrap : ∀ i, G.intrinsic i + G.netBenefit i 1 < G.adoptCost i)
    (hFull : ∀ i, G.adoptCost i < G.intrinsic i + G.netBenefit i (Fintype.card ι)) :
    G.toPayoffGame.IsStrictPureNash (fun _ => false) ∧
    G.toPayoffGame.IsStrictPureNash (fun _ => true) ∧
    (∀ i, G.toPayoffGame.payoff i (fun _ => false) < G.toPayoffGame.payoff i (fun _ => true)) ∧
    G.toCostGame.IsStrongNash (fun _ => true) ∧
    ¬ G.toCostGame.IsStrongEquilibrium (fun _ => false) := by
  have hFalse := G.isStrictPureNash_allFalse_iff.mpr hTrap
  have hTrue := G.isStrictPureNash_allTrue_iff.mpr hFull
  have hPareto : ∀ i, G.toPayoffGame.payoff i (fun _ => false) <
      G.toPayoffGame.payoff i (fun _ => true) := fun i => by
    simp only [toPayoffGame, Bool.false_eq_true, ↓reduceIte, adopterCount_allTrue]
    linarith [hFull i]
  have hStrong : G.toCostGame.IsStrongNash (fun _ => true) := by
    rintro A t ⟨_, i, _, hlt⟩
    simp only [toCostGame, PayoffGame.toCostGame_cost, neg_lt_neg_iff, toPayoffGame, ↓reduceIte,
      adopterCount_allTrue] at hlt
    cases hti : A.piecewise t (fun _ => true) i
    · simp only [hti, Bool.false_eq_true, ↓reduceIte] at hlt
      linarith [hFull i]
    · simp only [hti, ↓reduceIte] at hlt
      have hcard := hMono i (adopterCount_le_card (A.piecewise t (fun _ => true)))
      linarith
  have hNotStrong : ¬ G.toCostGame.IsStrongEquilibrium (fun _ => false) := by
    intro hSE
    refine hSE univ (fun _ => true) ⟨univ_nonempty, fun i _ => ?_⟩
    simp only [toCostGame, PayoffGame.toCostGame_cost, neg_lt_neg_iff, piecewise_univ]
    exact hPareto i
  exact ⟨hFalse, hTrue, hPareto, hStrong, hNotStrong⟩

private theorem bestResponseLow_indicator_eq_allTrue (hMono : ∀ i, Monotone (G.netBenefit i))
    {C : Finset ι}
    (hClub : ∀ i ∈ C, G.adoptCost i < G.intrinsic i + G.netBenefit i C.card)
    (hOut : ∀ j, j ∉ C → G.adoptCost j < G.intrinsic j + G.netBenefit j (C.card + 1)) :
    G.bestResponseLow hMono (fun i => decide (i ∈ C)) = fun _ => true := by
  funext i
  rw [bestResponseLow_apply, decide_eq_true_eq]
  by_cases hi : i ∈ C
  · rw [← adopterCount_eq_otherAdopters_add_one (by simp only [hi, decide_true]),
      adopterCount_indicator]
    exact hClub i hi
  · rw [← adopterCount_eq_otherAdopters (by simp only [hi, decide_false]),
      adopterCount_indicator]
    exact hOut i hi

/-- **Club / organizational critical-mass bootstrapping** ([AndersonMooreNagarajaOzment2007],
§25.2.2, p. 636; [OzmentSchechter2006]): if a nonempty coalition (organization/club) `C` reaches
critical mass (`adoptCost i < intrinsic i + netBenefit i C.card` for `i ∈ C`) and exceeds the
adoption threshold for outsiders (`adoptCost j < intrinsic j + netBenefit j (C.card + 1)` for
`j ∉ C`), then:
1. Joint adoption by `C` from zero adoption is a strictly beneficial coalitional deviation.
2. One synchronous best-response wave from `C` reaches universal adoption `fun _ => true`.
3. Universal adoption is a self-enforcing strict pure Nash equilibrium. -/
theorem club_bootstrapping_and_tipping (hMono : ∀ i, Monotone (G.netBenefit i))
    {C : Finset ι} (hC_ne : C.Nonempty)
    (hClub : ∀ i ∈ C, G.adoptCost i < G.intrinsic i + G.netBenefit i C.card)
    (hOut : ∀ j, j ∉ C → G.adoptCost j < G.intrinsic j + G.netBenefit j (C.card + 1)) :
    G.toCostGame.IsStrictlyBeneficialDeviation (fun _ => false) C (fun _ => true) ∧
    G.bestResponseLow hMono (fun i => decide (i ∈ C)) = (fun _ => true) ∧
    G.toPayoffGame.IsStrictPureNash (fun _ => true) := by
  have hseed_piecewise : C.piecewise (fun _ : ι => true) (fun _ => false) =
      fun i => decide (i ∈ C) := by
    ext i
    by_cases hi : i ∈ C <;> simp [Finset.piecewise, hi]
  have hDev : G.toCostGame.IsStrictlyBeneficialDeviation (fun _ => false) C (fun _ => true) := by
    refine ⟨hC_ne, fun i hi => ?_⟩
    simp only [toCostGame, PayoffGame.toCostGame_cost, neg_lt_neg_iff, hseed_piecewise,
      toPayoffGame, Bool.false_eq_true, ↓reduceIte, hi, decide_true, adopterCount_indicator]
    linarith [hClub i hi]
  have hWave := G.bestResponseLow_indicator_eq_allTrue hMono hClub hOut
  have hTrue : G.toPayoffGame.IsStrictPureNash (fun _ => true) := by
    rw [G.isStrictPureNash_allTrue_iff]
    intro i
    by_cases hi : i ∈ C
    · linarith [hClub i hi, hMono i (card_le_univ C)]
    · linarith [hOut i hi, hMono i (card_add_one_le_of_notMem hi)]
  exact ⟨hDev, hWave, hTrue⟩

/-- **Intraorganizational-benefit bootstrapping (SSH, IPsec, fax machines)**
([AndersonMooreNagarajaOzment2007], §25.2.2, p. 636): if an initial set of adopters `C` has
sufficient intraorganizational benefit to adopt even unilaterally
(`adoptCost i < intrinsic i + netBenefit i 1` for `i ∈ C`), and `C` exceeds the global critical
mass for outsiders (`adoptCost j < intrinsic j + netBenefit j (C.card + 1)` for `j ∉ C`), then:
1. Two synchronous best-response waves from `fun _ => false` reach universal adoption
   `fun _ => true`.
2. `fun _ => true` is the **unique** pure Nash equilibrium of `G.toPayoffGame`. -/
theorem intraorg_bootstrapping_unique_equilibrium (hMono : ∀ i, Monotone (G.netBenefit i))
    {C : Finset ι}
    (hIntra : ∀ i ∈ C, G.adoptCost i < G.intrinsic i + G.netBenefit i 1)
    (hOut : ∀ j, j ∉ C → G.adoptCost j < G.intrinsic j + G.netBenefit j (C.card + 1)) :
    (G.bestResponseLow hMono)^[2] (fun _ => false) = (fun _ => true) ∧
    G.toPayoffGame.IsStrictPureNash (fun _ => true) ∧
    (∀ s, G.toPayoffGame.IsPureNash s → s = fun _ => true) := by
  have hWave1 : (fun i => decide (i ∈ C)) ≤ G.bestResponseLow hMono (fun _ => false) := by
    intro i
    dsimp only
    by_cases hi : i ∈ C
    · have h0 : otherAdopters i (fun _ => false) = 0 := by simp [otherAdopters]
      rw [bestResponseLow_apply, h0, zero_add, decide_eq_true hi, decide_eq_true (hIntra i hi)]
    · simp only [hi, decide_false, Bool.false_le]
  have hWave2_seed : G.bestResponseLow hMono (fun i => decide (i ∈ C)) = fun _ => true :=
    G.bestResponseLow_indicator_eq_allTrue hMono
      (fun i hi => by linarith [hIntra i hi, hMono i (card_pos.mpr ⟨i, hi⟩)]) hOut
  have hWave2 : (G.bestResponseLow hMono)^[2] (fun _ => false) = fun _ => true := by
    have hge : (fun _ : ι => true) ≤
        G.bestResponseLow hMono (G.bestResponseLow hMono (fun _ => false)) := by
      rw [← hWave2_seed]
      exact (G.bestResponseLow hMono).monotone hWave1
    exact le_antisymm (fun _ => Bool.le_true _) hge
  have hiter_le_lfp : ∀ k,
      (G.bestResponseLow hMono)^[k] (fun _ => false) ≤
        OrderHom.lfp (G.bestResponseLow hMono) := by
    intro k
    induction k with
    | zero => exact fun _ => Bool.false_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ((G.bestResponseLow hMono).monotone ih).trans
        (OrderHom.map_lfp (G.bestResponseLow hMono)).le
  have hlfp_top : OrderHom.lfp (G.bestResponseLow hMono) = fun _ => true :=
    le_antisymm (fun _ => Bool.le_true _) (hWave2 ▸ hiter_le_lfp 2)
  have hTrue : G.toPayoffGame.IsStrictPureNash (fun _ => true) := by
    rw [G.isStrictPureNash_allTrue_iff]
    intro i
    by_cases hi : i ∈ C
    · linarith [hIntra i hi, hMono i (Fintype.card_pos_iff.mpr ⟨i⟩)]
    · linarith [hOut i hi, hMono i (card_add_one_le_of_notMem hi)]
  have hUnique : ∀ s, G.toPayoffGame.IsPureNash s → s = fun _ => true := fun s hs =>
    le_antisymm (fun _ => Bool.le_true _) (hlfp_top ▸ G.lfp_le_of_isPureNash hMono hs)
  exact ⟨hWave2, hTrue, hUnique⟩

end ProtocolAdoptionSpec

/-- **Extreme-only pure Nash classification for symmetric protocol adoption games**
([AndersonMooreNagarajaOzment2007], §25.2.2, p. 636; [KatzShapiro1985]): when all agents share
`(r, c, v)` and the network externality `v` is strictly increasing, no partial-adoption profile is
a pure Nash equilibrium — every pure Nash equilibrium is either universal adoption or zero
adoption. -/
theorem eq_const_of_isPureNash_symmetricAdoptionSpec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r c : ℝ} {v : ℕ → ℝ} (hv : StrictMono v) {s : ι → Bool}
    (hs : (symmetricAdoptionSpec ι r c v).toPayoffGame.IsPureNash s) :
    (∀ i, s i = true) ∨ (∀ i, s i = false) := by
  by_contra! hmix
  obtain ⟨⟨iF, hiF_ne⟩, ⟨iT, hiT_ne⟩⟩ := hmix
  have hiF : s iF = false := Bool.eq_false_iff.mpr hiF_ne
  have hiT : s iT = true := Bool.eq_true_of_not_eq_false hiT_ne
  have hN := ((symmetricAdoptionSpec ι r c v).isPureNash_toPayoffGame_iff s).mp hs
  have hT := (hN iT).1 hiT
  have hF := (hN iF).2 hiF
  simp only [symmetricAdoptionSpec] at hT hF
  have hlt : v (ProtocolAdoptionSpec.adopterCount s) <
      v (ProtocolAdoptionSpec.adopterCount s + 1) := hv (Nat.lt_succ_self _)
  linarith

end Cslib.GameTheory
