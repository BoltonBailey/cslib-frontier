/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Sunflowers.LocalFilter
public import CslibFrontier.Foundations.Combinatorics.Sunflowers.PlanarPlacement
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.TangentFlat
import CslibFrontier.Foundations.Geometry.PlanarMeanWidth
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.RelativePatch
import CslibFrontier.Foundations.Combinatorics.Sunflowers.BroadcastCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral comparison and exponential sunflower bounds

This module formalizes the spectral comparison and conditional exponential sunflower bound of
[OpenAI, *An Exponential Bound for Sunflowers*][OpenAI2026Sunflowers], combining the rainbow
transfer (`WordTransfer`), local tensor filters (`LocalFilter`), alphabet-uniform equality filters
(`BroadcastCorrection`), and planar mean-width configuration (`PlanarPlacement`) on top of
`Cslib.PartyTensor.SpectralSpace`, `Cslib.PartyTensor.AdditiveSpectralPoint`,
`Cslib.Geometry.planarMeanWidth`, and `Cslib.ContainsSunflower`.

## Main definitions

* `Cslib.Combinatorics.Sunflowers.groupFiber`, `Compatible`, `groupTensor`: groupwise-constant
  indicator tensors on site partitions.
* `Cslib.Combinatorics.Sunflowers.Device`, `Device.out`, `Device.cost`, `Device.parallel`,
  `Device.unit`, `Device.pre`: controlled tensor devices and their parallel composition.
* `Cslib.Combinatorics.Sunflowers.UniformRule`: alphabet-uniform implication-test devices.
* `Cslib.Combinatorics.Sunflowers.PlanarMeanWidthSpace`: a complex `PartyTensor.SpectralSpace` on
  `ℝ²` whose diagonal rate equals `Cslib.Geometry.planarMeanWidth` on nonempty finite sets.

## Main results

* `Cslib.Combinatorics.Sunflowers.parallel_tests`, `diagonal_le_filtered`,
  `diagonal_price_bound`, `wordComparison`: unconditional spectral comparison bounds for `WordFree`
  families from two-anchor test devices.
* `Cslib.Combinatorics.Sunflowers.exists_rule_device`: unconditional construction of
  alphabet-uniform rule devices from `RuleSites.Works`.
* `Cslib.Combinatorics.Sunflowers.exists_planar_point`,
  `exists_priced_placement_of_planarMeanWidthSpace`, `exists_devices_of_planarMeanWidthSpace`:
  extracting a calibrated additive spectral point from a `PlanarMeanWidthSpace`.
* `Cslib.Combinatorics.Sunflowers.wordFree_card_le_pow_of_planarMeanWidthSpace`,
  `containsSunflower_exponential_of_planarMeanWidthSpace`: conditional exponential bounds for
  `WordFree` families and `Cslib.ContainsSunflower` given a `PlanarMeanWidthSpace`. Constructing
  `PlanarMeanWidthSpace` ([OpenAI2026EuclideanSpectrum], Theorems 1.1–1.2) remains open in
  `CslibFrontier` under #8623.

## References

* [OpenAI, *An Exponential Bound for Sunflowers*][OpenAI2026Sunflowers], source revision
  `d8a83e95f2784780115951f4e26343f0de305676` (`OAI.Combinatorics.Sunflower.{Comparison,
  RuleDevices,Placement.Rules,PlanarInput,FixedBase}`)
* [OpenAI, *Euclidean spectrum*][OpenAI2026EuclideanSpectrum], Theorems 1.1–1.2
-/

public section

namespace Cslib.Combinatorics.Sunflowers

open Finset Cslib.PartyTensor
open scoped BigOperators

section Comparison

/-- The sites assigned to group `j`. -/
@[expose] def groupFiber {S G : Type*} [Fintype S] [DecidableEq G]
    (group : S → G) (j : G) : Finset S :=
  Finset.univ.filter fun s => group s = j

/-- Membership in `groupFiber group j`. -/
@[simp, scoped grind =] theorem mem_groupFiber {S G : Type*} [Fintype S] [DecidableEq G]
    {group : S → G} {j : G} {s : S} : s ∈ groupFiber group j ↔ group s = j := by
  simp [groupFiber]

/-- Every fiber of a surjective group assignment is nonempty. -/
theorem groupFiber_nonempty {S G : Type*} [Fintype S] [DecidableEq G] {group : S → G}
    (h : Function.Surjective group) (j : G) : (groupFiber group j).Nonempty := by
  obtain ⟨s, hs⟩ := h j
  exact ⟨s, mem_groupFiber.mpr hs⟩

variable {S G : Type}

/-- Coefficient predicate asserting that symbols agree within each selected group in `J`. -/
@[expose] def Compatible {S G : Type*} (group : S → G) (J : Finset G) {L : Type*}
    (x : S → L) : Prop :=
  ∀ s t, group s ∈ J → group s = group t → x s = x t

/-- Indicator tensor of `Compatible` labelings on the selected groups `J`. -/
@[expose] noncomputable def groupTensor (group : S → G) (J : Finset G)
    (L : Type) [Fintype L] [DecidableEq L] : PartyTensor ℂ S where
  Index _ := L
  entry x := open Classical in if Compatible group J x then 1 else 0

/-- Every `groupTensor` over a nonempty alphabet has a nonzero entry. -/
theorem groupTensor_exists_ne_zero (group : S → G) (J : Finset G)
    (L : Type) [Fintype L] [DecidableEq L] [Nonempty L] :
    ∃ x, (groupTensor group J L).entry x ≠ 0 := by
  classical
  let l : L := Classical.arbitrary L
  refine ⟨fun _ => l, ?_⟩
  change (open Classical in if Compatible group J (fun _ => l) then (1 : ℂ) else 0) ≠ 0
  have hc : Compatible group J (fun _ => l) := fun _ _ _ _ => rfl
  rw [ite_eq_left hc]
  exact one_ne_zero

/-- Adding one group `j` restricts from the product with the partial diagonal on `groupFiber`. -/
theorem groupTensor_insert_le_mul [Fintype S] [DecidableEq S] [DecidableEq G]
    (group : S → G) (hsur : Function.Surjective group) (j : G) (J : Finset G)
    (L : Type) [Fintype L] [DecidableEq L] :
    groupTensor group (insert j J) L ≤
      groupTensor group J L * maskDiagonal (groupFiber group j) L := by
  classical
  obtain ⟨s₀, hs₀⟩ := groupFiber_nonempty hsur j
  refine le_of_entry_eq (s := groupTensor group (insert j J) L)
    (t := groupTensor group J L * maskDiagonal (groupFiber group j) L)
    (fun _ (x : L) => (x, fun _ => x)) fun (x : S → L) => ?_
  refine Eq.trans ?_ (mul_entry (groupTensor group J L)
    (maskDiagonal (groupFiber group j) L) (fun s => (x s, fun _ => x s))).symm
  have hmask := maskDiagonal_entry_at hs₀ (fun (s : S) (_ : s ∈ groupFiber group j) => x s)
  rw [hmask]
  have hh : Compatible group (insert j J) x ↔
      Compatible group J x ∧ ∀ s, s ∈ groupFiber group j → x s = x s₀ := by
    constructor
    · intro H
      exact ⟨fun s t hs hst => H s t (Finset.mem_insert_of_mem hs) hst,
        fun s hs => H s s₀ (by simp [mem_groupFiber.mp hs])
          ((mem_groupFiber.mp hs).trans (mem_groupFiber.mp hs₀).symm)⟩
    · rintro ⟨H, Hj⟩ s t hs hst
      rcases Finset.mem_insert.mp hs with he | he
      · exact (Hj s (mem_groupFiber.mpr he)).trans
          (Hj t (mem_groupFiber.mpr (hst.symm.trans he))).symm
      · exact H s t he hst
  change (open Classical in if Compatible group (insert j J) x then (1 : ℂ) else 0) =
    (open Classical in if Compatible group J x then (1 : ℂ) else 0) * _
  by_cases h1 : Compatible group J x <;>
    by_cases h2 : ∀ s (hs : s ∈ groupFiber group j), x s = x s₀
  · have h3 : Compatible group (insert j J) x := hh.mpr ⟨h1, h2⟩
    rw [ite_eq_left h3, ite_eq_left h1, ite_eq_left h2, mul_one]
  · have h3 : ¬ Compatible group (insert j J) x := fun H => h2 (hh.mp H).2
    rw [ite_eq_right h3, ite_eq_left h1, ite_eq_right h2, mul_zero]
  · have h3 : ¬ Compatible group (insert j J) x := fun H => h1 (hh.mp H).1
    rw [ite_eq_right h3, ite_eq_right h1, zero_mul]
  · have h3 : ¬ Compatible group (insert j J) x := fun H => h1 (hh.mp H).1
    rw [ite_eq_right h3, ite_eq_right h1, zero_mul]

/-- The log-price of `groupTensor` is at most the sum of its group fiber diagonal log-prices. -/
theorem groupTensor_logPrice_le [Fintype S] [DecidableEq S] [Nonempty S] [DecidableEq G]
    (φ : AdditiveSpectralPoint ℂ S) (group : S → G) (hsur : Function.Surjective group)
    (J : Finset G) (L : Type) [Fintype L] [DecidableEq L] [Nonempty L] :
    logPrice φ (groupTensor group J L) ≤
      ∑ j ∈ J, logPrice φ (maskDiagonal (groupFiber group j) L) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have hle : groupTensor group ∅ L ≤ 1 := by
      refine le_of_entry_eq (s := groupTensor group ∅ L) (t := 1) (fun _ _ => ())
        fun (x : S → L) => ?_
      change (open Classical in if Compatible group ∅ x then (1 : ℂ) else 0) = 1
      exact ite_eq_left fun _ _ h => (Finset.notMem_empty _ h).elim
    simpa [logPrice_one] using logPrice_mono φ (groupTensor_exists_ne_zero group ∅ L) hle
  | @insert j J hj ih =>
    have h := logPrice_mono φ (groupTensor_exists_ne_zero group (insert j J) L)
      (groupTensor_insert_le_mul group hsur j J L)
    rw [logPrice_mul φ (groupTensor_exists_ne_zero group J L)
      (maskDiagonal_exists_ne_zero (groupFiber_nonempty hsur j) L)] at h
    rw [Finset.sum_insert hj, add_comm]
    exact h.trans (add_le_add_left ih _)

-- mono-type: PartyTensor ℂ S fixes the party type S to Type 0
/-- A controlled tensor device: nonzero input and return tensors `R, Q` with sitewise control
matrices `M` mapping `R` to `Q`. -/
structure Device (S : Type) (C : Type*) where
  /-- Input resource tensor. -/
  R : PartyTensor ℂ S
  /-- Target return tensor. -/
  Q : PartyTensor ℂ S
  /-- Non-vanishing witness for `R`. -/
  R_ne : ∃ x, R.entry x ≠ 0
  /-- Non-vanishing witness for `Q`. -/
  Q_ne : ∃ x, Q.entry x ≠ 0
  /-- Control-indexed sitewise local matrices from `R` to `Q`. -/
  M : ControlMap (fun _ : S => C) R.Index Q.Index

namespace Device

variable {C : Type*}

/-- The output tensor array produced by `D` under classical controls `c`. -/
@[expose] def out [Fintype S] [DecidableEq S] (D : Device S C) (c : S → C) :
    (∀ s, D.Q.Index s) → ℂ :=
  D.M.eval c D.R.entry

/-- The log-price cost `logPrice φ D.R - logPrice φ D.Q` of a device at `φ`. -/
@[expose] noncomputable def cost [Fintype S] [DecidableEq S] [Nonempty S]
    (φ : AdditiveSpectralPoint ℂ S) (D : Device S C) : ℝ :=
  logPrice φ D.R - logPrice φ D.Q

-- mono-type: PartyTensor ℂ S fixes the party type S to Type 0
/-- Parallel tensor product of two devices sharing the same control alphabet. -/
@[expose] def parallel (D E : Device S C) : Device S C where
  R := D.R * E.R
  Q := D.Q * E.Q
  R_ne := mul_exists_ne_zero D.R_ne E.R_ne
  Q_ne := mul_exists_ne_zero D.Q_ne E.Q_ne
  M := D.M.prodMap E.M

/-- Output array of a parallel composition multiplies the outputs of the factors. -/
theorem out_parallel [Fintype S] [DecidableEq S] (D E : Device S C) (c : S → C)
    (b : ∀ s, (D.parallel E).Q.Index s) :
    (D.parallel E).out c b = D.out c (fun s => (b s).1) * E.out c (fun s => (b s).2) :=
  ControlMap.eval_prodMap D.M E.M c D.R.entry E.R.entry b

/-- Device cost is additive under parallel composition. -/
@[simp, scoped grind =] theorem cost_parallel [Fintype S] [DecidableEq S] [Nonempty S]
    (φ : AdditiveSpectralPoint ℂ S) (D E : Device S C) :
    (D.parallel E).cost φ = D.cost φ + E.cost φ := by
  unfold cost parallel
  rw [logPrice_mul φ D.R_ne E.R_ne, logPrice_mul φ D.Q_ne E.Q_ne]
  ring

-- mono-type: PartyTensor ℂ S fixes the party type S to Type 0
/-- The trivial unit device with cost `0` and constant output `1`. -/
@[expose] def unit (S : Type) (C : Type*) : Device S C where
  R := 1
  Q := 1
  R_ne := ⟨fun _ => (), one_ne_zero⟩
  Q_ne := ⟨fun _ => (), one_ne_zero⟩
  M := ControlMap.idMap

/-- The unit device preserves `1` on every control. -/
@[simp, scoped grind =] theorem out_unit [Fintype S] [DecidableEq S] (c : S → C) :
    (Device.unit S C).out c = (1 : PartyTensor ℂ S).entry := by
  funext b
  exact ControlMap.eval_idMap c (1 : PartyTensor ℂ S).entry b

/-- The unit device has cost `0`. -/
@[simp, scoped grind =] theorem cost_unit [Fintype S] [DecidableEq S] [Nonempty S]
    (φ : AdditiveSpectralPoint ℂ S) : (Device.unit S C).cost φ = 0 := by
  simp [cost, Device.unit]

-- mono-type: PartyTensor ℂ S fixes the party type S to Type 0
/-- Precompose the sitewise control alphabet of a device with `f : B → C`. -/
@[expose] def pre {B : Type*} (D : Device S C) (f : B → C) : Device S B where
  R := D.R
  Q := D.Q
  R_ne := D.R_ne
  Q_ne := D.Q_ne
  M := D.M.pre fun _ => f

/-- Precomposing controls evaluates the original device at `f ∘ c`. -/
@[simp, scoped grind =] theorem out_pre [Fintype S] [DecidableEq S] {B : Type*}
    (D : Device S C) (f : B → C) (c : S → B) :
    (D.pre f).out c = D.out (f ∘ c) := rfl

/-- Precomposing controls leaves the device cost unchanged. -/
@[simp, scoped grind =] theorem cost_pre [Fintype S] [DecidableEq S] [Nonempty S] {B : Type*}
    (φ : AdditiveSpectralPoint ℂ S) (D : Device S C) (f : B → C) :
    (D.pre f).cost φ = D.cost φ := rfl

end Device

/-- Parallel execution of a finite family of test devices preserves the return tensor on all good
controls and annihilates any control that fails at least one test. -/
theorem parallel_tests [Fintype S] [DecidableEq S] [Nonempty S] {C : Type*} {J : Type*}
    (φ : AdditiveSpectralPoint ℂ S) (ids : Finset J)
    (D : J → Device S C) (good : (S → C) → Prop) (bad : J → (S → C) → Prop)
    (hgood : ∀ j ∈ ids, ∀ c, good c → (D j).out c = (D j).Q.entry)
    (hbad : ∀ j ∈ ids, ∀ c, bad j c → (D j).out c = 0) :
    ∃ T : Device S C, T.cost φ = ∑ j ∈ ids, (D j).cost φ ∧
      (∀ c, good c → T.out c = T.Q.entry) ∧
      ∀ j ∈ ids, ∀ c, bad j c → T.out c = 0 := by
  classical
  induction ids using Finset.induction_on with
  | empty =>
    exact ⟨Device.unit S C, by simp, fun c _ => Device.out_unit c, by simp⟩
  | @insert j ids hj ih =>
    obtain ⟨T, hcost, hpres, hkill⟩ := ih
      (fun k hk => hgood k (Finset.mem_insert_of_mem hk))
      (fun k hk => hbad k (Finset.mem_insert_of_mem hk))
    refine ⟨(D j).parallel T, by rw [Device.cost_parallel, hcost, Finset.sum_insert hj], ?_, ?_⟩
    · intro c hc
      funext b
      rw [Device.out_parallel (D j) T c b, hgood j (Finset.mem_insert_self ..) c hc, hpres c hc]
      rfl
    · intro k hk c hc
      funext b
      rw [Device.out_parallel (D j) T c b]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hbad k (Finset.mem_insert_self ..) c hc]
        simp
      · rw [hkill k hk c hc]
        simp

/-- Retaining the group-compatible word indices while running a filter device yields an ordinary
tensor restriction from `groupTensor * D.R` to `unit ℂ S n * D.Q`. -/
theorem diagonal_le_filtered [Fintype S] [DecidableEq S] [Fintype G]
    (group : S → G) {n : ℕ} (D : Device S (Fin n))
    (hpres : ∀ c, IsConstant c → D.out c = D.Q.entry)
    (hkill : ∀ c, Compatible group Finset.univ c → ¬ IsConstant c → D.out c = 0) :
    PartyTensor.unit ℂ S n * D.Q ≤ groupTensor group Finset.univ (Fin n) * D.R := by
  classical
  let N : ControlMap (fun _ : S => Unit × Fin n) D.R.Index D.Q.Index := fun s p => D.M s p.2
  refine ControlMap.le_of_eval (ControlMap.retainMap N) (fun _ => ())
    fun (y : ∀ s, Fin n × D.Q.Index s) => ?_
  let c : S → Fin n := fun s => (y s).1
  let b : ∀ s, D.Q.Index s := fun s => (y s).2
  refine (ControlMap.eval_retainMap N (fun _ => ())
    (groupTensor group Finset.univ (Fin n) * D.R).entry y).trans ?_
  have hpull : N.eval (fun s => ((), c s))
      (fun a => (groupTensor group Finset.univ (Fin n) * D.R).entry fun s => (c s, a s)) b =
      (groupTensor group Finset.univ (Fin n)).entry c * D.out c b := by
    change (∑ a, (∏ s, D.M s (c s) (b s) (a s)) *
      ((groupTensor group Finset.univ (Fin n)).entry c * D.R.entry a)) = _
    change _ = _ * (∑ a, (∏ s, D.M s (c s) (b s) (a s)) * D.R.entry a)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  refine hpull.trans ((?_ : _ = (PartyTensor.unit ℂ S n).entry c * D.Q.entry b).trans
    (mul_entry (PartyTensor.unit ℂ S n) D.Q y).symm)
  change (open Classical in if Compatible group Finset.univ c then (1 : ℂ) else 0) * D.out c b = _
  by_cases he : IsConstant c
  · have hm : Compatible group Finset.univ c := fun s t _ _ => he s t
    rw [ite_eq_left hm, one_mul, unit_entry_of he, one_mul, hpres c he]
  · rw [unit_entry_of_not he, zero_mul]
    by_cases hm : Compatible group Finset.univ c
    · rw [ite_eq_left hm, one_mul, hkill c hm he]
      rfl
    · rw [ite_eq_right hm, zero_mul]

/-- Spectral monotonicity applied to `diagonal_le_filtered`, yielding the fundamental log-price
comparison inequality for a filtered device. -/
theorem diagonal_price_bound [Fintype S] [DecidableEq S] [Nonempty S] [Fintype G] [DecidableEq G]
    (φ : AdditiveSpectralPoint ℂ S) (group : S → G) (hsur : Function.Surjective group)
    {n : ℕ} (hn : 0 < n) (D : Device S (Fin n))
    (hpres : ∀ c, IsConstant c → D.out c = D.Q.entry)
    (hkill : ∀ c, Compatible group Finset.univ c → ¬ IsConstant c → D.out c = 0) :
    (1 - ∑ j, maskDiagonalPrice φ (groupFiber group j)) * Real.logb 2 n ≤ D.cost φ := by
  have hdne : ∃ x, (PartyTensor.unit ℂ S n).entry x ≠ 0 := by
    refine ⟨fun _ => ⟨0, hn⟩, ?_⟩
    rw [unit_entry_of fun _ _ => rfl]
    exact one_ne_zero
  have h := logPrice_mono φ (mul_exists_ne_zero hdne D.Q_ne)
    (diagonal_le_filtered group D hpres hkill)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [logPrice_mul φ hdne D.Q_ne, logPrice_mul φ (groupTensor_exists_ne_zero ..) D.R_ne,
    logPrice_unit φ n] at h
  have hm := groupTensor_logPrice_le φ group hsur Finset.univ (Fin n)
  have hprice (j : G) : logPrice φ (maskDiagonal (groupFiber group j) (Fin n)) =
      maskDiagonalPrice φ (groupFiber group j) * Real.logb 2 n := by
    simpa [Fintype.card_fin] using
      logPrice_maskDiagonal φ (groupFiber_nonempty hsur j) (Fin n)
  simp_rw [hprice] at hm
  rw [← Finset.sum_mul] at hm
  unfold Device.cost
  linarith

/-- Two-anchor comparison bound: if every anchor rule admits a controlled test device of cost at
most `cost q`, then every nonempty `WordFree r` family `W` of length-`k` words satisfies
`(1 - ∑ j, maskDiagonalPrice φ (groupFiber group j)) * log₂ |W| ≤ k * ∑ q, cost q`. -/
theorem wordComparison [Fintype S] [DecidableEq S] [Nonempty S] {r k : ℕ} {α : Type*}
    (φ : AdditiveSpectralPoint ℂ S) (group : S → Fin r) (hsur : Function.Surjective group)
    (A B : Fin r) (W : Finset (Fin k → α))
    (hW : W.Nonempty) (hfree : WordFree r W) (cost : Rule (Fin r) → ℝ)
    (tests : ∀ q ∈ anchorRules A B, ∃ D : Device S α, D.cost φ ≤ cost q ∧
      (∀ x, D.out (fun _ => x) = D.Q.entry) ∧
      ∀ f : Fin r → α, ¬ q.Holds f → D.out (f ∘ group) = 0) :
    (1 - ∑ j, maskDiagonalPrice φ (groupFiber group j)) * Real.logb 2 W.card ≤
      (k : ℝ) * ∑ q ∈ anchorRules A B, cost q := by
  classical
  let Q := ↥(anchorRules A B)
  let L := Fin W.card
  have hcard : 0 < W.card := Finset.card_pos.mpr hW
  let e : L ≃ W := W.equivFin.symm
  let word (i : L) : Fin k → α := (e i).val
  have inj : Function.Injective word := Subtype.val_injective.comp e.injective
  have hw (i : L) : word i ∈ W := (e i).property
  choose D hcost hpres hkill using fun q : Q => tests q.val q.property
  let test (z : Fin k × Q) : Device S L := (D z.2).pre fun a => word a z.1
  let bad (z : Fin k × Q) (c : S → L) := ∃ v : Fin r → L,
    c = v ∘ group ∧ ¬ z.2.val.Holds fun i => word (v i) z.1
  have hg (z : Fin k × Q) (c : S → L) (hc : IsConstant c) :
      (test z).out c = (test z).Q.entry := by
    let s₀ : S := Classical.arbitrary S
    have he : (fun s => word (c s) z.1) = fun _ => word (c s₀) z.1 :=
      funext fun s => congrArg (fun x => word x z.1) (hc s s₀)
    change (D z.2).out (fun s => word (c s) z.1) = (D z.2).Q.entry
    rw [he, hpres]
  have hb (z : Fin k × Q) (c : S → L) (hc : bad z c) : (test z).out c = 0 := by
    obtain ⟨v, rfl, hv⟩ := hc
    exact hkill z.2 (fun i => word (v i) z.1) hv
  obtain ⟨T, hprice, hpass, hfail⟩ := parallel_tests φ Finset.univ test IsConstant bad
    (fun z _ => hg z) (fun z _ => hb z)
  have hd (c : S → L) (hm : Compatible group Finset.univ c) (hc : ¬ IsConstant c) :
      T.out c = 0 := by
    choose rep hrep using hsur
    let v : Fin r → L := c ∘ rep
    have he : c = v ∘ group := funext fun s =>
      hm s (rep (group s)) (Finset.mem_univ _) (hrep _).symm
    have hnc : ¬ IsConstant fun i => word (v i) := by
      intro hconstant
      apply hc
      intro s t
      rw [congrFun he s, congrFun he t]
      exact inj (hconstant (group s) (group t))
    obtain ⟨i, q, hq, hqv⟩ := exists_violated_anchorRule hfree (A := A) (B := B)
      (fun g => word (v g)) (fun g => hw (v g)) hnc
    exact hfail (i, ⟨q, hq⟩) (Finset.mem_univ _) c ⟨v, he, hqv⟩
  have hdiag := diagonal_price_bound φ group hsur hcard T hpass hd
  rw [hprice] at hdiag
  have hcst : ∑ z : Fin k × Q, (test z).cost φ ≤ (k : ℝ) * ∑ q ∈ anchorRules A B, cost q := by
    calc
      _ ≤ ∑ z : Fin k × Q, cost z.2.val := Finset.sum_le_sum fun z _ => hcost z.2
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [Q, Finset.sum_attach]
  exact hdiag.trans hcst

end Comparison

noncomputable section RuleDevices

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

private theorem copyFilter (φ : AdditiveSpectralPoint ℂ S)
    (P : Finset S) (s : S) (hP : P.Nonempty)
    (hw : maskDiagonalPrice φ (insert s P) = maskDiagonalPrice φ P) :
    ∃ B : ℝ, ∀ m : ℕ, ∃ R Q : PartyTensor ℂ S,
      (∃ x, R.entry x ≠ 0) ∧ (∃ x, Q.entry x ≠ 0) ∧ logPrice φ R - logPrice φ Q ≤ B ∧
      EqualityMaps P {s} (Fin m) R Q := by
  obtain ⟨t, ht⟩ := hP
  refine ⟨maskDiagonalPrice φ P, fun m =>
    ⟨copyInput P s m, copyReturned P m,
      maskDiagonal_exists_ne_zero (Finset.insert_nonempty ..) _,
      maskDiagonal_exists_ne_zero ⟨t, ht⟩ _,
      (copy_cost_eq φ ⟨t, ht⟩ hw m).le, ?_⟩⟩
  refine ⟨(copyMatrix P s t m).pre fun _ => Fin.castSucc, fun x y c hL hT o => ?_⟩
  have hc : c s = y := hT s (Finset.mem_singleton_self s)
  have h := eval_copyMatrix (z := s) ht (fun j => (c j).castSucc) x.castSucc
    (fun j hj => congrArg Fin.castSucc (hL j hj)) o
  refine h.trans ?_
  by_cases he : x = y <;> simp [hc, he]

/-- Uniform alphabet-independent price and specification for a single anchor-rule test device. -/
@[expose] def UniformRule {n : ℕ} (φ : AdditiveSpectralPoint ℂ (PlacementSite n))
    (q : Rule (Fin (n + 2))) : Prop :=
  ∃ B : ℝ, ∀ m : ℕ, ∃ D : Device (PlacementSite n) (Fin m), D.cost φ ≤ B ∧
    (∀ u, D.out (fun _ => u) = D.Q.entry) ∧
    ∀ f : Fin (n + 2) → Fin m, ¬ q.Holds f → D.out (f ∘ siteGroup) = 0

/-- Every anchor rule backed by a working `RuleSites` configuration admits alphabet-uniform
test devices. -/
theorem exists_rule_device {n : ℕ} (φ : AdditiveSpectralPoint ℂ (PlacementSite n))
    {q : Rule (Fin (n + 2))} (hq : q ∈ anchorRules 0 1) (d : RuleSites q)
    (hw : d.Works (maskDiagonalPrice φ)) : UniformRule φ q := by
  classical
  have hP := d.hL.mono (Finset.subset_union_left (s₂ := d.R))
  have hd := (mem_anchorRules.mp hq).distinct Fin.zero_ne_one
  have hex : ∃ B : ℝ, ∀ m : ℕ, ∃ R Q : PartyTensor ℂ (PlacementSite n),
      (∃ x, R.entry x ≠ 0) ∧ (∃ x, Q.entry x ≠ 0) ∧ logPrice φ R - logPrice φ Q ≤ B ∧
      EqualityMaps (d.L ∪ d.R) d.T (Fin m) R Q := by
    rcases hw with hgap | ⟨s, hT, he⟩
    · exact exists_equality_filter φ _ _ (d.disjoint hd.2.1 hd.2.2) hgap
    · rw [hT]
      exact copyFilter φ _ _ hP he
  obtain ⟨B, hB⟩ := hex
  refine ⟨B, fun m => ?_⟩
  obtain ⟨R, Q, hR, hQ, hcost, M, hM⟩ := hB m
  let D : Device (PlacementSite n) (Fin m) := ⟨R, Q, hR, hQ, M⟩
  refine ⟨D, hcost, ?_, ?_⟩
  · intro u
    funext o
    exact (hM u u (fun _ => u) (fun _ _ => rfl) (fun _ _ => rfl) o).trans (by simp [D])
  · intro f hv
    obtain ⟨he, hne⟩ := (q.not_holds_iff f).mp hv
    funext o
    exact (hM _ _ (f ∘ siteGroup) (d.antecedent_const f he) (d.target_const f) o).trans
      (by simp [hne])

end RuleDevices

noncomputable section PlanarSpectralBound

/-- A complex `PartyTensor.SpectralSpace` on the Euclidean plane `ℝ²` whose diagonal rate agrees
with `Cslib.Geometry.planarMeanWidth` on every nonempty finite point set.

Constructing such a space ([OpenAI2026EuclideanSpectrum], Theorems 1.1–1.2) remains open in
`CslibFrontier` under #8623; results below that rely on it take `PlanarMeanWidthSpace` explicitly
as an argument. -/
structure PlanarMeanWidthSpace [DecidableEq Plane] where
  /-- The underlying complex spectral space on `ℝ²`. -/
  space : PartyTensor.SpectralSpace ℂ Plane
  /-- Agreement of the spectral diagonal rate with `Cslib.Geometry.planarMeanWidth`. -/
  delta_eq_planarMeanWidth :
    ∀ S : Finset Plane, S.Nonempty → space.delta S = Geometry.planarMeanWidth S

/-- A complex spectral plane with jointly convex tensor prices supplies the planar
widths used by the sunflower argument. Existence of the plane remains open in #21915. -/
def PlanarMeanWidthSpace.ofAffineConvexPrice [DecidableEq Plane] (S : SpectralSpace ℂ Plane)
    (hc : S.HasAffineConvexPriceOn id Set.univ) : PlanarMeanWidthSpace where
  space := S
  delta_eq_planarMeanWidth V _ := by
    rw [Geometry.planarMeanWidth_eq_meanWidth]
    simpa using S.delta_eq_meanWidth_of_affineConvexPrice convex_univ
      id (fun _ _ _ _ => rfl) hc (Set.subset_univ (V : Set Plane))

/-- Given a `PlanarMeanWidthSpace` and a finite planar embedding of positive mean width, there is a
single complex additive spectral point whose diagonal prices are the normalized planar mean widths.
This conditional step relies on `PlanarMeanWidthSpace`, whose construction remains open under
#8623. -/
theorem exists_planar_point [DecidableEq Plane] (P : PlanarMeanWidthSpace)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (x : I ↪ Plane) (hpos : 0 < Geometry.planarMeanWidth (Finset.univ.map x)) :
    ∃ φ : AdditiveSpectralPoint ℂ I,
      ∀ (S : Finset I), S.Nonempty →
        maskDiagonalPrice φ S =
          Geometry.planarMeanWidth (S.map x) /
            Geometry.planarMeanWidth (Finset.univ.map x) := by
  have huniv_eq : Finset.univ.image (x : I → Plane) = Finset.univ.map x :=
    (Finset.map_eq_image x Finset.univ).symm
  have hdelta_univ : P.space.delta (Finset.univ.image (x : I → Plane)) =
      Geometry.planarMeanWidth (Finset.univ.map x) := by
    rw [huniv_eq]
    exact P.delta_eq_planarMeanWidth _ Finset.univ_nonempty.map
  have hd : 0 < P.space.delta (Finset.univ.image (x : I → Plane)) := hdelta_univ.symm ▸ hpos
  let φ : AdditiveSpectralPoint ℂ I :=
    AdditiveSpectralPoint.ofIsAdditive (P.space.point x) (P.space.point_isAdditive x hd)
  refine ⟨φ, fun S hS => ?_⟩
  let π : S → I := Subtype.val
  have hSimg : Finset.univ.image (x ∘ π) = S.map x := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_map,
      π, Subtype.exists, exists_prop]
  have hy : (PartyTensor.unit ℂ S 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by
    rw [unit_entry_of fun _ _ => rfl]
    exact one_ne_zero
  have hpush := P.space.price_push x π (PartyTensor.unit ℂ S 2) _ hy
  rw [P.space.delta_mul_log_unit (x ∘ π) 2 one_le_two,
    (P.space.point x).apply_push_unit_two π, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    ← mul_assoc] at hpush
  have hmul : P.space.delta (Finset.univ.image (x : I → Plane)) *
      (P.space.point x).unitExponent π = P.space.delta (Finset.univ.image (x ∘ π)) :=
    mul_right_cancel₀ (Real.log_pos one_lt_two).ne' hpush
  have hexp : maskDiagonalPrice φ S = (P.space.point x).unitExponent π := by
    simp only [maskDiagonalPrice, φ, AdditiveSpectralPoint.toSpectralPoint_ofIsAdditive]
    rfl
  rw [hexp, eq_div_iff hpos.ne', ← hdelta_univ, mul_comm, hmul, hSimg,
    P.delta_eq_planarMeanWidth _ hS.map]

/-- Given a `PlanarMeanWidthSpace`, there is a single complex additive spectral point for the
`n + 2` groups having strictly positive global comparison deficit and working `RuleSites` for every
anchor rule. Constructing `PlanarMeanWidthSpace` remains open under #8623. -/
theorem exists_priced_placement_of_planarMeanWidthSpace [DecidableEq Plane]
    (P : PlanarMeanWidthSpace) (n : ℕ) :
    ∃ φ : AdditiveSpectralPoint ℂ (PlacementSite n),
      0 < 1 - ∑ g : Fin (n + 2), maskDiagonalPrice φ (siteFiber g) ∧
      ∀ q ∈ anchorRules (0 : Fin (n + 2)) 1,
        ∃ d : RuleSites q, d.Works (maskDiagonalPrice φ) := by
  let D := placementWidth (Finset.univ : Finset (PlacementSite n))
  have hD : 0 < D := by
    have hdef := placement_deficit_pos n
    rw [placementWidth_groups_sum] at hdef
    dsimp [D]
    linarith
  have hpw (S : Finset (PlacementSite n)) :
      Geometry.planarMeanWidth (S.map (placementEmbedding n)) = placementWidth S := by
    have hinst : ∀ (i₁ i₂ : DecidableEq Plane),
        (@Geometry.planarMeanWidth i₁) (S.map (placementEmbedding n)) =
          (@Geometry.planarMeanWidth i₂) (S.map (placementEmbedding n)) := fun i₁ i₂ => by
      cases Subsingleton.elim i₁ i₂; rfl
    exact hinst _ _
  have hpos : 0 < Geometry.planarMeanWidth (Finset.univ.map (placementEmbedding n)) := by
    rw [hpw]
    exact hD
  obtain ⟨φ, hφ⟩ := exists_planar_point P (placementEmbedding n) hpos
  have hprice (S : Finset (PlacementSite n)) (hS : S.Nonempty) :
      maskDiagonalPrice φ S = placementWidth S / D := by
    rw [hφ S hS, hpw, hpw]
  refine ⟨φ, ?_, ?_⟩
  · simp_rw [fun g => hprice (siteFiber g) (siteFiber_nonempty g)]
    rw [← Finset.sum_div, sub_pos, div_lt_one hD]
    exact sub_pos.mp (placement_deficit_pos n)
  · intro q hq
    obtain ⟨d, hd⟩ := exists_rule_sites q hq
    exact ⟨d, d.works_normalize hD hprice hd⟩

/-- Given a `PlanarMeanWidthSpace`, one complex additive spectral point supplies both a positive
global comparison deficit and alphabet-uniform test devices for every anchor rule. Constructing
`PlanarMeanWidthSpace` remains open under #8623. -/
theorem exists_devices_of_planarMeanWidthSpace [DecidableEq Plane]
    (P : PlanarMeanWidthSpace) (n : ℕ) :
    ∃ φ : AdditiveSpectralPoint ℂ (PlacementSite n),
      0 < 1 - ∑ g : Fin (n + 2), maskDiagonalPrice φ (siteFiber g) ∧
      ∀ q ∈ anchorRules (0 : Fin (n + 2)) 1, UniformRule φ q := by
  obtain ⟨φ, hdef, hgeo⟩ := exists_priced_placement_of_planarMeanWidthSpace P n
  refine ⟨φ, hdef, fun q hq => ?_⟩
  obtain ⟨d, hw⟩ := hgeo q hq
  exact exists_rule_device φ hq d hw

/-- **Conditional exponential word bound** [OpenAI2026Sunflowers]. Assuming a complex planar
mean-width spectral space `PlanarMeanWidthSpace` (whose construction from
[OpenAI2026EuclideanSpectrum] remains open under #8623), for every `r ≥ 2` there is a uniform base
`D ≥ 1` such that every `WordFree r` family `W ⊆ (Fin k → Fin m)` satisfies `W.card ≤ D ^ k`. -/
theorem wordFree_card_le_pow_of_planarMeanWidthSpace [DecidableEq Plane]
    (P : PlanarMeanWidthSpace) (r : ℕ) (hr : 2 ≤ r) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ (k m : ℕ) (W : Finset (Fin k → Fin m)),
      WordFree r W → W.card ≤ D ^ k := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  obtain ⟨φ, hgap, htests⟩ := exists_devices_of_planarMeanWidthSpace P n
  let rules := anchorRules (0 : Fin (n + 2)) 1
  let cost (q : Rule (Fin (n + 2))) : ℝ :=
    if h : q ∈ rules then (htests q h).choose else 0
  let ρ := 1 - ∑ j, maskDiagonalPrice φ (siteFiber j)
  obtain ⟨D, hD, hbound⟩ := exists_natBase_of_logb_bound (ρ := ρ) hgap (∑ q ∈ rules, cost q)
  refine ⟨D, hD, fun k m W hfree => hbound k W.card fun hpos => ?_⟩
  have hfiber (j : Fin (n + 2)) : groupFiber siteGroup j = siteFiber j := by
    ext s
    simp only [mem_groupFiber, mem_siteFiber]
  have hc := wordComparison φ siteGroup siteGroup_surjective 0 1
    W (Finset.card_pos.mp hpos) hfree cost fun q hq => by
      simpa only [cost, dite_eq_left (show q ∈ rules from hq)] using (htests q hq).choose_spec m
  simpa only [ρ, rules, hfiber] using hc

universe u

/-- **Conditional exponential sunflower theorem** [OpenAI2026Sunflowers]. Assuming a complex planar
mean-width spectral space `PlanarMeanWidthSpace` (whose construction from
[OpenAI2026EuclideanSpectrum] remains open under #8623), for every `r ≥ 2` there is a uniform base
`C ≥ 1` such that every `k`-uniform set family `F` with `C ^ k < F.card` contains an `r`-sunflower
(`Cslib.ContainsSunflower r F`). -/
theorem containsSunflower_exponential_of_planarMeanWidthSpace [DecidableEq Plane]
    (P : PlanarMeanWidthSpace) (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card → Cslib.ContainsSunflower r F := by
  obtain ⟨D, _, hword⟩ := wordFree_card_le_pow_of_planarMeanWidthSpace P r hr
  exact containsSunflower_of_wordBound.{u} (r := r) (D := D) hword

end PlanarSpectralBound

/-! ### Inline concrete non-vacuity checks -/

section NonVacuity

private example :
    let F : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}}
    ∃ (c : Fin 3 → Fin 2) (G : Finset (Finset (Fin 3))),
      G ⊆ F ∧ (∀ A ∈ G, Function.Bijective fun x : A => c x.val) ∧
      F.card * (2 : ℕ).factorial ≤ G.card * 2 ^ 2 :=
  let F : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}}
  exists_rainbow_subfamily (k := 2) (by decide) F (by decide)

private example :
    0 < placementWidth (Finset.univ : Finset (PlacementSite 1)) -
      ∑ g : Fin 3, placementWidth (siteFiber g) :=
  placement_deficit_pos 1

private example :
    ∃ d : RuleSites (n := 2) ⟨2, 3, 0⟩, d.Works placementWidth :=
  exists_rule_sites ⟨2, 3, 0⟩ (mem_anchorRules.mpr
    (IsAnchorRule.satellites 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)))

end NonVacuity

end Cslib.Combinatorics.Sunflowers
