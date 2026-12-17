/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Distributional
public import CslibFrontier.Computability.Communication.ViewProtocol.Discrepancy
import Mathlib.Data.Fintype.Prod

/-!
# Two-party protocols as view-indexed protocols

Two-party communication protocols (`Cslib.Communication.Protocol X Y Z`) retain their domain-named
`.alice` and `.bob` constructors and curried `X → Y → Z` execution across two-party developments.
This module equips `Protocol X Y Z` with a structure-preserving equivalence
`Protocol.viewProtocolEquiv : Protocol X Y Z ≃ ViewProtocol (TwoPartyView X Y) Z` over the
two-player view map `twoPartyView` (Alice = `false`, Bob = `true`), preserving execution, depth,
leaf count, distributional error, and rectangles as view cylinders.

Through this equivalence, two-party discrepancy and corruption bounds (`Communication.Discrepancy`,
`Communication.Corruption`) and the two-player NOF bridge (`Communication.NOF.TwoParty`) derive
directly from the unified `ViewProtocol` infrastructure without duplicating proofs.

## Main definitions

* `Cslib.Communication.TwoPartyView`, `Cslib.Communication.twoPartyView`: the two-player view
  types (universe-lifted to `max u v`) and observation map on `X × Y`.
* `Cslib.Communication.Protocol.toViewProtocol`,
  `Cslib.Communication.Protocol.ofViewProtocol`,
  `Cslib.Communication.Protocol.viewProtocolEquiv`: equivalence between `Protocol X Y Z` and
  `ViewProtocol (TwoPartyView X Y) Z`.
* `Cslib.Communication.PublicCoin.toViewProtocol`,
  `Cslib.Communication.PublicCoin.ofViewProtocol`: transport between two-party public-coin
  protocols and `ViewProtocol.PublicCoin (TwoPartyView X Y) Z`.

## Main results

* `Cslib.Communication.Protocol.run_toViewProtocol`,
  `Cslib.Communication.Protocol.depth_toViewProtocol`,
  `Cslib.Communication.Protocol.leafCount_toViewProtocol`,
  `Cslib.Communication.Protocol.distributionalError_toViewProtocol`,
  `Cslib.Communication.Protocol.ecomplexity_eq_viewProtocol`: preservation of deterministic
  semantics, cost, and complexity across the equivalence.
* `Cslib.Communication.PublicCoin.depth_toViewProtocol`,
  `Cslib.Communication.PublicCoin.errorProb_toViewProtocol`,
  `Cslib.Communication.PublicCoin.solves_toViewProtocol_iff`,
  `Cslib.Communication.PublicCoin.ecomplexity_eq_viewProtocol`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_eq_viewProtocol`: preservation of public-coin
  depth, error probability, solving, and complexity across the equivalence.
* `Cslib.Communication.sum_viewCylinder_twoPartyView`,
  `Cslib.Communication.sum_rect_eq_sum_viewCylinder_twoPartyView`: correspondence between
  combinatorial rectangles `A ×ˢ B` and view cylinders of `twoPartyView`.
-/

public section

namespace Cslib.Communication

open Finset Probability

universe u v w

/-- Player-indexed view types for a two-party protocol between Alice (`false`, holding `X`) and
Bob (`true`, holding `Y`), lifted to `max u v` so `X` and `Y` may inhabit distinct universes. -/
abbrev TwoPartyView (X : Type u) (Y : Type v) : Bool → Type (max u v)
  | false => ULift.{v} X
  | true => ULift.{u} Y

/-- Observation map of a two-party protocol on `X × Y`: Alice (`false`) sees `q.1`, Bob (`true`)
sees `q.2`. -/
@[expose] def twoPartyView {X : Type u} {Y : Type v} :
    ∀ b : Bool, X × Y → TwoPartyView X Y b
  | false, q => ULift.up q.1
  | true, q => ULift.up q.2

@[simp] theorem twoPartyView_false {X : Type u} {Y : Type v} (q : X × Y) :
    twoPartyView false q = ULift.up q.1 :=
  rfl

@[simp] theorem twoPartyView_true {X : Type u} {Y : Type v} (q : X × Y) :
    twoPartyView true q = ULift.up q.2 :=
  rfl

namespace Protocol

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Embed a two-party protocol as a view-indexed protocol over `TwoPartyView X Y`. -/
@[expose] def toViewProtocol : Protocol X Y Z → ViewProtocol (TwoPartyView X Y) Z
  | output z => .output z
  | alice send p₀ p₁ => .speak false (fun x => send x.down) p₀.toViewProtocol p₁.toViewProtocol
  | bob send p₀ p₁ => .speak true (fun y => send y.down) p₀.toViewProtocol p₁.toViewProtocol

/-- Recover a two-party protocol from a view-indexed protocol over `TwoPartyView X Y`. -/
@[expose] def ofViewProtocol : ViewProtocol (TwoPartyView X Y) Z → Protocol X Y Z
  | .output z => output z
  | .speak false send p₀ p₁ =>
      alice (fun x => send (ULift.up x)) (ofViewProtocol p₀) (ofViewProtocol p₁)
  | .speak true send p₀ p₁ =>
      bob (fun y => send (ULift.up y)) (ofViewProtocol p₀) (ofViewProtocol p₁)

/-- Equivalence between two-party protocols and view-indexed protocols over `TwoPartyView X Y`. -/
@[expose] def viewProtocolEquiv (X : Type u) (Y : Type v) (Z : Type w) :
    Protocol X Y Z ≃ ViewProtocol (TwoPartyView X Y) Z where
  toFun := toViewProtocol
  invFun := ofViewProtocol
  left_inv p := by induction p <;> simp [toViewProtocol, ofViewProtocol, *]
  right_inv p := by
    induction p with
    | output _ => rfl
    | speak b send p₀ p₁ ih₀ ih₁ => cases b <;> simp [toViewProtocol, ofViewProtocol, ih₀, ih₁]

@[simp] theorem run_toViewProtocol (p : Protocol X Y Z) (q : X × Y) :
    p.toViewProtocol.run twoPartyView q = p.run q.1 q.2 := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [toViewProtocol, ih₀, ih₁]

@[simp] theorem depth_toViewProtocol (p : Protocol X Y Z) :
    p.toViewProtocol.depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [toViewProtocol, ih₀, ih₁]

@[simp] theorem leafCount_toViewProtocol (p : Protocol X Y Z) :
    p.toViewProtocol.leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [toViewProtocol, ih₀, ih₁]

@[simp] theorem run_ofViewProtocol (p : ViewProtocol (TwoPartyView X Y) Z) (x : X) (y : Y) :
    (ofViewProtocol p).run x y = p.run twoPartyView (x, y) := by
  induction p with
  | output _ => rfl
  | speak b _ _ _ ih₀ ih₁ => cases b <;> simp [ofViewProtocol, ih₀, ih₁]

@[simp] theorem depth_ofViewProtocol (p : ViewProtocol (TwoPartyView X Y) Z) :
    (ofViewProtocol p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | speak b _ _ _ ih₀ ih₁ => cases b <;> simp [ofViewProtocol, ih₀, ih₁]

@[simp] theorem distributionalError_toViewProtocol (p : Protocol X Y Z) (ν : PMF (X × Y))
    (R : X → Y → Z → Prop) :
    p.toViewProtocol.distributionalError twoPartyView ν (fun q z => R q.1 q.2 z) =
      p.distributionalError ν R := by
  simp only [ViewProtocol.distributionalError_eq, distributionalError, PMF.errorProb,
    run_toViewProtocol]

/-- Two-party deterministic `ecomplexity` agrees with `ViewProtocol.ecomplexity` under
`twoPartyView`. -/
theorem ecomplexity_eq_viewProtocol (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) :
    ecomplexity R A B = ViewProtocol.ecomplexity twoPartyView (fun q z => R q.1 q.2 z) (A ×ˢ B) :=
  le_antisymm
    (ViewProtocol.le_ecomplexity_iff.mpr fun p hp =>
      (ecomplexity_le_depth (p := ofViewProtocol p) fun x hx y hy => by
        rw [run_ofViewProtocol]; exact hp (x, y) ⟨hx, hy⟩).trans_eq (by rw [depth_ofViewProtocol]))
    (le_ecomplexity_iff.mpr fun p hp =>
      (ViewProtocol.ecomplexity_le_depth (p := p.toViewProtocol) fun ⟨x, y⟩ ⟨hx, hy⟩ => by
        rw [run_toViewProtocol]; exact hp x hx y hy).trans_eq (by rw [depth_toViewProtocol]))

/-- Two-party deterministic `ecomplexityFun` agrees with `ViewProtocol.ecomplexityFun` under
`twoPartyView`. -/
theorem ecomplexityFun_eq_viewProtocol (f : X → Y → Z) :
    ecomplexityFun f = ViewProtocol.ecomplexityFun twoPartyView fun q => f q.1 q.2 := by
  simp only [ecomplexityFun, ecomplexity_eq_viewProtocol, Set.univ_prod_univ,
    ViewProtocol.ecomplexityFun]

end Protocol

namespace PublicCoin

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Embed a two-party public-coin protocol as a view-indexed public-coin protocol over
`TwoPartyView X Y`. -/
@[expose] noncomputable def toViewProtocol (μ : PublicCoin X Y Z) :
    ViewProtocol.PublicCoin (TwoPartyView X Y) Z :=
  μ.map Protocol.toViewProtocol

/-- Recover a two-party public-coin protocol from a view-indexed public-coin protocol over
`TwoPartyView X Y`. -/
@[expose] noncomputable def ofViewProtocol (μ : ViewProtocol.PublicCoin (TwoPartyView X Y) Z) :
    PublicCoin X Y Z :=
  μ.map Protocol.ofViewProtocol

@[simp] theorem depth_toViewProtocol (μ : PublicCoin X Y Z) :
    μ.toViewProtocol.depth = μ.depth :=
  le_antisymm
    (ViewProtocol.PublicCoin.depth_le_iff.mpr fun p' hp' => by
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp hp'
      rw [p.depth_toViewProtocol]
      exact depth_le_depth hp)
    (depth_le_iff.mpr fun p hp => by
      rw [← p.depth_toViewProtocol]
      exact ViewProtocol.PublicCoin.depth_le_depth ((PMF.mem_support_map_iff ..).mpr ⟨p, hp, rfl⟩))

@[simp] theorem depth_ofViewProtocol (μ : ViewProtocol.PublicCoin (TwoPartyView X Y) Z) :
    (ofViewProtocol μ).depth = μ.depth :=
  le_antisymm
    (depth_le_iff.mpr fun p' hp' => by
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp hp'
      rw [Protocol.depth_ofViewProtocol]
      exact ViewProtocol.PublicCoin.depth_le_depth hp)
    (ViewProtocol.PublicCoin.depth_le_iff.mpr fun p hp => by
      rw [← Protocol.depth_ofViewProtocol p]
      exact depth_le_depth ((PMF.mem_support_map_iff ..).mpr ⟨p, hp, rfl⟩))

@[simp] theorem errorProb_toViewProtocol (μ : PublicCoin X Y Z) (R : X → Y → Z → Prop)
    (q : X × Y) :
    μ.toViewProtocol.errorProb twoPartyView (fun q z => R q.1 q.2 z) q = μ.errorProb R q.1 q.2 := by
  rw [ViewProtocol.PublicCoin.errorProb_eq, toViewProtocol, PMF.errorProb_map]
  simp only [Protocol.run_toViewProtocol, errorProb]

@[simp] theorem errorProb_ofViewProtocol (μ : ViewProtocol.PublicCoin (TwoPartyView X Y) Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    (ofViewProtocol μ).errorProb R x y =
      μ.errorProb twoPartyView (fun q z => R q.1 q.2 z) (x, y) := by
  rw [errorProb, ofViewProtocol, PMF.errorProb_map, ViewProtocol.PublicCoin.errorProb_eq]
  simp only [Protocol.run_ofViewProtocol]

theorem solves_toViewProtocol_iff {μ : PublicCoin X Y Z} {ε : ℝ} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} :
    μ.toViewProtocol.Solves twoPartyView ε (fun q z => R q.1 q.2 z) (A ×ˢ B) ↔
      μ.Solves ε R A B := by
  constructor
  · intro h x hx y hy
    simpa only [errorProb_toViewProtocol] using
      ViewProtocol.PublicCoin.solves_iff.mp h (x, y) ⟨hx, hy⟩
  · intro h
    refine ViewProtocol.PublicCoin.solves_iff.mpr fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_
    simpa only [errorProb_toViewProtocol] using h x hx y hy

theorem solves_ofViewProtocol_iff {μ : ViewProtocol.PublicCoin (TwoPartyView X Y) Z} {ε : ℝ}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} :
    (ofViewProtocol μ).Solves ε R A B ↔
      μ.Solves twoPartyView ε (fun q z => R q.1 q.2 z) (A ×ˢ B) := by
  constructor
  · intro h
    refine ViewProtocol.PublicCoin.solves_iff.mpr fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_
    simpa only [errorProb_ofViewProtocol] using h x hx y hy
  · intro h x hx y hy
    simpa only [errorProb_ofViewProtocol] using
      ViewProtocol.PublicCoin.solves_iff.mp h (x, y) ⟨hx, hy⟩

/-- Two-party public-coin `ecomplexity` agrees with `ViewProtocol.PublicCoin.ecomplexity` under
`twoPartyView`. -/
theorem ecomplexity_eq_viewProtocol (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) :
    ecomplexity ε R A B =
      ViewProtocol.PublicCoin.ecomplexity twoPartyView ε (fun q z => R q.1 q.2 z) (A ×ˢ B) :=
  le_antisymm
    (ViewProtocol.PublicCoin.le_ecomplexity_iff.mpr fun μ hμ =>
      (ecomplexity_le_depth (solves_ofViewProtocol_iff.mpr hμ)).trans_eq
        (depth_ofViewProtocol μ))
    (le_ecomplexity_iff.mpr fun μ hμ =>
      (ViewProtocol.PublicCoin.ecomplexity_le_depth (solves_toViewProtocol_iff.mpr hμ)).trans_eq
        (depth_toViewProtocol μ))

/-- Two-party public-coin `ecomplexityFun` agrees with `ViewProtocol.PublicCoin.ecomplexityFun`
under `twoPartyView`. -/
theorem ecomplexityFun_eq_viewProtocol (ε : ℝ) (f : X → Y → Z) :
    ecomplexityFun ε f =
      ViewProtocol.PublicCoin.ecomplexityFun twoPartyView ε fun q => f q.1 q.2 := by
  simp only [ecomplexityFun, ecomplexity_eq_viewProtocol, Set.univ_prod_univ,
    ViewProtocol.PublicCoin.ecomplexityFun]

end PublicCoin

/-! ### Rectangles as two-party view cylinders -/

section Cylinders

variable {X : Type u} {Y : Type v}

theorem mem_viewCylinder_twoPartyView {φ : ∀ b, TwoPartyView X Y b → Bool} {q : X × Y} :
    q ∈ ViewProtocol.viewCylinder twoPartyView φ ↔
      φ false (ULift.up q.1) = true ∧ φ true (ULift.up q.2) = true := by
  simp [ViewProtocol.mem_viewCylinder, Bool.forall_bool]

/-- A sum over a view cylinder of `twoPartyView` is a sum over the corresponding combinatorial
rectangle. -/
theorem sum_viewCylinder_twoPartyView [Fintype X] [Fintype Y] {M : Type*} [AddCommMonoid M]
    (φ : ∀ b, TwoPartyView X Y b → Bool) (g : X × Y → M) :
    ∑ q with q ∈ ViewProtocol.viewCylinder twoPartyView φ, g q =
      ∑ x with φ false (ULift.up x) = true, ∑ y with φ true (ULift.up y) = true, g (x, y) := by
  rw [← sum_product']
  refine sum_congr ?_ fun _ _ => rfl
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_product, mem_viewCylinder_twoPartyView]

/-- Every combinatorial rectangle `A ×ˢ B` is a view cylinder of `twoPartyView`. -/
theorem sum_rect_eq_sum_viewCylinder_twoPartyView [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {M : Type*} [AddCommMonoid M]
    (A : Finset X) (B : Finset Y) (g : X × Y → M) :
    ∑ x ∈ A, ∑ y ∈ B, g (x, y) =
      ∑ q with q ∈ ViewProtocol.viewCylinder twoPartyView
        (fun b => match b with
          | false => fun x => decide (x.down ∈ A)
          | true => fun y => decide (y.down ∈ B)), g q := by
  rw [sum_viewCylinder_twoPartyView]
  simp

end Cylinders

end Cslib.Communication
