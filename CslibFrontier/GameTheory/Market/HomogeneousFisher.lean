/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.ConvexExchange
public import CslibFrontier.GameTheory.Market.EisenbergGale
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Analysis.Convex.PolyhedralKKT
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fisher markets with homogeneous consumers and Eisenberg's convex program

Following Eisenberg (1961) as presented in [CodenottiVaradarajan2007], Section 6.2,
pp. 141–142, when every buyer `i : I` in a `FisherMarket I G` has a concave, positively
homogeneous-of-degree-`1` utility function `u_i : ℝ_+^G → ℝ` and positive money budget `e_i > 0`,
market equilibria are characterized by **Eisenberg's convex program**:

`max ∑ i, e_i * log (u_i (x_i))` subject to `x ≥ 0` and `∑ i, x_{ij} ≤ q_j` for each good `j`.

This module formalizes the complete Section 6.2 development without assuming KKT multipliers as a
hypothesis:

1. **Euler's identity (`IsHomogeneousDegOne.fderivWithin_self_eq`, `sum_partial_mul_eq`):**
   for any positively homogeneous-of-degree-`1` function `u` differentiable within `ℝ_+^G` at
   `x ∈ ℝ_+^G` with Fréchet derivative `L`, `L x = ∑_g L (Pi.single g 1) * x_g = u x` (valid on
   both interior and boundary points of `ℝ_+^G`).
2. **KKT optimality → Fisher market equilibrium (`FisherMarket.IsEisenbergKKT`, pp. 141–142,
   Equations `(6.2)`–`(6.4)`):** any primal-dual triple `(x, π, λ)` satisfying `(6.2)`–`(6.4)`
   exhausts every buyer's budget (`expenditure π (x i) = M.budget i`), places every buyer's bundle
   in `M.demandSet π i`, and yields a free-disposal equilibrium `M.IsEquilibrium x π`; under
   monotonicity of a designated buyer's utility, allocating any zero-price surplus
   `q_g - ∑_i x_{ig}` to that buyer yields an exact-clearing equilibrium (`∑_i x'_{ig} = q_g`,
   p. 142).
3. **Unconditional KKT existence via Farkas' lemma (`FisherMarket.exists_isEisenbergKKT_of_isMaxOn`)
   and full characterization (`FisherMarket.exists_isEquilibrium_iff_isMaxOn_eisenbergObjective`):**
   because the constraints `x ≥ 0`, `∑_i x_{ij} ≤ q_j` are polyhedral, any maximizer `x̄` of
   `M.eisenbergObjective` over positive-utility feasible allocations at which each `u_i` is
   differentiable within `ℝ_+^G` admits nonnegative KKT multipliers `(π, λ)` satisfying
   `(6.2)`–`(6.4)` via `Cslib.ForMathlib.LinearMap.exists_kkt_of_forall_tight_le`. Conversely, every
   positive-utility
   Fisher equilibrium for homogeneous utilities maximizes `M.eisenbergObjective`.
4. **Concrete instances:** `LinearFisherMarket` (recovering the Eisenberg–Gale program) and CES
   Fisher markets (`cesUtility (α i) (ρ i)` with `α > 0`, `ρ < 1`, `ρ ≠ 0`), where every Eisenberg
   maximizer under positive budgets and supplies is automatically strictly positive
   (`cesFisherMarket_pos_of_isMaxOn`), hence smooth and exact-clearing without extra hypotheses
   (`cesFisherMarket_exists_isEquilibrium_of_isMaxOn`).

## Main definitions

* `Cslib.GameTheory.Market.IsHomogeneousDegOne`: positive homogeneity of degree `1` on `ℝ_+^G`
  ([CodenottiVaradarajan2007], Section 6.1.5, p. 139).
* `Cslib.GameTheory.Market.FisherMarket.eisenbergObjective`,
  `Cslib.GameTheory.Market.FisherMarket.IsPositiveUtilityAllocation`,
  `Cslib.GameTheory.Market.FisherMarket.IsEisenbergKKT`: Eisenberg's logarithmic objective, its
  positive-utility feasible domain, and KKT conditions `(6.2)`–`(6.4)`
  ([CodenottiVaradarajan2007], Section 6.2, p. 141).

## Main results

* `Cslib.GameTheory.Market.IsHomogeneousDegOne.fderivWithin_self_eq`,
  `Cslib.GameTheory.Market.IsHomogeneousDegOne.sum_partial_mul_eq`: Euler's homogeneous function
  identity on `ℝ_+^G`.
* `Cslib.GameTheory.Market.kkt_mul_apply_sub`,
  `Cslib.GameTheory.Market.expenditure_eq_mul_of_kkt`,
  `Cslib.GameTheory.Market.le_of_concaveOn_kkt`: nonnegative-orthant KKT directional-derivative,
  expenditure, and concavity optimality helpers shared across Fisher and Negishi KKT proofs.
* `Cslib.GameTheory.Market.FisherMarket.IsEisenbergKKT.expenditure_eq_budget`,
  `Cslib.GameTheory.Market.FisherMarket.IsEisenbergKKT.isEquilibrium`,
  `Cslib.GameTheory.Market.FisherMarket.IsEisenbergKKT.exists_isEquilibrium_exactClearing`: KKT
  sufficiency for Fisher market equilibrium (free-disposal and exact-clearing).
* `Cslib.GameTheory.Market.FisherMarket.exists_isEisenbergKKT_of_isMaxOn`: unconditional KKT
  existence from Eisenberg optimality via Farkas' lemma.
* `Cslib.GameTheory.Market.FisherMarket.exists_isEquilibrium_of_isMaxOn_eisenbergObjective`,
  `FisherMarket.exists_isEquilibrium_exactClearing_of_isMaxOn_eisenbergObjective`,
  `Cslib.GameTheory.Market.FisherMarket.IsEquilibrium.isMaxOn_eisenbergObjective`,
  `Cslib.GameTheory.Market.FisherMarket.exists_isEquilibrium_iff_isMaxOn_eisenbergObjective`:
  unconditional equilibrium theorems for Eisenberg's convex program ([CodenottiVaradarajan2007],
  Section 6.2, pp. 141–142).
* `Cslib.GameTheory.Market.hasFDerivAt_cesUtility`,
  `Cslib.GameTheory.Market.cesFisherMarket_pos_of_isMaxOn`,
  `Cslib.GameTheory.Market.cesFisherMarket_exists_isEquilibrium_of_isMaxOn`: Fréchet derivative of
  CES utilities, automatic interiority of CES Eisenberg maximizers, and unconditional CES Fisher
  equilibrium theorem.

## References

* [CodenottiVaradarajan2007], Section 6.1.5, p. 139 and Section 6.2, pp. 141–142
-/

public section

namespace Cslib.GameTheory.Market

open Finset Filter Matrix Set
open Cslib.ForMathlib.LinearMap (exists_kkt_of_forall_tight_le)
open scoped BigOperators Topology

/-! ### Positive homogeneity of degree `1` and Euler's identity -/

section Euler

variable {G : Type*}

/-- A utility function `u : (G → ℝ) → ℝ` is **positively homogeneous of degree `1`** on `ℝ_+^G`
([CodenottiVaradarajan2007], Section 6.1.5, p. 139) if `u (c • b) = c * u b` for every nonnegative
bundle `b` and scalar `c > 0`. -/
@[expose] def IsHomogeneousDegOne (u : (G → ℝ) → ℝ) : Prop :=
  ∀ ⦃b : G → ℝ⦄, (∀ g, 0 ≤ b g) → ∀ ⦃c : ℝ⦄, 0 < c → u (c • b) = c * u b

/-- Expand a continuous linear functional `L : (G → ℝ) →L[ℝ] ℝ` in the standard coordinate basis
`Pi.single g 1`. -/
theorem continuousLinearMap_apply_eq_sum [Fintype G] [DecidableEq G]
    (L : (G → ℝ) →L[ℝ] ℝ) (v : G → ℝ) :
    L v = ∑ g : G, L (Pi.single g 1) * v g := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Differentiating `t ↦ u (t • x)` at `t = 1` along the nonnegative ray through `x ∈ ℝ_+^G`
gives `HasDerivAt (fun t => u (t • x)) (L x) 1`. -/
theorem hasDerivAt_smul_one_of_hasFDerivWithinAt_nonneg [Finite G] {u : (G → ℝ) → ℝ}
    {x : G → ℝ} (hx : ∀ g, 0 ≤ x g) {L : (G → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    HasDerivAt (fun t : ℝ => u (t • x)) (L x) 1 := by
  have : Fintype G := Fintype.ofFinite G
  have hray : HasDerivWithinAt (fun t : ℝ => t • x) x (Ioi (0 : ℝ)) 1 := by
    simpa only [one_smul] using ((hasDerivAt_id' (1 : ℝ)).smul_const x).hasDerivWithinAt
  have hL1 : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} ((1 : ℝ) • x) := by
    simpa only [one_smul] using hL
  exact (hL1.comp_hasDerivWithinAt (1 : ℝ) hray
    (show MapsTo (fun t : ℝ => t • x) (Ioi 0) {b : G → ℝ | ∀ g, 0 ≤ b g} from
      fun _ ht g => mul_nonneg (mem_Ioi.1 ht).le (hx g))).hasDerivAt (Ioi_mem_nhds zero_lt_one)

/-- **Euler's identity for positively homogeneous degree-`1` functions**
([CodenottiVaradarajan2007], Section 6.2, p. 142): if `u` is positively homogeneous of degree `1` on
`ℝ_+^G` and has Fréchet derivative `L` within `ℝ_+^G` at `x ∈ ℝ_+^G`, then `L x = u x`. -/
theorem IsHomogeneousDegOne.fderivWithin_self_eq [Finite G] {u : (G → ℝ) → ℝ}
    (hhom : IsHomogeneousDegOne u) {x : G → ℝ} (hx : ∀ g, 0 ≤ x g)
    {L : (G → ℝ) →L[ℝ] ℝ} (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    L x = u x :=
  (hasDerivAt_smul_one_of_hasFDerivWithinAt_nonneg hx hL).unique
    ((show HasDerivAt (fun t : ℝ => t * u x) (u x) 1 by
        simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const (u x)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun _ ht => hhom hx (mem_Ioi.1 ht)))

/-- Partial-derivative coordinate form of **Euler's identity** ([CodenottiVaradarajan2007],
Section 6.2, p. 142): `∑ g, L (Pi.single g 1) * x g = u x`. -/
theorem IsHomogeneousDegOne.sum_partial_mul_eq [Fintype G] [DecidableEq G] {u : (G → ℝ) → ℝ}
    (hhom : IsHomogeneousDegOne u) {x : G → ℝ} (hx : ∀ g, 0 ≤ x g)
    {L : (G → ℝ) →L[ℝ] ℝ} (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    ∑ g : G, L (Pi.single g 1) * x g = u x := by
  rw [← continuousLinearMap_apply_eq_sum L x]
  exact hhom.fderivWithin_self_eq hx hL

end Euler

section KKT

variable {G : Type*}

/-- Directional-derivative KKT identity for nonnegative-orthant constraints: if
`c * L (Pi.single g 1) = π g - lam g` and `lam g * x g = 0` for every good `g`, then
`c * L (b - x) = (expenditure π b - expenditure π x) - ∑ g, lam g * b g`. -/
theorem kkt_mul_apply_sub [Fintype G] [DecidableEq G] {c : ℝ} {x b π lam : G → ℝ}
    {L : (G → ℝ) →L[ℝ] ℝ}
    (hstat : ∀ g : G, c * L (Pi.single g 1) = π g - lam g)
    (hcs : ∀ g : G, lam g * x g = 0) :
    c * L (b - x) = (expenditure π b - expenditure π x) - ∑ g : G, lam g * b g := by
  have hpt (g : G) : c * L (Pi.single g 1) * (b g - x g) =
      π g * b g - π g * x g - lam g * b g := by
    linear_combination (b g - x g) * hstat g + hcs g
  rw [continuousLinearMap_apply_eq_sum, mul_sum]
  simp_rw [← mul_assoc]
  sum_ring [Pi.sub_apply, hpt, expenditure_eq_sum]

/-- Expenditure identity from KKT stationarity and nonnegativity complementary slackness (the
`b = 0` specialization of `kkt_mul_apply_sub`): `expenditure π x = c * L x`. -/
theorem expenditure_eq_mul_of_kkt [Fintype G] [DecidableEq G] {c : ℝ} {x π lam : G → ℝ}
    {L : (G → ℝ) →L[ℝ] ℝ}
    (hstat : ∀ g : G, c * L (Pi.single g 1) = π g - lam g)
    (hcs : ∀ g : G, lam g * x g = 0) :
    expenditure π x = c * L x := by
  have h := kkt_mul_apply_sub (b := 0) hstat hcs
  simp only [zero_sub, map_neg, mul_neg, expenditure_zero_right, Pi.zero_apply, mul_zero,
    sum_const_zero, sub_zero] at h
  linarith

/-- Individual bundle optimality from concavity plus KKT stationarity and nonnegativity
complementary slackness: if `f` is concave on `S` with Fréchet derivative `L` within `S` at
`x ∈ S`, `c > 0`, `lam ≥ 0`, `c * L (Pi.single g 1) = π g - lam g`, and `lam g * x g = 0`, then
every nonnegative bundle `b ∈ S` costing at most `expenditure π x` satisfies `f b ≤ f x`. -/
theorem le_of_concaveOn_kkt [Fintype G] [DecidableEq G] {S : Set (G → ℝ)} {f : (G → ℝ) → ℝ}
    {c : ℝ} {x b π lam : G → ℝ} {L : (G → ℝ) →L[ℝ] ℝ}
    (hconc : ConcaveOn ℝ S f) (hxS : x ∈ S) (hbS : b ∈ S)
    (hL : HasFDerivWithinAt f L S x) (hc : 0 < c)
    (hlam : ∀ g : G, 0 ≤ lam g) (hb_nn : ∀ g : G, 0 ≤ b g)
    (hstat : ∀ g : G, c * L (Pi.single g 1) = π g - lam g)
    (hcs : ∀ g : G, lam g * x g = 0)
    (hexp : expenditure π b ≤ expenditure π x) :
    f b ≤ f x := by
  have htan := Cslib.ForMathlib.ConvexOn.add_le_of_hasFDerivWithinAt hconc.neg hxS hbS hL.neg
  simp only [Pi.neg_apply, neg_apply] at htan
  have hdir := kkt_mul_apply_sub (b := b) hstat hcs
  have hlam_b : 0 ≤ ∑ g : G, lam g * b g := sum_nonneg fun g _ => mul_nonneg (hlam g) (hb_nn g)
  linarith [nonpos_of_mul_nonpos_right (by linarith : c * L (b - x) ≤ 0) hc]

end KKT

/-! ### §6.2 Eisenberg's convex program for homogeneous Fisher markets -/

namespace FisherMarket

section EisenbergProgram

variable {I G : Type*} [Fintype I] (M : FisherMarket I G)

/-- **Eisenberg's convex program objective** `∑ i, M.budget i * Real.log (M.utility i (x i))`
(Eisenberg 1961; [CodenottiVaradarajan2007], Section 6.2, p. 141). -/
noncomputable def eisenbergObjective (x : I → G → ℝ) : ℝ :=
  ∑ i : I, M.budget i * Real.log (M.utility i (x i))

theorem eisenbergObjective_eq (x : I → G → ℝ) :
    M.eisenbergObjective x = ∑ i : I, M.budget i * Real.log (M.utility i (x i)) := by rfl

/-- Feasible allocations of `M` giving every buyer strictly positive utility, forming the effective
domain of `M.eisenbergObjective`. -/
@[expose] def IsPositiveUtilityAllocation (x : I → G → ℝ) : Prop :=
  M.IsFeasibleAllocation x ∧ ∀ i : I, 0 < M.utility i (x i)

/-- Replacing buyer `i`'s bundle by `b` changes `M.eisenbergObjective` only in buyer `i`'s term. -/
private theorem eisenbergObjective_update [DecidableEq I] (x : I → G → ℝ) (i : I) (b : G → ℝ) :
    M.eisenbergObjective (Function.update x i b) = M.eisenbergObjective x +
      (M.budget i * Real.log (M.utility i b) - M.budget i * Real.log (M.utility i (x i))) := by
  rw [eisenbergObjective_eq, eisenbergObjective_eq,
    sum_apply_update_of_mem (mem_univ i) (fun j v => M.budget j * Real.log (M.utility j v)),
    ← add_sum_erase _ _ (mem_univ i)]
  ring

variable {M} in
/-- Replacing buyer `i`'s bundle in a positive-utility allocation by a nonnegative bundle of
positive utility gives a positive-utility allocation, as long as the supplies still suffice. -/
private theorem IsPositiveUtilityAllocation.update [DecidableEq I] {x : I → G → ℝ}
    (hx : M.IsPositiveUtilityAllocation x) {i : I} {b : G → ℝ} (hb : ∀ g, 0 ≤ b g)
    (hu : 0 < M.utility i b) (hs : ∀ g, ∑ j, Function.update x i b j g ≤ M.supply g) :
    M.IsPositiveUtilityAllocation (Function.update x i b) := by
  refine ⟨⟨fun j g => ?_, hs⟩, fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
  · simpa using hb g
  · simpa [hj] using hx.1.1 j g
  · simpa using hu
  · simpa [hj] using hx.2 j

/-- **Karush–Kuhn–Tucker optimality conditions `(6.2)`–`(6.4)`** for Eisenberg's convex program
([CodenottiVaradarajan2007], Section 6.2, p. 141), with Fréchet derivatives `L i` of `M.utility i`
within `ℝ_+^G` at `x i`, supply multipliers (prices) `π ≥ 0`, and nonnegativity multipliers
`lam ≥ 0`. -/
structure IsEisenbergKKT [DecidableEq G] (x : I → G → ℝ) (L : I → (G → ℝ) →L[ℝ] ℝ)
    (π : G → ℝ) (lam : I → G → ℝ) : Prop where
  /-- Primal allocation is feasible and gives every buyer positive utility. -/
  pos_alloc : M.IsPositiveUtilityAllocation x
  /-- Each buyer's utility is differentiable within `ℝ_+^G` at `x i` with derivative `L i`. -/
  hasFDeriv : ∀ i : I, HasFDerivWithinAt (M.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)
  /-- Prices are nonnegative (`π_j ≥ 0`). -/
  price_nonneg : ∀ g : G, 0 ≤ π g
  /-- Nonnegativity multipliers are nonnegative (`λ_{ij} ≥ 0`). -/
  lam_nonneg : ∀ (i : I) (g : G), 0 ≤ lam i g
  /-- Equation `(6.2)`: supply complementary slackness `π_j * (∑_i x_{ij} - q_j) = 0`. -/
  supply_slackness : ∀ g : G, π g * ((∑ i : I, x i g) - M.supply g) = 0
  /-- Equation `(6.3)`: nonnegativity complementary slackness `λ_{ij} * x_{ij} = 0`. -/
  nonneg_slackness : ∀ (i : I) (g : G), lam i g * x i g = 0
  /-- Equation `(6.4)`: stationarity `(e_i / u_i(x_i)) * ∂u_i/∂x_{ij}(x_i) = π_j - λ_{ij}`. -/
  stationarity : ∀ (i : I) (g : G),
    (M.budget i / M.utility i (x i)) * L i (Pi.single g 1) = π g - lam i g

/-- **Budget exhaustion from Eisenberg KKT `(6.3)`–`(6.4)` and Euler's identity**
([CodenottiVaradarajan2007], Section 6.2, p. 142): `expenditure π (x i) = M.budget i`. -/
theorem IsEisenbergKKT.expenditure_eq_budget [Fintype G] [DecidableEq G] {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : M.IsEisenbergKKT x L π lam) (hhom : ∀ i, IsHomogeneousDegOne (M.utility i)) (i : I) :
    expenditure π (x i) = M.budget i := by
  rw [expenditure_eq_mul_of_kkt (hkkt.stationarity i) (hkkt.nonneg_slackness i),
    (hhom i).fderivWithin_self_eq (hkkt.pos_alloc.1.1 i) (hkkt.hasFDeriv i),
    div_mul_cancel₀ _ (hkkt.pos_alloc.2 i).ne']

/-- **Individual demand optimality from Eisenberg KKT** ([CodenottiVaradarajan2007], Section 6.2,
p. 142): for concave homogeneous utilities and positive budgets, `x i ∈ M.demandSet π i`. -/
theorem IsEisenbergKKT.mem_demandSet [Fintype G] [DecidableEq G] {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : M.IsEisenbergKKT x L π lam)
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i)) (i : I) :
    x i ∈ M.demandSet π i := by
  have hexp : expenditure π (x i) = M.budget i := hkkt.expenditure_eq_budget hhom i
  exact M.mem_demandSet.2 <| Market.mem_demandSet.2 ⟨⟨hkkt.pos_alloc.1.1 i, hexp.le⟩,
    fun y hy => le_of_concaveOn_kkt (hconc i) (hkkt.pos_alloc.1.1 i) hy.1 (hkkt.hasFDeriv i)
      (div_pos (hbudget i) (hkkt.pos_alloc.2 i)) (hkkt.lam_nonneg i) hy.1
      (hkkt.stationarity i) (hkkt.nonneg_slackness i) (hexp ▸ hy.2)⟩

/-- **KKT sufficiency for free-disposal Fisher market equilibrium** ([CodenottiVaradarajan2007],
Section 6.2, pp. 141–142): any Eisenberg KKT solution `(x, L, π, λ)` for concave homogeneous
utilities with positive budgets forms a Fisher market equilibrium `(x, π)`. -/
theorem IsEisenbergKKT.isEquilibrium [Fintype G] [DecidableEq G] {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : M.IsEisenbergKKT x L π lam)
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i)) :
    M.IsEquilibrium x π := by
  refine ⟨hkkt.price_nonneg, fun i => hkkt.mem_demandSet hbudget hconc hhom i,
    hkkt.pos_alloc.1.2, fun g => ?_⟩
  linarith [hkkt.supply_slackness g]

/-- **Exact-clearing Fisher equilibrium via zero-price surplus reassignment**
([CodenottiVaradarajan2007], Section 6.2, p. 142): given a designated buyer `i₀` whose utility is
monotone on `ℝ_+^G`, reassigning any unsold zero-price surplus `M.supply g - ∑ k, x k g` to `i₀`
preserves `M.IsEquilibrium` and achieves exact market clearing `∑ i, x' i g = M.supply g` for every
good `g`. -/
theorem IsEisenbergKKT.exists_isEquilibrium_exactClearing [Fintype G] [DecidableEq G]
    {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : M.IsEisenbergKKT x L π lam)
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (i₀ : I)
    (hmono : ∀ ⦃b₁ b₂ : G → ℝ⦄, (∀ g, 0 ≤ b₁ g) → (∀ g, b₁ g ≤ b₂ g) →
      M.utility i₀ b₁ ≤ M.utility i₀ b₂) :
    ∃ x' : I → G → ℝ, M.IsEquilibrium x' π ∧ ∀ g : G, ∑ i : I, x' i g = M.supply g := by
  classical
  have heq := hkkt.isEquilibrium hbudget hconc hhom
  let surplus : G → ℝ := fun g => M.supply g - ∑ k : I, x k g
  have hsurp_nn : ∀ g, 0 ≤ surplus g := fun g => sub_nonneg.2 (hkkt.pos_alloc.1.2 g)
  let x' : I → G → ℝ := Function.update x i₀ (x i₀ + surplus)
  have hclear (g : G) : ∑ i : I, x' i g = M.supply g := by
    rw [sum_apply_update_of_mem (mem_univ i₀) (fun _ (v : G → ℝ) => v g)]
    simp only [Pi.add_apply, surplus]
    linarith [add_sum_erase univ (fun j => x j g) (mem_univ i₀)]
  refine ⟨x', ⟨hkkt.price_nonneg, fun i => ?_, fun g => (hclear g).le,
    fun g => by rw [hclear g, sub_self, mul_zero]⟩, hclear⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · have hdem₀ := Market.mem_demandSet.1 (M.mem_demandSet.1 (heq.2.1 i))
    simp only [FisherMarket.mem_demandSet, Market.mem_demandSet, x', Function.update_self]
    have hexp_eq : expenditure π (x i + surplus) = expenditure π (x i) := by
      have h0 : expenditure π surplus = 0 := expenditure_eq_sum π surplus ▸
        sum_eq_zero fun g _ => by dsimp only [surplus]; linarith [hkkt.supply_slackness g]
      rw [expenditure_add, h0, add_zero]
    exact ⟨⟨fun g => add_nonneg (hkkt.pos_alloc.1.1 i g) (hsurp_nn g), hexp_eq.le.trans hdem₀.1.2⟩,
      fun y hy => (hdem₀.2 y hy).trans
        (hmono (hkkt.pos_alloc.1.1 i) fun g => le_add_of_nonneg_right (hsurp_nn g))⟩
  · simpa only [x', Function.update_of_ne hi] using heq.2.1 i

/-- **Polyhedral allocation Farkas KKT extraction**: given a gradient table `c : I → G → ℝ` whose
directional derivative `∑ i, ∑ g, c i g * d i g` is nonpositive along every feasible direction `d`
of `{y ≥ 0 | ∑ i, y i g ≤ supply g}` at `x`, Farkas' lemma produces nonnegative multipliers
`(π, lam)` satisfying supply/nonnegativity complementary slackness and `c i g = π g - lam i g`. -/
theorem exists_polyhedralAllocation_kkt_multipliers [Fintype G] {x : I → G → ℝ}
    {supply : G → ℝ} {c : I → G → ℝ}
    (hno : ∀ d : I → G → ℝ,
      (∀ i g, x i g = 0 → 0 ≤ d i g) →
      (∀ g, ∑ i : I, x i g = supply g → ∑ i : I, d i g ≤ 0) →
      ∑ i : I, ∑ g : G, c i g * d i g ≤ 0) :
    ∃ (π : G → ℝ) (lam : I → G → ℝ),
      (∀ g : G, 0 ≤ π g) ∧
      (∀ (i : I) (g : G), 0 ≤ lam i g) ∧
      (∀ g : G, π g * ((∑ i : I, x i g) - supply g) = 0) ∧
      (∀ (i : I) (g : G), lam i g * x i g = 0) ∧
      ∀ (i : I) (g : G), c i g = π g - lam i g := by
  classical
  -- the supply rows `∑ i, d (i, g)` followed by the negated allocations `-d`
  let A : (I × G → ℝ) →ₗ[ℝ] G ⊕ I × G → ℝ :=
    LinearMap.pi <| Sum.elim (fun g => ∑ i, LinearMap.proj (i, g)) fun ig => -LinearMap.proj ig
  obtain ⟨μ, hμ0, hcs, hμ⟩ := exists_kkt_of_forall_tight_le A (b := Sum.elim supply 0)
    (z := fun ig => x ig.1 ig.2) (g := fun ig => c ig.1 ig.2) fun d hd => by
      simpa [dotProduct, Fintype.sum_prod_type] using hno (fun i g => d (i, g))
        (fun i g h0 => by simpa [A, h0] using hd (.inr (i, g)))
        fun g hg => by simpa [A, hg] using hd (.inl g)
  refine ⟨μ ∘ .inl, fun i g => μ (.inr (i, g)), fun g => hμ0 _, fun i g => hμ0 _,
    fun g => by simpa [A] using hcs (.inl g), fun i g => by simpa [A] using hcs (.inr (i, g)),
    fun i g => ?_⟩
  simpa [A, dotProduct, Fintype.sum_sum_type, Pi.single_apply, ite_and, sub_eq_add_neg]
    using (hμ (Pi.single (i, g) 1)).symm

/-- **Polyhedral allocation Farkas KKT extraction from Fréchet derivatives**: given a feasible
allocation `x` (`0 ≤ x`, `∑ i, x i g ≤ supply g`) maximizing `∑ i, φ i (y i)` over feasible `y`
satisfying an auxiliary condition `∀ i, y i ∈ S i` that holds eventually around `x i` within
`ℝ_+^G`, if each `φ i` has Fréchet derivative `D i` within `ℝ_+^G` at `x i`, then Farkas' lemma
produces nonnegative multipliers `(π, lam)` satisfying complementary slackness and
`D i (Pi.single g 1) = π g - lam i g`. -/
theorem exists_polyhedralAllocation_kkt_multipliers_of_hasFDerivWithinAt [Finite G] [DecidableEq G]
    {x : I → G → ℝ} {supply : G → ℝ}
    {φ : I → (G → ℝ) → ℝ} {D : I → (G → ℝ) →L[ℝ] ℝ} {S : I → Set (G → ℝ)}
    (hx_nn : ∀ i g, 0 ≤ x i g)
    (hx_sup : ∀ g, ∑ i : I, x i g ≤ supply g)
    (hD : ∀ i : I, HasFDerivWithinAt (φ i) (D i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i))
    (hS : ∀ i : I, ∀ᶠ b in 𝓝[{b : G → ℝ | ∀ g, 0 ≤ b g}] (x i), b ∈ S i)
    (hmax : ∀ y : I → G → ℝ, (∀ i g, 0 ≤ y i g) → (∀ g, ∑ i : I, y i g ≤ supply g) →
      (∀ i, y i ∈ S i) → ∑ i : I, φ i (y i) ≤ ∑ i : I, φ i (x i)) :
    ∃ (π : G → ℝ) (lam : I → G → ℝ),
      (∀ g : G, 0 ≤ π g) ∧
      (∀ (i : I) (g : G), 0 ≤ lam i g) ∧
      (∀ g : G, π g * ((∑ i : I, x i g) - supply g) = 0) ∧
      (∀ (i : I) (g : G), lam i g * x i g = 0) ∧
      ∀ (i : I) (g : G), D i (Pi.single g 1) = π g - lam i g := by
  have : Fintype G := Fintype.ofFinite G
  refine exists_polyhedralAllocation_kkt_multipliers (c := fun i g => D i (Pi.single g 1)) ?_
  intro d hd_nn hd_sup
  have hnn_ev : ∀ i : I, ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ g : G, 0 ≤ (x i + t • d i) g := fun i =>
    eventually_all.2 fun g => (eventually_add_mul_nonneg_nhdsGE (hx_nn i g) (hd_nn i g)).mono
      fun t ht => by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht
  have htend : ∀ i : I, Tendsto (fun t : ℝ => x i + t • d i)
      (𝓝[≥] (0 : ℝ)) (𝓝[{b : G → ℝ | ∀ g, 0 ≤ b g}] (x i)) := fun i =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.add ((continuous_id (X := ℝ)).smul continuous_const)).tendsto' 0 (x i)
        (by simp)).mono_left nhdsWithin_le_nhds) (hnn_ev i)
  have hmax_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      (∑ i : I, φ i (x i + t • d i)) ≤ ∑ i : I, φ i (x i + (0 : ℝ) • d i) := by
    filter_upwards [eventually_all.2 hnn_ev,
      eventually_all.2 fun g => (eventually_add_mul_le_nhdsGE (hx_sup g) (hd_sup g)).mono
        fun t ht => show ∑ i : I, (x i + t • d i) g ≤ supply g by
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
            ← mul_sum] using ht,
      eventually_all.2 fun i => (htend i).eventually (hS i)] with t h1 h2 h3
    simpa only [zero_smul, add_zero] using hmax (fun i => x i + t • d i) h1 h2 h3
  have hderiv_i : ∀ i : I, HasDerivWithinAt (fun t : ℝ => φ i (x i + t • d i))
      (D i (d i)) (Ici 0) 0 := fun i => by
    have hline : HasDerivWithinAt (fun t : ℝ => x i + t • d i) (d i) (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (d i)).const_add (x i)).hasDerivWithinAt
    simpa [Function.comp_def] using (HasFDerivWithinAt.comp_of_tendsto
      (f := fun t : ℝ => x i + t • d i) 0 (by simpa using hD i) hline.hasFDerivWithinAt
      (by simpa using htend i)).hasDerivWithinAt
  rw [← sum_congr rfl fun i _ => continuousLinearMap_apply_eq_sum (D i) (d i)]
  exact hasDerivWithinAt_nonpos_of_eventually_le
    (HasDerivWithinAt.fun_sum fun i _ => hderiv_i i) hmax_ev

/-- **Unconditional KKT existence for Eisenberg's convex program via Farkas' lemma**
([CodenottiVaradarajan2007], Section 6.2, p. 141): every maximizer `x` of `M.eisenbergObjective`
over `{y | M.IsPositiveUtilityAllocation y}` at which each `M.utility i` has Fréchet derivative
`L i` within `ℝ_+^G` admits nonnegative KKT multipliers `(π, lam)` satisfying `(6.2)`–`(6.4)`. -/
theorem exists_isEisenbergKKT_of_isMaxOn [Finite G] [DecidableEq G] {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ}
    (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x)
    (hL : ∀ i : I, HasFDerivWithinAt (M.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    ∃ (π : G → ℝ) (lam : I → G → ℝ), M.IsEisenbergKKT x L π lam := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨π, lam, hπ, hlam, hsup_cs, hnn_cs, hstat⟩ :=
    exists_polyhedralAllocation_kkt_multipliers_of_hasFDerivWithinAt hx.1.1 hx.1.2
      (fun i => ((Real.hasDerivAt_log (hx.2 i).ne').comp_hasFDerivWithinAt (x i) (hL i)).const_mul
        (M.budget i))
      (S := fun i => {b : G → ℝ | 0 < M.utility i b})
      (fun i => (hL i).continuousWithinAt.eventually (Ioi_mem_nhds (hx.2 i)))
      (fun y h1 h2 h3 => isMaxOn_iff.1 hmax y ⟨⟨h1, h2⟩, h3⟩)
  exact ⟨π, lam, hx, hL, hπ, hlam, hsup_cs, hnn_cs, fun i g => by
    simpa only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc] using hstat i g⟩

/-- **Eisenberg's Equilibrium Theorem (unconditional headline)** (Eisenberg 1961;
[CodenottiVaradarajan2007], Section 6.2, pp. 141–142): in a Fisher market with positive buyer
budgets and concave, positively homogeneous-of-degree-`1` utilities, any optimal solution `x` of
Eisenberg's convex program `max ∑ i, e_i log u_i(x_i)` over positive-utility feasible allocations
at which each `u_i` is differentiable within `ℝ_+^G` admits nonnegative prices `π` forming a Fisher
market equilibrium `(x, π)` with exact budget exhaustion `expenditure π (x i) = M.budget i`. -/
theorem exists_isEquilibrium_of_isMaxOn_eisenbergObjective [Fintype G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x)
    (hdiff : ∀ i : I, DifferentiableWithinAt ℝ (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    ∃ π : G → ℝ, M.IsEquilibrium x π ∧ ∀ i : I, expenditure π (x i) = M.budget i := by
  classical
  obtain ⟨π, _, hkkt⟩ := exists_isEisenbergKKT_of_isMaxOn hx hmax
    fun i => (hdiff i).hasFDerivWithinAt
  exact ⟨π, hkkt.isEquilibrium hbudget hconc hhom, hkkt.expenditure_eq_budget hhom⟩

/-- **Exact-clearing Eisenberg Equilibrium Theorem** ([CodenottiVaradarajan2007], Section 6.2,
p. 142): under the hypotheses of `exists_isEquilibrium_of_isMaxOn_eisenbergObjective` together with
a designated buyer `i₀` whose utility is monotone on `ℝ_+^G`, reassigning any zero-price surplus
yields an exact-clearing Fisher market equilibrium `(x', π)` (`∑ i, x' i g = M.supply g`). -/
theorem exists_isEquilibrium_exactClearing_of_isMaxOn_eisenbergObjective [Fintype G]
    {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (i₀ : I)
    (hmono : ∀ ⦃b₁ b₂ : G → ℝ⦄, (∀ g, 0 ≤ b₁ g) → (∀ g, b₁ g ≤ b₂ g) →
      M.utility i₀ b₁ ≤ M.utility i₀ b₂)
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x)
    (hdiff : ∀ i : I, DifferentiableWithinAt ℝ (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    ∃ (x' : I → G → ℝ) (π : G → ℝ),
      M.IsEquilibrium x' π ∧ ∀ g : G, ∑ i : I, x' i g = M.supply g := by
  classical
  obtain ⟨π, _, hkkt⟩ := exists_isEisenbergKKT_of_isMaxOn hx hmax
    fun i => (hdiff i).hasFDerivWithinAt
  obtain ⟨x', heq, hclr⟩ := hkkt.exists_isEquilibrium_exactClearing hbudget hconc hhom i₀ hmono
  exact ⟨x', π, heq, hclr⟩

/-- **Converse of Eisenberg's theorem**: in any Fisher market with positive budgets and positively
homogeneous degree-`1` utilities (no concavity or differentiability required), every
positive-utility equilibrium allocation `x` globally maximizes `M.eisenbergObjective` over all
positive-utility feasible allocations. -/
theorem IsEquilibrium.isMaxOn_eisenbergObjective [Fintype G] {M : FisherMarket I G}
    {x : I → G → ℝ} {π : G → ℝ} (heq : M.IsEquilibrium x π)
    (hbudget : ∀ i, 0 < M.budget i)
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (hpos : ∀ i, 0 < M.utility i (x i)) :
    IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x := by
  -- Homogeneity and demand optimality give `e_i * u_i(b) ≤ u_i(x_i) * (π · b)` for every `b ≥ 0`.
  have hbound : ∀ i b, (∀ g, 0 ≤ b g) →
      M.budget i * M.utility i b ≤ M.utility i (x i) * expenditure π b := fun i b hb => by
    have hdem := Market.mem_demandSet.1 (M.mem_demandSet.1 (heq.2.1 i))
    rcases (expenditure_nonneg heq.1 hb).eq_or_lt with h0 | hpos_b
    · rw [← h0, mul_zero]
      by_contra! hlt
      have hub : 0 < M.utility i b := pos_of_mul_pos_right hlt (hbudget i).le
      have hc : 0 < (M.utility i (x i) + 1) / M.utility i b := div_pos (by linarith [hpos i]) hub
      have hle := hdem.2 (((M.utility i (x i) + 1) / M.utility i b) • b)
        ⟨fun g => mul_nonneg hc.le (hb g), by
          simpa only [expenditure_smul_right, ← h0, mul_zero] using (hbudget i).le⟩
      rw [hhom i hb hc, div_mul_cancel₀ _ hub.ne'] at hle
      linarith
    · have hc : 0 < M.budget i / expenditure π b := div_pos (hbudget i) hpos_b
      have hle := hdem.2 ((M.budget i / expenditure π b) • b)
        ⟨fun g => mul_nonneg hc.le (hb g),
          by rw [expenditure_smul_right, div_mul_cancel₀ _ hpos_b.ne']⟩
      rwa [hhom i hb hc, div_mul_eq_mul_div, div_le_iff₀ hpos_b] at hle
  have hexp_eq (i : I) : expenditure π (x i) = M.budget i := by
    have hdem := Market.mem_demandSet.1 (M.mem_demandSet.1 (heq.2.1 i))
    exact le_antisymm hdem.1.2
      (le_of_mul_le_mul_left (by linarith [hbound i (x i) hdem.1.1]) (hpos i))
  have hsup_eq : expenditure π M.supply = M.totalBudget := by
    rw [expenditure_eq_sum, sum_congr rfl fun g _ => show π g * M.supply g =
      π g * ∑ i : I, x i g by linarith [heq.2.2.2 g], ← expenditure_eq_sum, expenditure_sum,
      M.totalBudget_eq_sum]
    exact sum_congr rfl fun i _ => hexp_eq i
  rw [isMaxOn_iff]
  intro y hy
  have hstep (i : I) : M.budget i * (Real.log (M.utility i (y i)) - Real.log (M.utility i (x i))) ≤
      expenditure π (y i) - M.budget i := by
    have h1 := Real.log_div (hy.2 i).ne' (hpos i).ne' ▸
      Real.log_le_sub_one_of_pos (div_pos (hy.2 i) (hpos i))
    have h2 := (mul_div_assoc' (M.budget i) ..).symm ▸
      (div_le_iff₀ (hpos i)).2 (mul_comm (M.utility i (x i)) _ ▸ hbound i (y i) (hy.1.1 i))
    nlinarith [hbudget i]
  have hsum_le := sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  simp only [mul_sub, sum_sub_distrib, ← M.totalBudget_eq_sum, ← hsup_eq] at hsum_le
  simp only [eisenbergObjective]; linarith [sum_expenditure_le heq.1 hy.1.2]

/-- **Full equivalence of Eisenberg's convex program** (Eisenberg 1961;
[CodenottiVaradarajan2007], Section 6.2, pp. 141–142): for a Fisher market with positive budgets,
concave positively homogeneous-of-degree-`1` utilities, and a positive-utility feasible allocation
`x` at which each `M.utility i` is differentiable within `ℝ_+^G`, `x` participates in a Fisher
market equilibrium `(x, π)` if and only if `x` maximizes `M.eisenbergObjective` over
`{y | M.IsPositiveUtilityAllocation y}`. -/
theorem exists_isEquilibrium_iff_isMaxOn_eisenbergObjective [Fintype G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hdiff : ∀ i : I, DifferentiableWithinAt ℝ (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    (∃ π : G → ℝ, M.IsEquilibrium x π) ↔
      IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x :=
  ⟨fun ⟨_, heq⟩ => heq.isMaxOn_eisenbergObjective hbudget hhom hx.2,
    fun hmax =>
      let ⟨π, heq, _⟩ :=
        exists_isEquilibrium_of_isMaxOn_eisenbergObjective hbudget hconc hhom hx hmax hdiff
      ⟨π, heq⟩⟩

end EisenbergProgram

end FisherMarket

/-! ### Concrete instances: Linear Fisher markets and CES Fisher markets -/

section Instances

variable {I G : Type*} [Fintype G]

/-- Linear utility `linearUtility v` is positively homogeneous of degree `1` on `ℝ_+^G`. -/
theorem isHomogeneousDegOne_linearUtility (v : G → ℝ) :
    IsHomogeneousDegOne (linearUtility v) := by
  intro b _ c _
  sum_ring [linearUtility_eq_sum, Pi.smul_apply]

/-- Linear utility `linearUtility v` is concave on `ℝ_+^G`. -/
theorem concaveOn_linearUtility (v : G → ℝ) :
    ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (linearUtility v) := by
  refine ⟨fun x hx y hy a b ha hb _ g => add_nonneg (mul_nonneg ha (hx g)) (mul_nonneg hb (hy g)),
    fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
  sum_ring [linearUtility_eq_sum, Pi.add_apply, Pi.smul_apply]

/-- Linear utility `linearUtility v` is Fréchet differentiable everywhere. -/
theorem differentiableAt_linearUtility (v b : G → ℝ) :
    DifferentiableAt ℝ (linearUtility v) b := by
  rw [show linearUtility v = fun x : G → ℝ => ∑ g : G, v g * x g from
    funext (linearUtility_eq_sum v)]
  exact DifferentiableAt.fun_sum fun g _ =>
    (differentiableAt_const (v g)).mul (differentiableAt_pi.1 differentiableAt_id g)

/-- On `LinearFisherMarket`, `toFisherMarket.eisenbergObjective` coincides with
`LinearFisherMarket.eisenbergGaleObjective`. -/
theorem LinearFisherMarket.toFisherMarket_eisenbergObjective [Fintype I]
    (M : LinearFisherMarket I G) (x : I → G → ℝ) :
    M.toFisherMarket.eisenbergObjective x = M.eisenbergGaleObjective x := by
  simp only [FisherMarket.eisenbergObjective_eq, LinearFisherMarket.eisenbergGaleObjective_eq,
    LinearFisherMarket.toFisherMarket_budget, LinearFisherMarket.toFisherMarket_utility,
    LinearFisherMarket.buyerUtility_eq]

/-- CES utility `cesUtility α ρ` (`α ≥ 0`, `ρ ≠ 0`) is positively homogeneous of degree `1`. -/
theorem isHomogeneousDegOne_cesUtility {α : G → ℝ} {ρ : ℝ}
    (hα : ∀ g, 0 ≤ α g) (hρ : ρ ≠ 0) :
    IsHomogeneousDegOne (cesUtility α ρ) :=
  fun _ hb _ hc => cesUtility_smul hα hρ hb hc

/-- Explicit Fréchet derivative of `cesUtility α ρ` at any strictly positive bundle `b > 0`
(`α > 0`, `ρ ≠ 0`). -/
theorem hasFDerivAt_cesUtility [Nonempty G] {α b : G → ℝ} {ρ : ℝ}
    (hα : ∀ g, 0 < α g) (hρ : ρ ≠ 0) (hb : ∀ g, 0 < b g) :
    HasFDerivAt (cesUtility α ρ)
      (((∑ k : G, α k * (b k) ^ ρ) ^ (1 / ρ - 1)) •
        ∑ g : G, (α g * (b g) ^ (ρ - 1)) • ContinuousLinearMap.proj (R := ℝ) g) b := by
  have hS_pos : 0 < ∑ k : G, α k * (b k) ^ ρ :=
    sum_pos (fun k _ => mul_pos (hα k) (Real.rpow_pos_of_pos (hb k) ρ)) univ_nonempty
  have hsum : HasFDerivAt (fun x : G → ℝ => ∑ g : G, α g * (x g) ^ ρ)
      (∑ g : G, (α g * (ρ * (b g) ^ (ρ - 1))) • ContinuousLinearMap.proj (R := ℝ) g) b :=
    HasFDerivAt.fun_sum fun g _ => by
      have hproj : HasFDerivAt (fun x : G → ℝ => x g) (ContinuousLinearMap.proj (R := ℝ) g) b :=
        hasFDerivAt_apply g b
      simpa only [Function.comp_def, smul_smul] using
        ((Real.hasDerivAt_rpow_const (Or.inl (hb g).ne')).comp_hasFDerivAt b hproj).const_mul (α g)
  have hev : cesUtility α ρ =ᶠ[𝓝 b] fun x : G → ℝ => (∑ g : G, α g * (x g) ^ ρ) ^ (1 / ρ) :=
    eventually_of_mem ((show IsOpen {x : G → ℝ | ∀ g, 0 < x g} by
      simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite fun g : G =>
        isOpen_lt continuous_const (continuous_apply g)).mem_nhds hb)
      fun _ hx => cesUtility_of_bundle_pos α ρ hx
  convert ((Real.hasDerivAt_rpow_const (Or.inl hS_pos.ne')).comp_hasFDerivAt b
    hsum).congr_of_eventuallyEq hev using 1
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_sum]
  exact sum_congr rfl fun g _ => by field_simp [hρ]

/-- **Automatic strict positivity of CES Eisenberg maximizers**: in a Fisher market with CES
utilities `cesUtility (α i) (ρ i)` (`α > 0`, `ρ < 1`, `ρ ≠ 0`), positive buyer budgets, and
positive good supplies, every maximizer `x` of `M.eisenbergObjective` over positive-utility feasible
allocations assigns strictly positive quantity `0 < x i g` of every good to every buyer. -/
theorem cesFisherMarket_pos_of_isMaxOn [Fintype I] {M : FisherMarket I G}
    {α : I → G → ℝ} {ρ : I → ℝ}
    (hutil : ∀ i, M.utility i = cesUtility (α i) (ρ i))
    (hα : ∀ i g, 0 < α i g) (hρ1 : ∀ i, ρ i < 1) (hρ0 : ∀ i, ρ i ≠ 0)
    (hbudget : ∀ i, 0 < M.budget i) (hsupply : ∀ g, 0 < M.supply g)
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x)
    (i₀ : I) (g₀ : G) :
    0 < x i₀ g₀ := by
  classical
  by_contra hnot
  have hx0 : x i₀ g₀ = 0 := le_antisymm (not_lt.1 hnot) (hx.1.1 i₀ g₀)
  rcases lt_or_gt_of_ne (hρ0 i₀) with hneg | hpos
  · exact (hx.2 i₀).ne'
      ((hutil i₀).symm ▸ cesUtility_of_neg_of_exists_nonpos (α i₀) hneg ⟨g₀, hx0.le⟩)
  -- For `0 < ρ i₀`, since `x i₀ g₀ = 0`, an extra bundle `z ≥ 0` raises buyer `i₀`'s term of the
  -- objective by at least `(e₀ / ρ₀) log (1 + α₀ (z g₀) ^ ρ₀ / U₀)`, of order `(z g₀) ^ ρ₀`.
  set U₀ : ℝ := ∑ g : G, α i₀ g * x i₀ g ^ ρ i₀ with hU₀_def
  have hux : M.utility i₀ (x i₀) = U₀ ^ (1 / ρ i₀) := by rw [hutil i₀, cesUtility_of_pos_exp hpos]
  have hU₀ : 0 < U₀ := (sum_nonneg fun g _ => mul_nonneg (hα i₀ g).le
    (Real.rpow_nonneg (hx.1.1 i₀ g) _)).lt_of_ne fun h =>
      (hx.2 i₀).ne' (by rw [hux, hU₀_def, ← h, Real.zero_rpow (one_div_pos.2 hpos).ne'])
  have hgain : ∀ z : G → ℝ, (∀ g, 0 ≤ z g) → 0 < M.utility i₀ (x i₀ + z) ∧
      M.budget i₀ / ρ i₀ * Real.log (1 + α i₀ g₀ * z g₀ ^ ρ i₀ / U₀) ≤
        M.budget i₀ * Real.log (M.utility i₀ (x i₀ + z)) -
          M.budget i₀ * Real.log (M.utility i₀ (x i₀)) := fun z hz => by
    refine ⟨(hx.2 i₀).trans_le (hutil i₀ ▸ cesUtility_mono (fun g => (hα i₀ g).le) (hρ0 i₀)
      (hx.1.1 i₀) fun g => le_add_of_nonneg_right (hz g)), ?_⟩
    have hw : 0 < U₀ + α i₀ g₀ * z g₀ ^ ρ i₀ :=
      add_pos_of_pos_of_nonneg hU₀ (mul_nonneg (hα i₀ g₀).le (Real.rpow_nonneg (hz g₀) _))
    have hle : U₀ + α i₀ g₀ * z g₀ ^ ρ i₀ ≤ ∑ g : G, α i₀ g * (x i₀ + z) g ^ ρ i₀ := by
      rw [hU₀_def, ← add_sum_erase _ _ (mem_univ g₀), ← add_sum_erase _ _ (mem_univ g₀)]
      simp only [Pi.add_apply, hx0, zero_add, Real.zero_rpow hpos.ne', mul_zero]; linarith
        [sum_le_sum fun g (_ : g ∈ univ.erase g₀) => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hx.1.1 i₀ g) (le_add_of_nonneg_right (hz g)) hpos.le) (hα i₀ g).le]
    rw [hux, hutil i₀, cesUtility_of_pos_exp hpos, Real.log_rpow hU₀,
      Real.log_rpow (hw.trans_le hle), one_add_div hU₀.ne', Real.log_div hw.ne' hU₀.ne']
    linear_combination mul_le_mul_of_nonneg_left (Real.log_le_log hw hle)
      (div_pos (hbudget i₀) hpos).le
  rcases (hx.1.2 g₀).eq_or_lt with hfull | hslack
  · -- Good `g₀` is fully allocated, so some buyer `i₁` holds `c = x i₁ g₀ > 0`. Move the fraction
    -- `t` of `x i₁` to `i₀`: by homogeneity `i₁` loses `e₁ log (1 - t) ≥ -2 e₁ t`, while
    -- `i₀` gains at least `2 K t ^ ρ₀`, which wins for small `t` since `ρ₀ < 1`.
    obtain ⟨i₁, -, hc⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
      (g := fun i => x i g₀) (by simpa [hfull] using hsupply g₀)
    have hne : i₁ ≠ i₀ := fun h => hc.ne' (h ▸ hx0)
    set A : ℝ := α i₀ g₀ * x i₁ g₀ ^ ρ i₀ / U₀
    have hA : 0 < A := div_pos (mul_pos (hα i₀ g₀) (Real.rpow_pos_of_pos hc _)) hU₀
    set K : ℝ := M.budget i₀ / ρ i₀ * (A / 3)
    have hsmall {p C : ℝ} (hp : 0 < p) (hC : 0 < C) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ p < C :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hp).eventually
        (gt_mem_nhds hC)
    obtain ⟨t, ⟨ht0, ht⟩, htA, htK⟩ :=
      (Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) <|
        (hsmall hpos (one_div_pos.2 hA)).and
          (hsmall (sub_pos.2 (hρ1 i₀))
            (div_pos (mul_pos (div_pos (hbudget i₀) hpos) (div_pos hA three_pos))
              (hbudget i₁)))).exists
    have h1t : 0 < 1 - t := by linarith
    have hsmul : x i₁ - t • x i₁ = (1 - t) • x i₁ := by rw [sub_smul, one_smul]
    have hu₁ : M.utility i₁ (x i₁ - t • x i₁) = (1 - t) * M.utility i₁ (x i₁) := by
      rw [hsmul, hutil i₁, cesUtility_smul (fun g => (hα i₁ g).le) (hρ0 i₁) (hx.1.1 i₁) h1t]
    obtain ⟨hu₀, hgain₀⟩ := hgain (t • x i₁) fun g => mul_nonneg ht0.le (hx.1.1 i₁ g)
    have hx' := hx.update (b := x i₁ - t • x i₁) (fun g => hsmul ▸ mul_nonneg h1t.le (hx.1.1 i₁ g))
      (hu₁ ▸ mul_pos h1t (hx.2 i₁)) fun g => (sum_le_sum fun j _ =>
        (update_le_self_iff.2 (sub_le_self (x i₁) (smul_nonneg ht0.le fun g => hx.1.1 i₁ g)) :
          Function.update x i₁ _ ≤ x) j g).trans (hx.1.2 g)
    have hy := hx'.update (b := x i₀ + t • x i₁)
      (fun g => add_nonneg (hx.1.1 i₀ g) (mul_nonneg ht0.le (hx.1.1 i₁ g))) hu₀ fun g => by
        rw [← Finset.sum_apply, congrFun (Fintype.sum_update_sub_add_eq x hne (t • x i₁)) g,
          Finset.sum_apply]
        exact hx.1.2 g
    have hobj := isMaxOn_iff.1 hmax _ hy
    rw [FisherMarket.eisenbergObjective_update, FisherMarket.eisenbergObjective_update,
      Function.update_of_ne hne.symm, hu₁, Real.log_mul h1t.ne' (hx.2 i₁).ne'] at hobj
    have hloss : -(2 * t) ≤ Real.log (1 - t) := by
      nlinarith [Real.one_sub_inv_le_log_of_pos h1t, inv_mul_cancel₀ h1t.ne']
    rw [show α i₀ g₀ * (t • x i₁) g₀ ^ ρ i₀ / U₀ = A * t ^ ρ i₀ by
      simp only [A, Pi.smul_apply, smul_eq_mul, Real.mul_rpow ht0.le hc.le]; ring] at hgain₀
    have hlog₀ := (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [(lt_div_iff₀' hA).1 htA] : A * t ^ ρ i₀ + 2 ≤ 3)).trans
        (Real.le_log_one_add_of_nonneg (by positivity))
    have hloss_lt : M.budget i₁ * t < K * t ^ ρ i₀ := by
      have h1 := mul_lt_mul_of_pos_right ((lt_div_iff₀' (hbudget i₁)).1 htK)
        (Real.rpow_pos_of_pos ht0 (ρ i₀))
      rwa [mul_assoc, ← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one] at h1
    linarith [mul_le_mul_of_nonneg_left hlog₀ (div_pos (hbudget i₀) hpos).le,
      mul_le_mul_of_nonneg_left hloss (hbudget i₁).le,
      show M.budget i₀ / ρ i₀ * (2 * (A * t ^ ρ i₀) / 3) = 2 * K * t ^ ρ i₀ by dsimp only [K]; ring]
  · -- Good `g₀` has unused supply `δ > 0`; giving it to `i₀` strictly raises the objective.
    set δ : ℝ := M.supply g₀ - ∑ i : I, x i g₀
    have hδ : 0 < δ := sub_pos.2 hslack
    have hz : ∀ g, 0 ≤ (Pi.single g₀ δ : G → ℝ) g := Pi.single_nonneg.2 hδ.le
    obtain ⟨hu₀, hgain₀⟩ := hgain _ hz
    have hy := hx.update (b := x i₀ + Pi.single g₀ δ) (fun g => add_nonneg (hx.1.1 i₀ g) (hz g))
      hu₀ fun g => by
        rw [sum_apply_update_of_mem (mem_univ i₀) (fun _ (v : G → ℝ) => v g)]
        by_cases hg : g = g₀ <;> simp [hg, δ] <;>
          linarith [hx.1.2 g, add_sum_erase univ (fun j => x j g) (mem_univ i₀)]
    have hobj := isMaxOn_iff.1 hmax _ hy
    rw [FisherMarket.eisenbergObjective_update] at hobj
    rw [Pi.single_eq_same] at hgain₀
    linarith [mul_pos (div_pos (hbudget i₀) hpos) (Real.log_pos (lt_add_of_pos_right 1
      (div_pos (mul_pos (hα i₀ g₀) (Real.rpow_pos_of_pos hδ (ρ i₀))) hU₀)))]

/-- **Unconditional CES Fisher Market Equilibrium via Eisenberg's Program**
([CodenottiVaradarajan2007], Section 6.2, pp. 141–142): in any Fisher market with CES utilities
`cesUtility (α i) (ρ i)` (`α > 0`, `ρ < 1`, `ρ ≠ 0`), positive budgets, and positive supplies,
every maximizer `x` of `M.eisenbergObjective` over positive-utility feasible allocations is
strictly positive and admits strictly positive prices `π` forming an exact-clearing Fisher market
equilibrium `(x, π)`. -/
theorem cesFisherMarket_exists_isEquilibrium_of_isMaxOn [Fintype I] [Nonempty I] [Nonempty G]
    {M : FisherMarket I G} {α : I → G → ℝ} {ρ : I → ℝ}
    (hutil : ∀ i, M.utility i = cesUtility (α i) (ρ i))
    (hα : ∀ i g, 0 < α i g) (hρ1 : ∀ i, ρ i < 1) (hρ0 : ∀ i, ρ i ≠ 0)
    (hbudget : ∀ i, 0 < M.budget i) (hsupply : ∀ g, 0 < M.supply g)
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x) :
    ∃ π : G → ℝ, (∀ g, 0 < π g) ∧ M.IsEquilibrium x π ∧ ∀ g : G, ∑ i : I, x i g = M.supply g := by
  classical
  have hx_pos : ∀ i g, 0 < x i g :=
    cesFisherMarket_pos_of_isMaxOn hutil hα hρ1 hρ0 hbudget hsupply hx hmax
  obtain ⟨π, lam, hkkt⟩ := FisherMarket.exists_isEisenbergKKT_of_isMaxOn hx hmax fun i =>
    (hutil i ▸ hasFDerivAt_cesUtility (hα i) (hρ0 i) (hx_pos i)).hasFDerivWithinAt
  have hπ_pos (g : G) : 0 < π g := by
    let i₀ : I := Classical.arbitrary I
    have hlam0 : lam i₀ g = 0 :=
      (mul_eq_zero.1 (hkkt.nonneg_slackness i₀ g)).resolve_right (hx_pos i₀ g).ne'
    have hstat := hkkt.stationarity i₀ g
    rw [hlam0, sub_zero] at hstat
    rw [← hstat]
    refine mul_pos (div_pos (hbudget i₀) (hx.2 i₀)) ?_
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    have hS_pos : 0 < ∑ k : G, α i₀ k * (x i₀ k) ^ (ρ i₀) :=
      sum_pos (fun k _ => mul_pos (hα i₀ k) (Real.rpow_pos_of_pos (hx_pos i₀ k) _)) univ_nonempty
    refine mul_pos (Real.rpow_pos_of_pos hS_pos _) ?_
    rw [Finset.sum_eq_single_of_mem g (mem_univ g) fun k _ hkg => by simp [Pi.single_eq_of_ne hkg],
      Pi.single_eq_same, mul_one]
    exact mul_pos (hα i₀ g) (Real.rpow_pos_of_pos (hx_pos i₀ g) _)
  have heq := hkkt.isEquilibrium hbudget
    (fun i => hutil i ▸ concaveOn_cesUtility (hα i) (hρ1 i).le (hρ0 i))
    (fun i => hutil i ▸ isHomogeneousDegOne_cesUtility (fun g => (hα i g).le) (hρ0 i))
  exact ⟨π, hπ_pos, heq, fun g => heq.sum_eq_supply_of_price_pos (hπ_pos g)⟩

end Instances

end Cslib.GameTheory.Market
