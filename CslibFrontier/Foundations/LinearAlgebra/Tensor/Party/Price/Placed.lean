/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Spectrum
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import CslibFrontier.Tactic.RealLog

/-!
# Prices of tensors placed in a space

A *priced space* (`Cslib.PartyTensor.PricedSpace`) is a pseudometric space `X` with, for every
finite family `z` of points, a spectral point `φ_z` on the tensors whose party `p` is placed at
`z p` and a scale `D_z ≥ 0`. The *price* of such a tensor is `H(t; z) = D_z log φ_z(t)`
(`Cslib.PartyTensor.PricedSpace.price`). Two axioms tie the placements together:

* prices are unchanged by grouping legs and by adding legs with one-dimensional slots:
  `H(push π t; z) = H(t; z ∘ π)` (`PricedSpace.price_push`);
* a wire costs at most its length: `D_z` times the wire exponent of two parties is at most the
  distance of their points (`PricedSpace.wire_le`).

The model for these prices is [OpenAI2026HamiltonianPermanent, Section 2.1]. Its price on
a finite set `A` of positive diameter is `δ(A) log φ_A`, with wire prices equal to the
distances. Here a spectral point is a multiplicative upper functional with cover subadditivity.
The placements are pseudometric and the real-valued price of a zero array is zero, by
`Real.log_zero`. The manuscript uses direct-sum additivity, metric sites and price `-∞` for a
zero tensor. Nonnegative scales allow the diagonal rate of single-site placements to be zero.

The labels (P1)–(P3) follow [Anonymous2026MonotoneCNF, Section 4.1]. The rules (P1) follow
from the axioms of spectral points. A restriction does not raise
the price (`PricedSpace.price_le_of_le`), prices add on products (`PricedSpace.price_mul`), and a
nonzero tensor with all its legs at one point has price zero (`PricedSpace.price_const`). The
transport bound (P2) of [OpenAI2026HamiltonianPermanent, Lemma 2.1, Equation (2.1)],
`|H(t; z) - H(t; z')| ≤ ∑ p, d(z p, z' p) log q_p` for local dimensions `q_p`, follows by the
paper's proof (`PricedSpace.transport`): place the legs at both families at once and move each leg
along a wire of its dimension (`Cslib.PartyTensor.SpectralPoint.apply_push_le`). The cover bound
`PricedSpace.price_le_of_coveredBy` gives the charge of Equation (2.2), rule (P3), with the
abstract placement scale `D_z`. The spectral-space construction specializes this bound to the
diagonal rate of the occupied sites. The module `Price.Closed` proves that price sublevels
are Zariski closed. The priced-cone instance of [Anonymous2026MonotoneCNF, Section 4.2]
remains open in #8623.

The *weighted price* of a tensor with real weights on the letters of its legs
[OpenAI2026HamiltonianPermanent, Equation (11.1)] is the supremum over `h ≥ 1` and the weights
`w` of `(H([t^{⊗h}]_w; z) + ∑ p, w p) / h`, where the *sector* `[t^{⊗h}]_w` projects each leg of
the grouped power onto the words of weight `w p` (`PartyTensor.sector`,
`PricedSpace.weightedPrice`). Zero sectors are left out, and the supremum is taken in `EReal`.

## Main definitions

* `Cslib.PartyTensor.PricedSpace`: spectral points and scales on the finite families of points of
  a space.
* `Cslib.PartyTensor.PricedSpace.price`: the price of a placed tensor.
* `Cslib.PartyTensor.sector`: a sector of a grouped power.
* `Cslib.PartyTensor.PricedSpace.weightedPrice`: the weighted price.

## Main results

* `Cslib.PartyTensor.PricedSpace.price_push`, `PricedSpace.price_le_of_le`,
  `PricedSpace.price_mul`, `PricedSpace.price_const`: the rules (P1).
* `Cslib.PartyTensor.PricedSpace.transport` gives the transport bound (P2) in priced spaces.
* `Cslib.PartyTensor.PricedSpace.price_le_of_coveredBy` gives the cover bound with the placement's
  abstract scale, after [OpenAI2026HamiltonianPermanent, Lemma 2.1, Equation (2.2)].
* `Cslib.PartyTensor.PricedSpace.price_le_card_log`: a nonzero tensor at points within distance
  one of a single point costs at most the logarithms of its local dimensions.
* `Cslib.PartyTensor.PricedSpace.le_weightedPrice`: each nonzero sector bounds the weighted price
  from below; `PricedSpace.weightedPrice_ne_bot`: so does each nonzero entry.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 2.1, Lemma 2.1
  and Equation (11.1)][OpenAI2026HamiltonianPermanent]
* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 4][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.PartyTensor

open Finset

/-- A *priced space*: a pseudometric space with a spectral point and a scale for each finite family
of points, whose prices `scale z * log (point z t)` are unchanged by grouping legs and adding legs
with one-dimensional slots, and in which a wire costs at most its length. The scale is nonnegative
for every placement. In the model of [OpenAI2026HamiltonianPermanent, Section 2.1], the scale is
the diagonal rate of the occupied sites, and the wire prices equal the distances. -/
structure PricedSpace (K : Type*) [Field K] (X : Type*) [PseudoMetricSpace X] where
  /-- The spectral point on the tensors placed at a finite family of points. -/
  point : ∀ {I : Type} [Fintype I] [DecidableEq I], (I → X) → SpectralPoint K I
  /-- The scale `D_z` of the prices at a finite family of points. -/
  scale : ∀ {I : Type} [Fintype I] [DecidableEq I], (I → X) → ℝ
  /-- The scale may vanish, as it does for a spectral placement at a single site. -/
  scale_nonneg : ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → X), 0 ≤ scale z
  /-- **Grouping.** Giving the legs of `t` to the parties `π` and placing the parties at `z` costs
  what placing the legs at `z ∘ π` costs: legs at one point are grouped, and parties with no leg
  carry one-dimensional slots. -/
  price_push' : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (z : I → X) (π : J → I) (t : PartyTensor K J),
    scale z * Real.log (point z (push π t)) = scale (z ∘ π) * Real.log (point (z ∘ π) t)
  /-- **Wires cost at most their length**: the scale times the wire exponent of two parties is at
  most the distance of their points. -/
  wire_le : ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (a b : I),
    scale z * (point z).wireExponent a b ≤ dist (z a) (z b)

open Classical in
/-- The *sector* `[t^{⊗h}]_w` of the `h`-th grouped power of `t`, for weights `wt` on the letters
of the legs: each leg `p` projected onto the words of weight `w p`, the weight of a word being the
sum of the weights of its letters. -/
@[expose] noncomputable def sector {K : Type*} [CommSemiring K] {I : Type} (t : PartyTensor K I)
    (wt : ∀ p, t.Index p → ℝ) (h : ℕ) (w : I → ℝ) : PartyTensor K I :=
  (t ^ h).withEntry fun x =>
    if ∀ p, ∑ e : Fin h, wt p (x p e) = w p then (t ^ h).entry x else 0

-- Even with no parties, a nonzero entry has a reciprocal that produces a restriction of unit value.
private theorem UpperFunctional.pos_of_entry_ne_zero {K : Type*} {I : Type} [Field K] [Fintype I]
    [DecidableEq I] (F : UpperFunctional K I) {t : PartyTensor K I} {y : ∀ p, t.Index p}
    (hy : t.entry y ≠ 0) : 0 < F t :=
  pos_of_mul_pos_left (zero_lt_one.trans_le <| F.map_one ▸ F.le_mul
    (u := t.withEntry fun _ => (t.entry y)⁻¹)
    (le_of_entry_eq (fun p _ => (y p, y p)) fun _ => (mul_inv_cancel₀ hy).symm)) (F.nonneg _)

namespace PricedSpace

variable {K : Type*} [Field K] {X : Type*} [PseudoMetricSpace X] (P : PricedSpace K X)
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The *price* `H(t; z) = D_z log φ_z(t)` of a tensor whose party `p` is placed at `z p`. -/
@[expose] noncomputable def price (z : I → X) (t : PartyTensor K I) : ℝ :=
  P.scale z * Real.log (P.point z t)

/-- **Grouping** legs at their points, or adding legs with one-dimensional slots, does not change
the price. -/
theorem price_push (z : I → X) (π : J → I) (t : PartyTensor K J) :
    P.price z (push π t) = P.price (z ∘ π) t :=
  P.price_push' z π t

/-- Moving the legs one way: the price at `z` is at most the price at `z'` plus the transport
cost. The legs of `t` are placed at both families at once, on the parties `I ⊕ I`, and each leg is
moved along a wire of its dimension (`Cslib.PartyTensor.SpectralPoint.apply_push_le`). -/
private theorem price_le_price_add (z z' : I → X) (t : PartyTensor K I) {y : ∀ p, t.Index p}
    (hy : t.entry y ≠ 0) :
    P.price z t ≤ P.price z' t + ∑ p, dist (z p) (z' p) * Real.log (Fintype.card (t.Index p)) := by
  set F := P.point (Sum.elim z z')
  have hleft := F.toUpperFunctional.pos_of_entry_ne_zero (push_entry_ne_zero Sum.inl hy)
  have hright := F.toUpperFunctional.pos_of_entry_ne_zero (push_entry_ne_zero Sum.inr hy)
  have hq (p : I) : (1 : ℝ) ≤ Fintype.card (t.Index p) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨y p⟩
  have hlog := Real.log_le_log hleft (F.apply_push_le Sum.inl Sum.inr t)
  rw [Real.log_mul (Finset.prod_pos fun p _ =>
        Real.rpow_pos_of_pos (zero_lt_one.trans_le (hq p)) _).ne' hright.ne',
      Real.log_prod fun p _ => (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hq p)) _).ne'] at hlog
  simp only [Real.log_rpow (zero_lt_one.trans_le (hq _))] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (P.scale_nonneg (Sum.elim z z'))
  rw [mul_add, Finset.mul_sum, add_comm, ← price, ← price, P.price_push, P.price_push,
    Sum.elim_comp_inl, Sum.elim_comp_inr] at hmul
  refine hmul.trans ?_
  simp only [← mul_assoc]
  gcongr with p
  exact P.wire_le (Sum.elim z z') (Sum.inl p) (Sum.inr p)

/-- **Transport** (P2) [OpenAI2026HamiltonianPermanent, Lemma 2.1], in priced spaces: moving the
legs of a nonzero tensor changes its price by at most the distances moved times the logarithms of
the local dimensions. -/
theorem transport (z z' : I → X) (t : PartyTensor K I) {y : ∀ p, t.Index p}
    (hy : t.entry y ≠ 0) :
    |P.price z t - P.price z' t| ≤
      ∑ p, dist (z p) (z' p) * Real.log (Fintype.card (t.Index p)) :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (P.price_le_price_add z z' t hy),
    sub_le_iff_le_add'.mpr (by simpa only [dist_comm] using P.price_le_price_add z' z t hy)⟩

/-- **(P1), restrictions.** A nonzero restriction of a tensor costs at most the tensor. -/
theorem price_le_of_le (z : I → X) {s t : PartyTensor K I} (hst : s ≤ t)
    {y : ∀ p, s.Index p} (hs : s.entry y ≠ 0) : P.price z s ≤ P.price z t :=
  mul_le_mul_of_nonneg_left (Real.log_le_log
    ((P.point z).toUpperFunctional.pos_of_entry_ne_zero hs)
    ((P.point z).toUpperFunctional.monotone hst)) (P.scale_nonneg z)

/-- **(P1), products.** Prices add on products of nonzero tensors. -/
theorem price_mul (z : I → X) {s t : PartyTensor K I} {y : ∀ p, s.Index p}
    {y' : ∀ p, t.Index p} (hs : s.entry y ≠ 0) (ht : t.entry y' ≠ 0) :
    P.price z (s * t) = P.price z s + P.price z t := by
  have hleft := (P.point z).toUpperFunctional.pos_of_entry_ne_zero hs
  have hright := (P.point z).toUpperFunctional.pos_of_entry_ne_zero ht
  rw [price, price, price, (P.point z).map_mul s t, Real.log_mul hleft.ne' hright.ne', mul_add]

/-- Prices add on products of families of nonzero tensors. -/
theorem price_prod {κ : Type} [Fintype κ] [DecidableEq κ] (z : I → X)
    (b : κ → PartyTensor K I) (hb : ∀ k, ∃ y, (b k).entry y ≠ 0) :
    P.price z (prod b) = ∑ k, P.price z (b k) := by
  simp only [price, (P.point z).map_prod, mul_sum, Real.log_prod fun k _ =>
    (hb k).elim fun _ hy => ((P.point z).toUpperFunctional.pos_of_entry_ne_zero hy).ne']

/-- Mutually restricting tensors have the same price. -/
theorem price_congr (z : I → X) {s t : PartyTensor K I} (h : AntisymmRel (· ≤ ·) s t) :
    P.price z s = P.price z t := by
  rw [price, price, (P.point z).toUpperFunctional.congr h]

/-- The price of a power. -/
theorem price_pow (z : I → X) (t : PartyTensor K I) (h : ℕ) :
    P.price z (t ^ h) = h * P.price z t := by
  rw [price, price, (P.point z).map_pow, Real.log_pow, mul_left_comm]

/-- **(P1), one point.** A nonzero tensor with all its legs at one point has price zero: grouped at
one party, it has spectral value `1`. -/
theorem price_const (z₀ : X) {t : PartyTensor K I} {y : ∀ p, t.Index p} (h : t.entry y ≠ 0) :
    P.price (fun _ => z₀) t = 0 := by
  have h1 : P.point (fun _ : Unit => z₀) (push (fun _ : I => ()) t) = 1 :=
    le_antisymm ((P.point _).toUpperFunctional.push_const_le () t)
      ((P.point _).toUpperFunctional.one_le (push_entry_ne_zero (fun _ : I => ()) h))
  exact (P.price_push (fun _ : Unit => z₀) (fun _ : I => ()) t).symm.trans <| by
    rw [price, h1, Real.log_one, mul_zero]

/-- A nonzero tensor whose parties are placed within distance one of a single point costs at most
the sum of the logarithms of its local dimensions: (P1) at that point, then (P2). -/
theorem price_le_card_log (z : I → X) (o : X) (hz : ∀ p, dist (z p) o ≤ 1)
    {t : PartyTensor K I} {y : ∀ p, t.Index p} (h : t.entry y ≠ 0) :
    P.price z t ≤ ∑ p, Real.log (Fintype.card (t.Index p)) := by
  have hle : P.price z t ≤ ∑ p, dist (z p) o * Real.log (Fintype.card (t.Index p)) := by
    simpa [P.price_const o h] using (le_abs_self _).trans (P.transport z (fun _ => o) t h)
  refine hle.trans (Finset.sum_le_sum fun p _ => mul_le_of_le_one_left
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos_iff.2 ⟨y p⟩)) (hz p))

/-- A cover of a nonzero tensor by `L` tensors, each zero or of price at most `c`, costs
at most `c + D_z log L` at the placement's scale `D_z`. This is the abstract-scale form of
[OpenAI2026HamiltonianPermanent, Lemma 2.1, Equation (2.2)], rule (P3) of
[Anonymous2026MonotoneCNF, Section 4.1]. -/
theorem price_le_of_coveredBy (z : I → X) {L : ℕ} {s : PartyTensor K I}
    {b : Fin L → PartyTensor K I} (hs : s.CoveredBy b) {y : ∀ p, s.Index p} (hy : s.entry y ≠ 0)
    {c : ℝ} (hb : ∀ k, (∀ x, (b k).entry x = 0) ∨ P.price z (b k) ≤ c) :
    P.price z s ≤ c + P.scale z * Real.log L := by
  simp only [price] at hb ⊢
  rcases (P.scale_nonneg z).eq_or_lt with h0 | hrpos
  · obtain ⟨k, x, hx⟩ := hs.exists_entry_ne_zero hy
    simpa [← h0] using (hb k).resolve_left fun h => hx (h x)
  have hF (k : Fin L) : P.point z (b k) ≤ Real.exp (c / P.scale z) := by
    by_cases hp : 0 < P.point z (b k)
    · have hk := (hb k).resolve_left fun h => hp.ne' ((P.point z).toUpperFunctional.eq_zero h)
      real_log [hk]
    · exact (not_lt.1 hp).trans (Real.exp_pos _).le
  have hbound : P.point z s ≤ L * Real.exp (c / P.scale z) :=
    ((P.point z).le_sum s b hs).trans <| by
      simpa using Finset.sum_le_sum fun k (_ : k ∈ univ) => hF k
  have hpos := (P.point z).toUpperFunctional.pos_of_entry_ne_zero hy
  have hL : (0 : ℝ) < L := pos_of_mul_pos_left (hpos.trans_le hbound) (Real.exp_pos _).le
  real_log [hbound]

/-- The *weighted price* of `t` with weights `wt` on the letters of its legs, placed at `z`
[OpenAI2026HamiltonianPermanent, Equation (11.1)]: the supremum over `h ≥ 1` and `w` of
`(H([t^{⊗h}]_w; z) + ∑ p, w p) / h`, over the nonzero sectors. -/
noncomputable def weightedPrice (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) :
    EReal :=
  ⨆ (h : ℕ) (_ : 1 ≤ h) (w : I → ℝ) (_ : ∃ x, (t.sector wt h w).entry x ≠ 0),
    (((P.price z (t.sector wt h w) + ∑ p, w p) / h : ℝ) : EReal)

/-- A weighted price is bounded above exactly when every nonzero sector has that bound
after normalization. -/
theorem weightedPrice_le_iff (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ)
    {b : EReal} :
    P.weightedPrice z t wt ≤ b ↔ ∀ h : ℕ, 1 ≤ h → ∀ w : I → ℝ,
      (∃ x, (t.sector wt h w).entry x ≠ 0) →
        (((P.price z (t.sector wt h w) + ∑ p, w p) / h : ℝ) : EReal) ≤ b := by
  simp only [weightedPrice, iSup_le_iff]

/-- Each nonzero sector bounds the weighted price from below. -/
theorem le_weightedPrice (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) {h : ℕ}
    (hh : 1 ≤ h) (w : I → ℝ) {x} (hx : (t.sector wt h w).entry x ≠ 0) :
    (((P.price z (t.sector wt h w) + ∑ p, w p) / h : ℝ) : EReal) ≤ P.weightedPrice z t wt :=
  le_iSup_of_le h <| le_iSup_of_le hh <| le_iSup_of_le w <| le_iSup_of_le ⟨x, hx⟩ le_rfl

/-- A tensor with a nonzero entry has a weighted price above `⊥`: its sector of `h = 1` at the
weights of that entry is nonzero. -/
theorem weightedPrice_ne_bot (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ)
    {x : ∀ p, t.Index p} (hx : t.entry x ≠ 0) : P.weightedPrice z t wt ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) <|
    P.le_weightedPrice z t wt le_rfl (fun p => wt p (x p)) (x := fun p _ => x p) <| by
      simpa only [sector, withEntry_entry, Fin.sum_univ_one, implies_true, ↓reduceIte,
        HPow.hPow, Pow.pow, prod_entry, Fin.prod_univ_one] using hx

end PricedSpace

end Cslib.PartyTensor
