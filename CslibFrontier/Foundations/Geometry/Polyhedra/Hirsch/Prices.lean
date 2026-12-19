/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Contest

/-!
# Node price parameters, rigidity, and negative-cost selection

Combines cut-polyhedron dilation (`Dilation`) and bundled tournament contests (`Contest`) at a
single internal forest node in [OpenAI2026Hirsch]. Packages the global scale inequalities in
`Parameters`, the node-specific cut and offset data in `SampleData`, the feasibility conditions in
`SampleData.Prices`, and the local vertex rigidity hypotheses in `SampleData.Rigid`, then proves
`SampleData.Prices.select`, which produces a coordinate `l` whose cost lies in
`[-delta, -(3 * lam / 4)]`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Parameters`: scale constants and compatibility inequalities for a
  node's cut dilation, price floor, and contest bids.
* `Cslib.Polyhedra.Hirsch.Layer.SampleData`: node-specific cut family, target site, child shift,
  site offsets, and vertex-approximation witnesses.
* `Cslib.Polyhedra.Hirsch.Layer.SampleData.cost`, `Cslib.Polyhedra.Hirsch.Layer.SampleData.u`:
  scaled price-plus-child cost and site-shifted negative price vector used in contests.
* `Cslib.Polyhedra.Hirsch.Layer.SampleData.Locked`: predicate asserting that coordinate `l` belongs
  to a tight contest bid.
* `Cslib.Polyhedra.Hirsch.Layer.SampleData.Prices`,
  `Cslib.Polyhedra.Hirsch.Layer.SampleData.Rigid`: feasibility and local rigidity predicates on a
  state-price pair `(z, p)`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.SampleData.Prices.select`: any feasible and rigid pair `(z, p)`
  admits a label `l` with `-par.delta ≤ data.cost p l ≤ -(3 * par.lam / 4)`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Prices` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {L V : ℕ}

/-- Global numerical parameters and compatibility inequalities governing dilation, pricing, and
tournament contests for a bundle family `code`. -/
structure Parameters (code : Bundles L V) where
  /-- Cut-replacement upper ceiling `M` used by `Expanded` and `dilation`. -/
  M : ℝ
  /-- Upper threshold `sigma` separating small dilated coordinates from large ones. -/
  sigma : ℝ
  /-- Tight threshold `mu` below which rigid state coordinates `z l` are pinned. -/
  mu : ℝ
  /-- Price scaling factor `eps` converting between state/price units and cost units. -/
  eps : ℝ
  /-- Cost gap parameter `lam` controlling the forbidden band `(-(3 * lam / 4), lam]`. -/
  lam : ℝ
  /-- Target negative cost magnitude `delta` for selected child edges. -/
  delta : ℝ
  /-- Price floor parameter `K` (prices satisfy `-(K * eps) ≤ p l`). -/
  K : ℝ
  /-- Uniform upper bound `upper` on contest inputs `u p s l`. -/
  upper : ℝ
  /-- Uniform negative lower bound `lower` on member entries of any tight contest. -/
  lower : ℝ
  /-- Geometric discount factor `q` used in tournament contest bids. -/
  q : ℝ
  /-- Pinning tolerance `tau` passed to `Pinned` for the cut polyhedron. -/
  tau : ℝ
  /-- Positivity of the cut ceiling `M`. -/
  Mpos : 0 < M
  /-- Positivity of the threshold `sigma`. -/
  sigpos : 0 < sigma
  /-- Positivity of the threshold `mu`. -/
  mupos : 0 < mu
  /-- Positivity of the price scale `eps`. -/
  epos : 0 < eps
  /-- Positivity of the cost gap parameter `lam`. -/
  lpos : 0 < lam
  /-- Scale separation `lam ≤ delta / 4`. -/
  lsmall : lam ≤ delta / 4
  /-- Positivity of the floor parameter `K`. -/
  Kpos : 0 < K
  /-- Positivity of the contest input upper bound `upper`. -/
  upos : 0 < upper
  /-- Positivity of the contest discount factor `q`. -/
  qpos : 0 < q
  /-- Discount cap `q ≤ 1 / 2` needed for `score_le` and `Bundles.select`. -/
  qhalf : q ≤ 1 / 2
  /-- Small-tail condition `q * (2 * upper) ≤ delta / 2` for contest selection. -/
  qsmall : q * (2 * upper) ≤ delta / 2
  /-- Ensures the cost allowance `eps * lam / 4` does not exceed `mu`. -/
  floorSmall : eps * lam / 4 ≤ mu
  /-- Ensures the price floor magnitude `K * eps` is strictly below `2 * mu`. -/
  priceSmall : K * eps < 2 * mu
  /-- Ordering `mu ≤ tau` placing pinned state coordinates within tolerance `tau`. -/
  small : mu ≤ tau
  /-- Lower bound `-lower ≤ u l` on member coordinates of any tight contest with `u ≤ upper`. -/
  tight : ∀ (e : code.Contest) (u : Values V), (∀ l, u l ≤ upper) →
    code.bid q e u = 0 → ∀ l, code.member e l → -lower ≤ u l

variable {code : Bundles L V} (par : Parameters code)

/-- Local cut, site-offset, and vertex-approximation data at a probe for parameters `par`. -/
structure SampleData where
  /-- Finite set of cut vectors defining the local cut polyhedron `region cuts`. -/
  cuts : Finset (Values V)
  /-- Active site `site : Fin L` identified by every extreme point of `region cuts`. -/
  site : Fin L
  /-- Child shift term added in `cost p l = p l / eps + child`. -/
  child : ℝ
  /-- Per-site offset vector used to form the contest inputs `u p s l = offset s - p l / eps`. -/
  offset : Fin L → ℝ
  /-- Maximum allowed negative excursion `shift` for coordinates of `z`. -/
  shift : ℝ
  /-- Nonnegativity of `shift`. -/
  shiftPos : 0 ≤ shift
  /-- Small-shift condition `M * (V * shift) ≤ 1` ensuring `dilation M z ≤ 2`. -/
  shiftSmall : par.M * (V * shift) ≤ 1
  /-- Locates `offset site + child` in `[-delta, -delta / 2]`. -/
  current : -par.delta ≤ offset site + child ∧ offset site + child ≤ -par.delta / 2
  /-- Bounds `offset s + K` in `(0, upper]` for every site `s`. -/
  range : ∀ s, 0 < offset s + par.K ∧ offset s + par.K ≤ par.upper
  /-- Ensures coordinates with `cost p l ≤ lam / 4` satisfy `z l ≤ tau`. -/
  lowPrice : par.eps * (par.lam / 4 - child) + 3 * par.mu ≤ par.tau
  /-- Ensures locked coordinates at any site `s` satisfy `z l ≤ tau`. -/
  tightPrice : ∀ s, par.eps * (offset s + par.lower) + 3 * par.mu ≤ par.tau
  /-- Every cut coordinate is bounded above by `par.M`. -/
  bounded : ∀ c ∈ cuts, ∀ l, c l ≤ par.M
  /-- Every extreme point of `region cuts` identifies `site` in `code`. -/
  identifies : ∀ y ∈ (region cuts).body.extremePoints ℝ, code.Identifies site y
  /-- Vertex-approximation witness: every `tau`-pinned point of `region cuts` is near an extreme
point `y` zeroing all coordinates `≤ tau` and vanishing only where `x l < sigma / 2`. -/
  near : ∀ x ∈ (region cuts).body, Pinned cuts x par.tau →
    ∃ y ∈ (region cuts).body.extremePoints ℝ,
      (∀ l, x l ≤ par.tau → y l = 0) ∧ ∀ l, y l = 0 → x l < par.sigma / 2

namespace SampleData

variable {par} (data : SampleData par)

/-- Effective edge cost `p l / par.eps + data.child` associated with coordinate `l`. -/
def cost (p : Values V) (l : Fin V) := p l / par.eps + data.child

/-- Contest input `data.offset s - p l / par.eps` at site `s` and coordinate `l`. -/
def u (p : Values V) (s : Fin L) (l : Fin V) := data.offset s - p l / par.eps

/-- Coordinate `l` is locked at price vector `p` if it belongs to some tight contest bid. -/
def Locked (p : Values V) (l : Fin V) : Prop :=
  ∃ e, code.member e l ∧ code.bid par.q e (data.u p e.1) = 0

/-- Feasibility conditions on a state-price pair `(z, p)` at a node with data `data`. -/
structure Prices (z p : Values V) : Prop where
  /-- Lower bound `-data.shift ≤ z l` on every state coordinate. -/
  lower : ∀ l, -data.shift ≤ z l
  /-- Satisfaction of all masked cuts `Expanded data.cuts par.M z`. -/
  coarse : Expanded data.cuts par.M z
  /-- Lower floor `-(par.K * par.eps) ≤ p l` on every price coordinate. -/
  floor : ∀ l, -(par.K * par.eps) ≤ p l
  /-- Coupling inequality `z l - 3 * par.mu ≤ p l` linking state and price coordinates. -/
  link : ∀ l, z l - 3 * par.mu ≤ p l
  /-- Nonpositivity of all tournament contest bids `code.bid par.q e (data.u p e.1) ≤ 0`. -/
  contests : ∀ e, code.bid par.q e (data.u p e.1) ≤ 0

/-- Local vertex rigidity hypotheses on `(z, p)` implying pinning and band separation. -/
structure Rigid (z p : Values V) : Prop where
  /-- Any direction vanishing on small `z`, low-cost, and locked coordinates, as well as on tight
masked cuts, must be zero. -/
  pin : ∀ dir : Values V, (∀ l, z l ≤ par.mu → dir l = 0) →
    (∀ l, data.cost p l ≤ par.lam / 4 → dir l = 0) →
    (∀ l, data.Locked p l → dir l = 0) →
    (∀ c ∈ data.cuts, ∀ mask, dot (replace par.M c mask) z = 1 →
      dot (replace par.M c mask) dir = 0) →
    dir = 0
  /-- Dichotomy on state coordinates: `z l < par.sigma` forces `z l ≤ par.mu`. -/
  first : ∀ l, z l < par.sigma → z l ≤ par.mu
  /-- Dichotomy on costs: `-(3 * par.lam / 4) < data.cost p l` forces `par.lam < data.cost p l`. -/
  second : ∀ l, -(3 * par.lam / 4) < data.cost p l → par.lam < data.cost p l
  /-- Any coordinate with `z l ≤ par.mu` and `par.lam < data.cost p l` must be locked. -/
  price : ∀ l, z l ≤ par.mu → par.lam < data.cost p l → data.Locked p l

variable {data} {z p : Values V}

/-- Price feasibility implies `data.u p s l ≤ par.upper` for every site `s` and coordinate `l`. -/
private theorem Prices.upper (hf : data.Prices z p) (s : Fin L) (l : Fin V)
    : data.u p s l ≤ par.upper := by
  have hh : -par.K ≤ p l / par.eps := (le_div_iff₀ par.epos).mpr (by simpa using hf.floor l)
  unfold u
  linarith [(data.range s).2]

/-- Any locked coordinate of a feasible pair `(z, p)` satisfies `z l ≤ par.tau`. -/
private theorem Prices.locked (hf : data.Prices z p) {l : Fin V} (hl : data.Locked p l) :
    z l ≤ par.tau := by
  obtain ⟨e, hm, he⟩ := hl
  have hu := par.tight e _ (hf.upper e.1) he l hm
  unfold u at hu
  have hh : p l / par.eps ≤ data.offset e.1 + par.lower := by linarith
  linarith [(div_le_iff₀ par.epos).mp hh, hf.link l, data.tightPrice e.1]

/-- A feasible and rigid pair `(z, p)` yields a `tau`-pinned dilated point `scaled par.M z`. -/
private theorem Prices.pinned (hf : data.Prices z p) (hr : data.Rigid z p) :
    Pinned data.cuts (scaled par.M z) par.tau := by
  apply expanded_pinned par.Mpos.le data.bounded hf.coarse (par.mupos.le.trans par.small)
  intro dir hs ha
  refine hr.pin dir (fun l hl => hs l (hl.trans par.small)) ?_ (fun l hl => hs l (hf.locked hl)) ha
  intro l hl
  unfold cost at hl
  have hh : p l / par.eps ≤ par.lam / 4 - data.child := by linarith
  exact hs l (by linarith [(div_le_iff₀ par.epos).mp hh, hf.link l, data.lowPrice])

/-- Any feasible and rigid pair `(z, p)` admits a coordinate `l` whose cost lies in
`[-par.delta, -(3 * par.lam / 4)]`. -/
theorem Prices.select (hf : data.Prices z p) (hr : data.Rigid z p) :
    ∃ l, -par.delta ≤ data.cost p l ∧ data.cost p l ≤ -(3 * par.lam / 4) := by
  have hd := dilation_two par.Mpos.le data.shiftPos hf.lower data.shiftSmall
  have hv := (expanded_iff par.Mpos.le data.bounded).mp hf.coarse
  obtain ⟨y, hy, hsmall, hzero⟩ := data.near _ hv (hf.pinned hr)
  have ht : ∀ e, code.bid par.q e (data.u p e.1) = 0 → ∀ l, code.member e l → y l = 0 := by
    intro e he l hm
    apply hsmall l
    by_contra! hn
    exact (hf.locked ⟨e, hm, he⟩).not_gt
      (scaled_large par.Mpos.le (par.mupos.le.trans par.small) hn)
  obtain ⟨l, hl, hu, hs⟩ :=
    code.select (data.identifies y hy) par.qpos par.qhalf par.upos.le par.qsmall
    (data.u p) hf.upper hf.contests ht
  have he : data.u p data.site l + data.cost p l = data.offset data.site + data.child := by
    unfold u cost
    ring
  refine ⟨l, by linarith [data.current.1], ?_⟩
  by_contra! hn
  have hp := hr.second l hn
  have hz := hr.first l (scaled_small par.Mpos.le hd (hzero l hl))
  obtain ⟨e, hm, ht⟩ := hr.price l hz hp
  exact (hs (by linarith [data.current.2, par.lpos]) e hm).ne ht

end SampleData
end Cslib.Polyhedra.Hirsch.Layer
