/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.NoPorts
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ConeSources
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.AllCharacteristics
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FieldPriceClass
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.SpectralConvexity
import CslibFrontier.Foundations.Analysis.Normed.PiLpDist
import CslibFrontier.Foundations.Geometry.FiniteHilbertCoordinates
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.EuclideanSiteCone
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.RelativePatch
import CslibFrontier.Probability.LampChart.ProductTheorem

/-!
# The incidence-graph 2-CNF over an infinite field without library ports

`Cslib.PartyTensor.HasPorts K` is the library's ports test over one field `K`: regular graphs are
tested against the binary-wire exponents of multiplicative upper functionals over `K`
(`Cslib.PartyTensor.SpectralPoint`). The case split of
[Anonymous, Theorem 1][Anonymous2026MonotoneCNF] is on ports of a characteristic
[OpenAI, Section 2.2][OpenAI2026HamiltonianPermanent], defined with spectral points additive on
direct sums. Library ports give the source's ports
(`CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/CharacteristicPorts.lean`), but the
converse is not known, so `¬HasPorts K` is not the source's no-ports premise. The results here are
native field-level versions, under `¬HasPorts K`, of the comparison of
[Anonymous, Section 9][Anonymous2026MonotoneCNF] and of the circuit bound that follows from it.

If an infinite field `K` has no library field ports, the no-ports dictionary bound holds over `K`
(`Cslib.Circuits.noPortsDictionaryBound_of_not_hasPorts`). The class of complete CAT(0) spaces
whose distances are library prices over `K` (`Cslib.PartyTensor.fieldPriceClass`) then has no ports,
so by the product theorem [OpenAI, Theorem 6.1][OpenAI2026HamiltonianPermanent] it contains a lamp
class: a class without ports closed under finite `ℓ²` products, with lamp sources. Each member of
the lamp class, padded with spare Hilbert coordinates, has prices over `K`: every finite set of its
points is isometric to points of a finite product in the class, with a nontrivial member of the
class rescaled for the Hilbert coordinates. On the padded cone of a member, these prices give a
spectral space with homogeneous and convex prices whose rate satisfies the diagonal rate axioms, so
`Cslib.Circuits.noPortsDictionaryBound_of_coneRealizations` applies.

With `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bounds`, this gives a field-level
`2 ^ (N ^ δ)` bound, with [Anonymous, Theorem 1][Anonymous2026MonotoneCNF] as context: if an
infinite field `K` has no library field ports, syntactically multilinear circuits for the
incidence-graph 2-CNF on `N` bits, over any subfield of `K`, need `2 ^ (N ^ δ)` gates
(`Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_not_hasPorts`). Here `δ` depends on the pair
of fields, where Theorem 1 takes one `δ` for each characteristic; the explicit exponent
`α / (6 + 3α)` of Theorem 1 is not reached; the circuits use the arithmetic basis of addition,
multiplication and constants (`Cslib.Circuits.arithSignature`), where Theorem 1 gives subtraction
its own gate; and size is counted in gates, where Theorem 1 counts wires. Fields with library
ports, and the source's case split by characteristic, are not covered here.

## Main results

* `Cslib.Circuits.noPortsDictionaryBound_of_not_hasPorts`: the no-ports dictionary bound over an
  infinite field without library field ports.
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_not_hasPorts`: the `2 ^ (N ^ δ)` bound over
  the subfields of an infinite field without library field ports.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorem 1 and Section 9][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Theorem 6.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Cslib.CAT0 Cslib.PartyTensor Cslib.DiagonalRate Cslib.Probability.LampChart

/-- The no-ports dictionary bound over an infinite field, for a lamp class whose nonempty members,
padded with spare Hilbert coordinates, have prices over the field. -/
private theorem noPortsDictionaryBound_of_conePrices {K : Type} [Field K] [Infinite K]
    (M : LampClass)
    (hprice : ∀ (Y : Type) [MetricSpace Y], M.Mem Y → Y →
      IsPrice K (dist : WithLp 2 (Y × SpareHilbert) → _ → ℝ)) :
    NoPortsDictionaryBound K := by
  refine noPortsDictionaryBound_of_coneRealizations M.toLampSources fun Y _ _ hY C => ?_
  have := M.cat0 _ hY
  let C' := C.withHilbert SpareHilbert
  have hgeo (x y : WithLp 2 (Y × SpareHilbert)) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      IsPointAt x y t (C'.toSiteCone.geo x y t) := by
    rw [C'.toSiteCone_geo ht.1 ht.2]
    exact isPointAt_geod x y ht.1 ht.2
  obtain ⟨Q, hh, hQ⟩ := SpectralSpace.exists_homogeneous_convex_of_isPrice C'.toSiteCone
    (hprice Y hY C.tip)
    (fun t ht x y => by
      change dist (C'.dilate |t| x) (C'.dilate |t| y) = t * dist x y
      rw [abs_of_pos ht, C'.dist_dilate_dilate ht.le]) hgeo
  exact ⟨Q, C'.toSiteCone, rfl, hh, hQ, Q.diagonalAxioms_of_geodesicConvexPrice _ hQ hgeo⟩

/-- A nonempty member of a lamp class, padded with spare Hilbert coordinates, has prices over the
field if all members do: each finite set of its points is isometric to points of a product of the
member with a finite power of a nontrivial member, rescaled. -/
private theorem isPrice_padded {K : Type} [Field K] (L : LampClass)
    (hprice : ∀ (Y : Type) [MetricSpace Y], L.Mem Y → IsPrice K (dist : Y → Y → ℝ))
    {Y : Type} [MetricSpace Y] (hY : L.Mem Y) (y : Y) :
    IsPrice K (dist : WithLp 2 (Y × SpareHilbert) → _ → ℝ) := by
  classical
  obtain ⟨Z, hZ⟩ := L.toHadamardClass.exists_nontrivial_member_of_not_hasPorts L.noPorts
  obtain ⟨a, b, hab⟩ := hZ.exists_pair_ne
  apply isPrice_of_finset
  intro A
  let p : A → WithLp 2 (Y × SpareHilbert) := Subtype.val
  obtain ⟨n, c, hc, f, hf⟩ := exists_finite_padded_hilbert_coordinates p hab
  obtain ⟨R, emb, hdist⟩ := Z.scale c hc
  let V := PiLp 2 (fun _ : Fin n => R.Y)
  let w (i : A) : V := WithLp.toLp 2 fun k => emb (f i k)
  let H : Member L.toHadamardClass :=
    ⟨V, L.pi (Fin n) (fun _ => R.Y) (fun _ => R.mem), ⟨WithLp.toLp 2 fun _ => R.ne.some⟩⟩
  let B : Member L.toHadamardClass := ⟨Y, hY, ⟨y⟩⟩
  obtain ⟨W, g, hg⟩ := B.prod H
  let t (i : A) : W.Y := g ((p i).fst, w i)
  have ht (i j : A) : dist (t i) (t j) = dist (p i) (p j) := by
    apply (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2 ≠ 0)).mp
    calc
      dist (t i) (t j) ^ 2 = dist (p i).fst (p j).fst ^ 2 + dist (w i) (w j) ^ 2 := hg _ _
      _ = _ := by rw [hf i j, Cslib.ForMathlib.PiLp.dist_sq_eq_sum]; simp [w, hdist]
  simpa only [ht] using (hprice W.Y W.mem).comp t

/-- **The no-ports dictionary bound over an infinite field without library field ports.** The
premise `¬HasPorts K` says that `K` fails the library's ports test with multiplicative upper
functionals; it is not the source's premise that the characteristic has no ports, which is defined
with additive spectral points (see the module documentation). The class of complete CAT(0) spaces
whose distances are library prices over `K` has no ports, so it contains a lamp class by the
product theorem [OpenAI, Theorem 6.1][OpenAI2026HamiltonianPermanent], and the padded cones of the
lamp class have prices over `K`. This proves `Cslib.Circuits.NoPortsDictionaryBound K`, a native
field-level version of the comparison of [Anonymous, Section 9][Anonymous2026MonotoneCNF] before the
choice of parameters. -/
theorem noPortsDictionaryBound_of_not_hasPorts (K : Type) [Field K] [Infinite K]
    (hn : ¬HasPorts K) : NoPortsDictionaryBound K := by
  obtain ⟨L, hL, -, -⟩ := (fieldPriceClass K).exists_product_subclass_of_not_hasPorts
    (fieldPriceClass_isometryInvariant K) (fieldPriceClass_closedUnderUltralimits K)
    fun hp => hn ((hasPorts_iff_fieldPriceClass K).mpr hp)
  exact noPortsDictionaryBound_of_conePrices L fun _ _ hY y =>
    isPrice_padded L (fun _ _ hy => (hL hy).2) hY y

namespace IncidenceCNF

/-- **A field-level `2 ^ (N ^ δ)` bound without library field ports**, with
[Anonymous, Theorem 1][Anonymous2026MonotoneCNF] as context. Let `F` be a subfield of an infinite
field `K` without library field ports (`¬HasPorts K`, which is not the no-ports premise of
Theorem 1; see the module documentation). For some `δ > 0` and every large `n`, every syntactically
multilinear arithmetic circuit over `F`, with addition, multiplication and constant gates, computing
the multilinear representative of the incidence-graph 2-CNF on `N = n + n (n - 1) / 2` bits has at
least `2 ^ (N ^ δ)` gates. Here `δ` depends on the pair `(F, K)`, where Theorem 1 takes one `δ` for
each characteristic; the explicit exponent `α / (6 + 3α)` of Theorem 1 is not reached; Theorem 1
gives subtraction its own gate; and size is counted in gates, Lean's measure, where Theorem 1 counts
wires. -/
theorem exists_rpow_le_size_of_not_hasPorts (F K : Type) [Field F] [Field K] [Algebra F K]
    [Infinite K] (hn : ¬HasPorts K) : ∃ δ > 0, SMLBound F δ :=
  exists_rpow_le_size_of_bounds F K (Or.inr (noPortsDictionaryBound_of_not_hasPorts K hn))

end IncidenceCNF

end Cslib.Circuits
