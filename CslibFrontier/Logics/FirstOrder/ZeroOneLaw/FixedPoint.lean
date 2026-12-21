/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.Operator.DeterministicTransitiveClosure
public import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
public import CslibFrontier.Logics.FirstOrder.ZeroOneLaw.Infinitary
import CslibFrontier.Logics.FirstOrder.FiniteVariable.OperatorEmbedding

/-!
# The Kolaitis–Vardi `0-1` laws for `FO(DTC)`, `FO(TC)`, `FO(LFP)`, and `FO(PFP)`

Combining the infinite pebble-game invariance theorems for `FO(PFP)`, `FO(TC)`, and `FO(DTC)`
(`CslibFrontier.Logics.FirstOrder.FiniteVariable.OperatorEmbedding`) with
`Cslib.Logic.FO.AlmostSurePebbleEquiv` (`CslibFrontier.Logics.FirstOrder.ZeroOneLaw.Infinitary`)
yields the Kolaitis–Vardi (1992) `0-1` laws ([KolaitisVardi1992], [Libkin2004, Chapters 11–12]) for
all four operator logics over any relational language `L` and any sequence of distributions `μ n`
on `L.Structure (Fin n)` that is almost surely pebble-equivalent to a reference structure `M₀`.

For `FO(PFP)`, `FO(TC)`, and `FO(DTC)`, pebble-game invariance holds on arbitrary (possibly
infinite) structures, so the asymptotic probability is `1` iff the sentence holds in `M₀`. For
`FO(LFP)`, `PFP.realize_lfp_eq_pfp` equates `LFP` satisfaction with `PFP` satisfaction on every
finite `Fin n`, so the limit is `1` iff the underlying raw sentence `φ.val` holds in `M₀` under
`PFP.interpretation`, without assuming anything about transfinite `LFP` stages on infinite `M₀`.

Constant-probability `0-1` laws, Rado/model characterizations, and `p`-independence follow in one
line by applying the `AlmostSurePebbleEquiv` theorems to
`graph.almostSurePebbleEquiv_binomialRandomStructure` (with a local
`let _ := Cslib.ForMathlib.SimpleGraph.radoGraph.structure`, rewriting with
`graph.binomialRandom_real_structure_eq`
when stated on `G(Fin n, p).real`) or `Relational.almostSurePebbleEquiv_bernoulliStructure`; for
example, for two witnesses `h₁` and `h₂` sharing the same reference model `M₀`, `p`-independence
for `FO(PFP)` is `(h₁.tendsto_pfp_one_iff φ).trans (h₂.tendsto_pfp_one_iff φ).symm`.

## Main results

* `Cslib.Logic.FO.AlmostSurePebbleEquiv.tendsto_pfp_one_iff`,
  `Cslib.Logic.FO.AlmostSurePebbleEquiv.tendsto_lfp_one_iff_pfp`,
  `Cslib.Logic.FO.AlmostSurePebbleEquiv.tendsto_tc_one_iff`,
  `Cslib.Logic.FO.AlmostSurePebbleEquiv.tendsto_dtc_one_iff`: asymptotic probability-`1`
  characterizations against any reference model `M₀` over any relational language.
* `Cslib.Logic.FO.AlmostSurePebbleEquiv.pfp_zero_one_law`,
  `Cslib.Logic.FO.AlmostSurePebbleEquiv.lfp_zero_one_law`,
  `Cslib.Logic.FO.AlmostSurePebbleEquiv.tc_zero_one_law`,
  `Cslib.Logic.FO.AlmostSurePebbleEquiv.dtc_zero_one_law`: general `0-1` laws from
  `AlmostSurePebbleEquiv`.
* `Cslib.Logic.FO.graph.randomGraph_pfp_zero_one_law`,
  `Cslib.Logic.FO.graph.randomGraph_lfp_zero_one_law`,
  `Cslib.Logic.FO.graph.randomGraph_tc_zero_one_law`,
  `Cslib.Logic.FO.graph.randomGraph_dtc_zero_one_law`: `0-1` laws on the uniform random graph
  `G(n, 1/2)`.
* `Cslib.Logic.FO.Relational.uniformStructure_pfp_zero_one_law`,
  `Cslib.Logic.FO.Relational.uniformStructure_lfp_zero_one_law`,
  `Cslib.Logic.FO.Relational.uniformStructure_tc_zero_one_law`,
  `Cslib.Logic.FO.Relational.uniformStructure_dtc_zero_one_law`: `0-1` laws on uniform random
  structures over finite relational vocabularies without nullary relation symbols.

## References

* [P. G. Kolaitis and M. Y. Vardi, *Infinitary logic and 0-1 laws*][KolaitisVardi1992].
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Chapters 11–12.
-/

public section

universe u v w₀

open FirstOrder Language Filter
open Cslib.ForMathlib.SimpleGraph (radoGraph)

namespace Cslib.Logic.FO

/-! ### General transfer from `AlmostSurePebbleEquiv` -/

namespace AlmostSurePebbleEquiv

variable {L : Language.{u, v}} [L.IsRelational]
  {μ : ∀ n, PMF (L.Structure (Fin n))} {M₀ : Type w₀} [L.Structure M₀]

/-- A closed `FO(PFP)` sentence holds under `μ n` with probability tending to `1` iff it holds in
`M₀`. -/
theorem tendsto_pfp_one_iff (h : AlmostSurePebbleEquiv μ M₀) (φ : PFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      φ.Realize (M := M₀) PFP.interpretation ScopedEnv.empty Empty.elim :=
  h.tendsto_structProb_one_iff fun _ S _ _ hw =>
    let _ := S
    hw.realize_pfp_iff

/-- Every closed `FO(PFP)` sentence has asymptotic probability `0` or `1` under `μ n`. -/
theorem pfp_zero_one_law (h : AlmostSurePebbleEquiv μ M₀) (φ : PFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  h.structProb_zero_one_law fun _ S _ _ hw =>
    let _ := S
    hw.realize_pfp_iff

/-- A closed checked `FO(LFP)` sentence holds under `μ n` with probability tending to `1` iff its
underlying raw sentence holds in `M₀` under `PFP.interpretation` (agreeing with `LFP` on every
finite `Fin n` by `PFP.realize_lfp_eq_pfp`). -/
theorem tendsto_lfp_one_iff_pfp (h : AlmostSurePebbleEquiv μ M₀) (φ : LFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      φ.val.Realize (M := M₀) PFP.interpretation ScopedEnv.empty Empty.elim :=
  h.tendsto_structProb_one_iff fun _ S _ _ hw =>
    let _ := S
    (PFP.realize_lfp_eq_pfp φ.val φ.property _ _).trans hw.realize_pfp_iff

/-- Every closed checked `FO(LFP)` sentence has asymptotic probability `0` or `1` under `μ n`. -/
theorem lfp_zero_one_law (h : AlmostSurePebbleEquiv μ M₀) (φ : LFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  h.structProb_zero_one_law fun _ S _ _ hw =>
    let _ := S
    (PFP.realize_lfp_eq_pfp φ.val φ.property _ _).trans hw.realize_pfp_iff

/-- A closed `FO(TC)` sentence holds under `μ n` with probability tending to `1` iff it holds in
`M₀`. -/
theorem tendsto_tc_one_iff (h : AlmostSurePebbleEquiv μ M₀)
    (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      φ.Realize (M := M₀) TC.interpretation ScopedEnv.empty Empty.elim :=
  h.tendsto_structProb_one_iff fun _ S _ _ hw =>
    let _ := S
    hw.realize_tc_iff

/-- Every closed `FO(TC)` sentence has asymptotic probability `0` or `1` under `μ n`. -/
theorem tc_zero_one_law (h : AlmostSurePebbleEquiv μ M₀)
    (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  h.structProb_zero_one_law fun _ S _ _ hw =>
    let _ := S
    hw.realize_tc_iff

/-- A closed `FO(DTC)` sentence holds under `μ n` with probability tending to `1` iff it holds in
`M₀`. -/
theorem tendsto_dtc_one_iff (h : AlmostSurePebbleEquiv μ M₀)
    (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      φ.Realize (M := M₀) DTC.interpretation ScopedEnv.empty Empty.elim :=
  h.tendsto_structProb_one_iff fun _ S _ _ hw =>
    let _ := S
    hw.realize_dtc_iff

/-- Every closed `FO(DTC)` sentence has asymptotic probability `0` or `1` under `μ n`. -/
theorem dtc_zero_one_law (h : AlmostSurePebbleEquiv μ M₀)
    (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  h.structProb_zero_one_law fun _ S _ _ hw =>
    let _ := S
    hw.realize_dtc_iff

end AlmostSurePebbleEquiv

/-! ### Uniform random graphs `G(n, 1/2)` -/

namespace graph

/-- **Kolaitis–Vardi `0-1` law for `FO(PFP)` on `G(n, 1/2)`** ([KolaitisVardi1992]). -/
theorem randomGraph_pfp_zero_one_law (φ : PFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  let _ := radoGraph.structure
  simpa only [← randomGraphProb_structure_eq] using
    almostSurePebbleEquiv_randomGraphStructure.pfp_zero_one_law φ

/-- **Kolaitis–Vardi `0-1` law for `FO(LFP)` on `G(n, 1/2)`** ([KolaitisVardi1992]). -/
theorem randomGraph_lfp_zero_one_law (φ : LFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  let _ := radoGraph.structure
  simpa only [← randomGraphProb_structure_eq] using
    almostSurePebbleEquiv_randomGraphStructure.lfp_zero_one_law φ

/-- **Kolaitis–Vardi `0-1` law for `FO(TC)` on `G(n, 1/2)`** ([KolaitisVardi1992]). -/
theorem randomGraph_tc_zero_one_law (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  let _ := radoGraph.structure
  simpa only [← randomGraphProb_structure_eq] using
    almostSurePebbleEquiv_randomGraphStructure.tc_zero_one_law φ

/-- **Kolaitis–Vardi `0-1` law for `FO(DTC)` on `G(n, 1/2)`** ([KolaitisVardi1992]). -/
theorem randomGraph_dtc_zero_one_law (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  let _ := radoGraph.structure
  simpa only [← randomGraphProb_structure_eq] using
    almostSurePebbleEquiv_randomGraphStructure.dtc_zero_one_law φ

end graph

/-! ### Uniform random structures on finite relational vocabularies -/

namespace Relational

section FiniteRelational

variable {L : Language.{u, v}} [L.IsRelational] [Finite (Σ l, L.Relations l)]
  [IsEmpty (L.Relations 0)]

/-- **Kolaitis–Vardi `0-1` law for `FO(PFP)` on `uniformStructure n`** ([KolaitisVardi1992]). -/
theorem uniformStructure_pfp_zero_one_law (φ : PFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  obtain ⟨M₀⟩ := isSatisfiable_extensionTheory (L := L)
  exact (almostSurePebbleEquiv_uniformStructure (M₀ := M₀)).pfp_zero_one_law φ

/-- **Kolaitis–Vardi `0-1` law for `FO(LFP)` on `uniformStructure n`** ([KolaitisVardi1992]). -/
theorem uniformStructure_lfp_zero_one_law (φ : LFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  obtain ⟨M₀⟩ := isSatisfiable_extensionTheory (L := L)
  exact (almostSurePebbleEquiv_uniformStructure (M₀ := M₀)).lfp_zero_one_law φ

/-- **Kolaitis–Vardi `0-1` law for `FO(TC)` on `uniformStructure n`** ([KolaitisVardi1992]). -/
theorem uniformStructure_tc_zero_one_law (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  obtain ⟨M₀⟩ := isSatisfiable_extensionTheory (L := L)
  exact (almostSurePebbleEquiv_uniformStructure (M₀ := M₀)).tc_zero_one_law φ

/-- **Kolaitis–Vardi `0-1` law for `FO(DTC)` on `uniformStructure n`** ([KolaitisVardi1992]). -/
theorem uniformStructure_dtc_zero_one_law (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  obtain ⟨M₀⟩ := isSatisfiable_extensionTheory (L := L)
  exact (almostSurePebbleEquiv_uniformStructure (M₀ := M₀)).dtc_zero_one_law φ

end FiniteRelational

end Relational

end Cslib.Logic.FO
