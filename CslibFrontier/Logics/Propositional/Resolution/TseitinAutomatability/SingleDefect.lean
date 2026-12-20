/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
import CslibFrontier.Logics.Propositional.Tseitin

/-!
# Single-defect Tseitin assignments and residual-charge cosets

Tseitin-specific single-defect assignment and residual-charge coset counting used in the
treewidth-parameterized regular Resolution lower bound (`TreewidthLB.lean`), following
[ItsyksonSmirnov2026]:

* `Cslib.Logic.PL.Tseitin.singleDefectSet ends χ v₀` consists of all edge assignments satisfying
  every vertex parity constraint except at the defect vertex `v₀` (whose constraint is flipped).
* `Cslib.Logic.PL.Tseitin.singleDefectExt ends χ v₀ F α` restricts to extensions of a partial
  assignment `α` on `F`. Every nonempty coset has exact size `#(Multigraph.cycleSpace ends F)`
  (`card_singleDefectExt_eq_of_nonempty`), and `singleDefectExt_nonempty_of_residualCharge` gives
  the sufficient residual-charge condition (`residualCharge`) on components of `graphWithout ends F`
  for `singleDefectExt` to be nonempty.

## Main definitions

* `Cslib.Logic.PL.Tseitin.singleDefectSet`: single-defect edge assignments with defect at `v₀`.
* `Cslib.Logic.PL.Tseitin.singleDefectExt`: single-defect assignments extending `α` on `F`.
* `Cslib.Logic.PL.Tseitin.residualCharge`: residual parity charge of a vertex subset `U` under `α`.

## Main results

* `Cslib.Logic.PL.Tseitin.card_singleDefectExt_eq_of_nonempty`: every nonempty single-defect coset
  has exact cardinality `#(Multigraph.cycleSpace ends F)`.
* `Cslib.Logic.PL.Tseitin.card_singleDefectExt_le`: `#(singleDefectExt) ≤ #(cycleSpace ends F)`.
* `Cslib.Logic.PL.Tseitin.card_singleDefectSet_eq`: on a connected multigraph with odd total
  charge, `#(singleDefectSet) = #(cycleSpace ends ∅)`.
* `Cslib.Logic.PL.Tseitin.singleDefectExt_nonempty_of_residualCharge`: residual-charge condition
  guaranteeing nonemptiness of `singleDefectExt`.

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Multigraph

section SingleDefect

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Single-defect assignments: edge assignments satisfying all vertex constraints except `v₀`,
where `v₀`'s constraint is flipped (given odd total charge). -/
@[expose] def singleDefectSet (ends : E → Sym2 V) (χ : V → Bool) (v₀ : V) : Finset (E → Bool) :=
  Finset.univ.filter fun σ =>
    ∀ v : V, Cslib.parityOn (incidence ends v) σ = (decide (v = v₀) ^^ χ v)

/-- Single-defect assignments matching `α` on `F`. -/
@[expose] def singleDefectExt (ends : E → Sym2 V) (χ : V → Bool) (v₀ : V) (F : Finset E)
    (α : E → Bool) : Finset (E → Bool) :=
  (singleDefectSet ends χ v₀).filter fun σ => ∀ e ∈ F, σ e = α e

/-- Every nonempty `singleDefectExt` coset has exact cardinality `#(cycleSpace ends F)`. -/
theorem card_singleDefectExt_eq_of_nonempty {ends : E → Sym2 V} {χ : V → Bool} {v₀ : V}
    {F : Finset E} {α : E → Bool} (hne : (singleDefectExt ends χ v₀ F α).Nonempty) :
    (singleDefectExt ends χ v₀ F α).card = (cycleSpace ends F).card := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  simp only [singleDefectExt, singleDefectSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ₀
  symm
  refine Finset.card_bij' (fun τ _ => σ₀ + τ) (fun σ _ => σ₀ + σ) ?_ ?_
    (fun _ _ => funext fun _ => by simp [Pi.add_apply, Bool.add_eq_xor])
    (fun _ _ => funext fun _ => by simp [Pi.add_apply, Bool.add_eq_xor])
  · intro τ hτ
    rw [mem_cycleSpace] at hτ
    simp +contextual [singleDefectExt, singleDefectSet, Pi.add_apply, Bool.add_eq_xor,
      Cslib.parityOn_add, hσ₀.1, hσ₀.2, hτ.1, hτ.2]
  · intro σ hσ
    simp only [singleDefectExt, singleDefectSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact mem_cycleSpace.2 ⟨fun e he => by
        simp [Pi.add_apply, Bool.add_eq_xor, hσ₀.2 e he, hσ.2 e he],
      fun v => by simp [Cslib.parityOn_add, hσ₀.1 v, hσ.1 v]⟩

/-- `#(singleDefectExt ends χ v₀ F α) ≤ #(cycleSpace ends F)`. -/
theorem card_singleDefectExt_le (ends : E → Sym2 V) (χ : V → Bool) (v₀ : V) (F : Finset E)
    (α : E → Bool) : (singleDefectExt ends χ v₀ F α).card ≤ (cycleSpace ends F).card := by
  rcases (singleDefectExt ends χ v₀ F α).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · exact (card_singleDefectExt_eq_of_nonempty hne).le

/-- On a connected multigraph with odd total charge, `#(singleDefectSet) = #(cycleSpace ends ∅)`. -/
theorem card_singleDefectSet_eq {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} (hodd : Cslib.parityOn Finset.univ χ = true) (v₀ : V) :
    (singleDefectSet ends χ v₀).card = (cycleSpace ends ∅).card := by
  obtain ⟨σ₀, hσ₀⟩ := exists_forall_parityOn_incidence_eq hG χ v₀
  rw [show singleDefectSet ends χ v₀ = singleDefectExt ends χ v₀ ∅ (fun _ => false) by
    simp [singleDefectExt]]
  exact card_singleDefectExt_eq_of_nonempty ⟨σ₀, by simp_all [singleDefectExt, singleDefectSet]⟩

/-- Residual parity charge of a vertex subset `U` under `α` on `edgeCut ends U`. -/
@[expose] def residualCharge (ends : E → Sym2 V) (χ : V → Bool) (U : Finset V) (α : E → Bool) :
    Bool :=
  Cslib.parityOn U χ ^^ Cslib.parityOn (edgeCut ends U) α

/-- Solve the Tseitin parity constraints inside a single connected component `compOf ends F u₀`
over internal edges outside `F`, given boundary assignment `α` on `F`. -/
private theorem exists_component_parity_solution {ends : E → Sym2 V} {χ : V → Bool} {v₀ : V}
    {F : Finset E} {α : E → Bool} {u₀ : V}
    (hcharge : residualCharge ends χ (compOf ends F u₀) α = decide (v₀ ∈ compOf ends F u₀)) :
    ∃ σU : E → Bool,
      ∀ v ∈ compOf ends F u₀,
        Cslib.parityOn (incidence ends v) (fun e => if e ∈ F then α e else σU e) =
          (decide (v = v₀) ^^ χ v) := by
  classical
  let U := compOf ends F u₀
  let EU : Finset E := Finset.univ.filter fun e => e ∉ F ∧ ∀ w : V, w ∈ ends e → w ∈ U
  have hEU : ∀ e ∈ EU, ∀ w : V, w ∈ ends e → w ∈ U := fun _ he => (Finset.mem_filter.1 he).2.2
  let endsU := subgraphEnds hEU
  let χU : {v // v ∈ U} → Bool := fun v => χ v.val ^^ Cslib.parityOn (incidence ends v.val ∩ F) α
  let rootU : {v // v ∈ U} := if h : v₀ ∈ U then ⟨v₀, h⟩ else ⟨u₀, self_mem_compOf ends F u₀⟩
  obtain ⟨σSub, hσSub⟩ :=
    exists_forall_parityOn_incidence_eq (connected_subgraphEnds_compOf F u₀) χU rootU
  have htot : Cslib.parityOn Finset.univ χU = residualCharge ends χ U α := by
    have hcoe (f : V → Bool) :
        Cslib.parityOn Finset.univ (fun v : {x // x ∈ U} => f v.val) = Cslib.parityOn U f := by
      simpa only [Cslib.parityOn_eq_sum] using Finset.sum_coe_sort U f
    rw [show χU = (fun v : {x // x ∈ U} => χ v.val) +
        (fun v : {x // x ∈ U} => Cslib.parityOn (incidence ends v.val ∩ F) α) from rfl,
      Cslib.parityOn_add, hcoe χ, hcoe (fun v => Cslib.parityOn (incidence ends v ∩ F) α),
      residualCharge, Cslib.parityOn_congr (y := fun e => if e ∈ F then α e else (0 : Bool))
        (fun e he => (ite_eq_left (edgeCut_compOf_subset ends F u₀ he)).symm),
      parityOn_edgeCut_eq_parityOn_incidence]
    congr 1
    exact Cslib.parityOn_congr fun v _ => by
      simp only [Cslib.parityOn_eq_sum, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  let σU : E → Bool := fun e => if he : e ∈ EU then σSub ⟨e, he⟩ else false
  refine ⟨σU, fun v hv => ?_⟩
  have hmemEU : ∀ e ∈ incidence ends v \ F, e ∈ EU := fun e he => by
    obtain ⟨hvinc, heF⟩ := Finset.mem_sdiff.1 he
    refine Finset.mem_filter.2 ⟨Finset.mem_univ e, heF, fun w hw => ?_⟩
    by_cases hvw : v = w
    · exact hvw ▸ hv
    · exact mem_compOf.2 ((mem_compOf.1 hv).trans
        (SimpleGraph.Adj.reachable (G := graphWithout ends F)
          ⟨hvw, e, heF, (Sym2.mem_and_mem_iff hvw).1 ⟨(mem_incidence.1 hvinc).1, hw⟩⟩))
  have hnotFpart : Cslib.parityOn (incidence ends v \ F) (fun e => if e ∈ F then α e else σU e) =
      Cslib.parityOn (incidence endsU ⟨v, hv⟩) σSub := by
    simp only [Cslib.parityOn_eq_sum]
    refine Finset.sum_bij (fun e he => ⟨e, hmemEU e he⟩)
      (fun e he => (mem_incidence_subgraphEnds hEU ⟨v, hv⟩ _).2 (Finset.mem_sdiff.1 he).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨e, heEU⟩ heinc => ⟨e, Finset.mem_sdiff.2
        ⟨(mem_incidence_subgraphEnds hEU ⟨v, hv⟩ ⟨e, heEU⟩).1 heinc,
          (Finset.mem_filter.1 heEU).2.1⟩, rfl⟩)
      (fun e he => by simp [σU, (Finset.mem_sdiff.1 he).2, hmemEU e he])
  rw [← Finset.sdiff_union_inter (incidence ends v) F,
    Cslib.parityOn_union (Finset.disjoint_sdiff_inter _ _),
    Cslib.parityOn_congr fun e he => ite_eq_left (Finset.mem_inter.1 he).2,
    hnotFpart, hσSub ⟨v, hv⟩, htot, hcharge]
  by_cases hv₀ : v₀ ∈ compOf ends F u₀
  · simp [rootU, U, hv₀, χU]
  · have hvv₀ : v ≠ v₀ := fun h => hv₀ (h ▸ hv)
    simp [hv₀, hvv₀, χU]

/-- A partial assignment `α` on `F` extends to `singleDefectSet ends χ v₀` whenever every component
of `graphWithout ends F` not containing `v₀` has `residualCharge = false` and the component of `v₀`
has `residualCharge = true`. -/
theorem singleDefectExt_nonempty_of_residualCharge {ends : E → Sym2 V} {χ : V → Bool} {v₀ : V}
    {F : Finset E} {α : E → Bool}
    (hodd : residualCharge ends χ (compOf ends F v₀) α = true)
    (heven : ∀ U ∈ components ends F, U ≠ compOf ends F v₀ →
      residualCharge ends χ U α = false) :
    (singleDefectExt ends χ v₀ F α).Nonempty := by
  classical
  have hcomp_sol : ∀ U ∈ components ends F,
      ∃ σU : E → Bool,
        ∀ v ∈ U, Cslib.parityOn (incidence ends v) (fun e => if e ∈ F then α e else σU e) =
          (decide (v = v₀) ^^ χ v) := fun U hU => by
    obtain ⟨u₀, -, rfl⟩ := Finset.mem_image.1 hU
    refine exists_component_parity_solution ?_
    by_cases hv₀ : v₀ ∈ compOf ends F u₀
    · simpa [self_mem_compOf, ← compOf_eq_of_mem hv₀] using hodd
    · simpa [hv₀] using heven _ hU fun heq => hv₀ (heq ▸ self_mem_compOf ends F v₀)
  choose σComp hσComp_eq using hcomp_sol
  let σ : E → Bool := fun e =>
    if e ∈ F then α e
    else σComp (compOf ends F (ends e).out.1) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) e
  refine ⟨σ, ?_⟩
  simp only [singleDefectExt, singleDefectSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun v => ?_, fun e he => by simp [σ, he]⟩
  have hvU : compOf ends F v ∈ components ends F := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  rw [Cslib.parityOn_congr (y := fun e => if e ∈ F then α e else σComp (compOf ends F v) hvU e)]
  · exact hσComp_eq (compOf ends F v) hvU v (self_mem_compOf ends F v)
  · intro e he
    by_cases heF : e ∈ F
    · simp [σ, heF]
    · simp only [σ, heF, ↓reduceIte]
      have hab : ends e = s((ends e).out.1, (ends e).out.2) := (Quot.out_eq (ends e)).symm
      rw [mem_incidence_of_ends_eq hab] at he
      have hcomp_eq : compOf ends F (ends e).out.1 = compOf ends F v :=
        he.1.elim (· ▸ rfl) fun h => h ▸ compOf_eq_of_mem (mem_compOf.2
          (SimpleGraph.Adj.reachable (G := graphWithout ends F)
            ⟨he.2.symm, e, heF, hab.trans Sym2.eq_swap⟩))
      congr 1

end SingleDefect

end Cslib.Logic.PL.Tseitin
