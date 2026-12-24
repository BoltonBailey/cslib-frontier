/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentPre
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStepTriple
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStepNeed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# The edge procedure of the descent tour

The step procedure (`PositionDescent.stepBody`) and the predecessor procedure
(`PositionDescent.preBody`) of the descent of a position give the hypotheses of the edge
procedure of a predecessor tour (`Turing.CounterProgram.WithCalls.Tour.StepHyp`) for a
specification of the two procedures. Their ends transfer to
`Turing.CounterProgram.WithCalls.Tour.EdgeOK` by `PositionDescent.StepPost.edgeOK` and
`PositionDescent.PrePost.edgeOK`. So the edge procedure built from them
(`Turing.CounterProgram.WithCalls.Tour.edgeBody`) meets
`Turing.CounterProgram.WithCalls.Tour.EdgeHyp` for the descent tour, within the budget of the two
procedures plus a constant. With the budgets of the rows (`PositionDescent.Budgeted`), the budget
of the two procedures is a multiple `A` of the budget of the root row plus a constant
(`PositionDescent.step_need_le`, `PositionDescent.pre_need_le`).

## Main results

* `PositionDescent.descent_edgeHyp`: the edge procedure of the descent tour meets `EdgeHyp`.
* `PositionDescent.descent_need`: the budget of the step and predecessor procedures by the budget
  of the root row.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

namespace PositionDescent

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}

variable (D root) in
/-- The specification of the step procedure `a.step` at the states `Ls` and the predecessor
procedure `a.pre` at the states `Lp` in the global registers: they end as
`PositionDescent.StepPost` and `PositionDescent.PrePost` say at the state in the global registers,
within the budget `nS`. -/
private def descSpec (Ls Lp : σ × Node → Prop) (Rb' : List ℕ → σ → Prop) (a : EdgeIdx)
    (B nS : ℕ) : Spec where
  pre p g args := ∃ z, EdgeR Rb' a.node (D.pk root B) g z ∧
    (p = a.step ∧ args = [] ∧ Ls z ∨ p = a.pre ∧ Lp z ∧ ∃ i, args = [i] ∧ i < nc z.2)
  post p g args g' v := ∃ z, EdgeR Rb' a.node (D.pk root B) g z ∧
    if p = a.step then D.StepPost root Rb' a.node B g z (g', [v])
    else D.PrePost root Rb' a.node B g z (args.getD 0 0) (g', [v])
  need _ _ _ := nS

section Assembly

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ} {Lb : σ → Prop}
  {Rb' : List ℕ → σ → Prop} {a : PreIdx} {B : ℕ} {nRow nRoute : List Record → ℕ → ℕ} {nS : ℕ}
  {Ls Lp : σ × Node → Prop} (hLs : ∀ {z}, Ls z → D.Legal root Lb z)
  (hLp : ∀ {z}, Lp z → D.Legal root Lb z) (hv : D.Valid root Lb)
  (hrow : ∀ {z}, Ls z → D.RowHyp root S P w W G Lb Rb' a.toDescentIdx B nRow nRoute z.2)
  (hpr : ∀ {z}, Lp z → D.PreRowHyp root S P w W G Lb Rb' a B nRow nRoute z.2) (hB : 7 ≤ B)
  (hnth : PrimComputes P a.nth Nums.nth) (hdrop : PrimComputes P a.drop Nums.drop)
  (hcons : PrimComputes P a.cons Nums.cons) (hpair : PrimComputes P a.pair Nat.pair)
  (hunpair : PrimComputes P a.unpair fun n s => if s = 0 then n.unpair.1 else n.unpair.2)
  (hRbw : ∀ {g x v}, Rb' g x → Rb' (write g a.node v) x)
  (hfit : ∀ {g z}, EdgeR Rb' a.node (D.pk root B) g z → D.Legal root Lb z → width g ≤ G)
  (hfitb : ∀ {g x}, EdgeRb Rb' a.node g x → Lb x → width g ≤ G)
  (hW : ∀ {z}, D.Legal root Lb z → 16 * (2 * D.szPre root B z.2 + 1) ≤ W)
  (hn : ∀ {z}, Ls z →
    16 * (2 * D.sCall z.2 + 1) + 1 + stepNeed nRow nRoute z.2 ≤ nS)
  (hnP : ∀ {z i}, Lp z → i < nc z.2 →
    16 * (2 * D.sPre z.2 + 1) + 1 + preNeed nRow nRoute z.2 i ≤ nS)
  (hu : ∀ {g x x'}, Rb' g x → Rb' g x' → x = x')
  (hbs : P.body a.step = stepBody a.toDescentIdx B) (hbp : P.body a.pre = preBody a B D.ports)

include hbs hbp in
/-- The step and predecessor procedures have different numbers, since their bodies differ: at a
start the step procedure runs `startStep` and the predecessor procedure `noStep`. -/
private theorem step_ne_pre : a.step ≠ a.pre := by
  intro h
  rw [h] at hbs
  have := hbs.symm.trans hbp
  simp [stepBody, preBody, startStep, noStep] at this

include hLs hLp hv hrow hpr hB hnth hdrop hcons hpair hunpair hRbw hfit hW hn hnP hu hbs hbp in
/-- **The step and predecessor procedures meet the hypotheses of the edge procedure** for the
specification `descSpec` within the budget `nS`: the step at the legal states `Ls` and the
predecessor step at the legal states `Lp` whose row procedures fit that budget. -/
private theorem descent_stepHyp {start : ℕ → Node} {sink : Node} {port' : Node → ℕ} :
    StepHyp (D.descSpec root Ls Lp Rb' a.toEdgeIdx B nS) P w W G (D.tour root) Ls Lp
      (EdgeR Rb' a.node (D.pk root B)) (EdgeRb Rb' a.node) start sink port' a.toEdgeIdx nS where
  step {g z} hR hz := by
    refine ⟨fun _ => ?_, ⟨z, hR, .inl ⟨rfl, rfl, hz⟩⟩, le_rfl⟩
    change P.Triple w W G nS (· = (g, [])) (P.body a.step) _
    rw [hbs]
    refine (step_triple hv hB hnth hdrop hcons hpair hRbw hfit (hrow hz) hR (hLs hz)
      ((by simp only [sz, szPre]; omega : _ ≤ 16 * (2 * D.szPre root B z.2 + 1)).trans
        (hW (hLs hz))) (hn hz)).conseq (fun _ h => h) fun y hy => ⟨z, hR, ?_⟩
    simp only [↓reduceIte]
    simpa [StepPost] using hy
  pre {g z i} hR hz hi := by
    refine ⟨fun _ => ?_, ⟨z, hR, .inr ⟨rfl, hz, i, rfl, hi⟩⟩, le_rfl⟩
    change P.Triple w W G nS (· = (g, [i])) (P.body a.pre) _
    rw [hbp]
    refine (pre_triple hv hB hnth hdrop hcons hunpair hRbw hfit (hpr hz) hR (hLp hz) hi
      (hW (hLp hz)) (hnP hz hi)).conseq (fun _ h => h) fun y hy => ⟨z, hR, ?_⟩
    simp only [Ne.symm (step_ne_pre hbs hbp), ↓reduceIte, List.getD_cons_zero]
    simpa [PrePost] using hy
  step_post {g g' v} h := by
    obtain ⟨z, hR, h⟩ := h
    simp only [↓reduceIte] at h
    exact StepPost.edgeOK D root (Rb' := Rb') hB hu hR h
  pre_post {g g' i v} h := by
    obtain ⟨z, hR, h⟩ := h
    simp only [Ne.symm (step_ne_pre hbs hbp), ↓reduceIte, List.getD_cons_zero] at h
    exact PrePost.edgeOK (Rb' := Rb') hB hu hR h

include hLs hLp hv hrow hpr hB hnth hdrop hcons hpair hunpair hRbw hfit hfitb hW hn hnP hu hbs
  hbp in
/-- **The edge procedure of the descent tour** meets `Turing.CounterProgram.WithCalls.Tour.EdgeHyp`
with the step at the legal states `Ls` and the predecessor step at the legal states `Lp`, at the
states `Lc` in both, within the budget of the step and predecessor procedures there plus its two
arguments, for a radix `B` above the ports of the legal states. Then `K ≤ B`, since the starts
below `K` are legal, so the arguments of the edge procedure fit the widths of the step procedure. -/
theorem descent_edgeHyp {K h E : ℕ} {Lc : σ × Node → Prop} (hcs : ∀ {z}, Lc z → Ls z)
    (hcp : ∀ {z}, Lc z → Lp z)
    (hT : (D.tour root).Hyp (D.Legal root Lb) Lb .start (.done []) port K 5 h)
    (hport : ∀ {z}, D.Legal root Lb z → port z.2 < B)
    (hb : P.body E = edgeBody a.toEdgeIdx B (.mul (.const (2 * B * B)) (.reg 1))
      (D.pk root B (.done []))) :
    EdgeHyp (edgeSpec (D.tour root) Ls Lp Lb (EdgeR Rb' a.node (D.pk root B))
      (EdgeRb Rb' a.node) .start (.done []) port K (width [B + K + 8, B + K + 8] + 1 + nS))
      P w W G (D.tour root) Lc Lb (EdgeR Rb' a.node (D.pk root B))
      (EdgeRb Rb' a.node) .start (.done []) port K E (width [B + K + 8, B + K + 8] + 1 + nS) := by
  have hWe : ∀ {z}, D.Legal root Lb z → width [B + K + 8, B + K + 8, D.pk root B z.2] ≤ W := by
    intro z hz
    have hKB : K ≤ B := Nat.le_of_not_lt fun hBK =>
      (hport (z := (z.1, .start B)) (hT.start_legal (hT.base hz) hBK)).false
    have hlB : Nat.size (B + K + 8) ≤ Nat.size B + 2 :=
      Nat.size_le.mpr (by have := Nat.lt_size_self B; rw [pow_add]; omega)
    have h1 := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (Nat.lt_size_self (B + K + 8))
    have h2 := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow
      (Nat.lt_size_self (D.pk root B z.2))
    have h3 := hW hz
    simp only [width_cons, width_nil]
    simp only [szPre] at h3
    omega
  exact edgeHyp hT hLs hLp (descent_stepHyp hLs hLp hv hrow hpr hB hnth hdrop hcons hpair hunpair
      hRbw hfit hW hn hnP hu hbs hbp) (by omega) hport
    (fun i _ => by simp [pk_start]; ring) rfl hRbw hfit hfitb
    (fun hR hR' => congrArg Prod.snd
      (EdgeR.unique (pk := D.pk root B) hu (pk_injective hB) hR hR')) hWe hcs hcp hb

end Assembly

/-! ### Budgets -/

section Need

variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- **The budget of the step and predecessor procedures**: if the row procedures need at most `A`
times the budget of their row plus `cR`, less `β` times the slack of their group, then the budget
`A` times the budget of the root row plus a constant covers the step and the predecessor
procedures at every legal state. The record stack stays in the global register, but some frames
charge fields of one record: the bits of the record at a child-entry walk (`Node.preBits`), and
the code, term and token of the record that `PositionDescent.PreRowHyp.back` passes. The bound
covers these digits. -/
theorem descent_need (hBud : D.Budgeted budget slack α) (hs0 : ∀ c, slack c 0 ≤ 1)
    (hs1 : ∀ c ℓ, slack c ℓ ≤ slack c (ℓ + 1)) (hs2 : ∀ c ℓ, slack c (ℓ + 1) ≤ 2 * slack c ℓ)
    {nRow : List Record → ℕ → ℕ} {β A cR : ℕ} (hnRow : ∀ {rs c ℓ}, D.row root rs = some c →
      ℓ ≤ D.groups c → nRow rs ℓ + β * slack c ℓ ≤ A * budget c + cR)
    (hβ : 128 * α ≤ β) {Lb : σ → Prop} :
    let nS := A * budget root + cR + 64 * α + 32 * Nat.size D.ports + 32 * Nat.size D.tokens + 273
    (∀ {z}, D.Legal root Lb z → 16 * (2 * D.sCall z.2 + 1) + 1 + stepNeed nRow nRow z.2 ≤ nS) ∧
      ∀ {z i}, D.Legal root Lb z → i < nc z.2 →
        16 * (2 * D.sPre z.2 + 1) + 1 + preNeed nRow nRow z.2 i ≤ nS :=
  have hstart := hnRow (rs := []) rfl (Nat.zero_le _)
  ⟨fun hz => (step_need_le hBud (fun hc hℓ => hnRow hc hℓ.le) (by omega) (by omega) hz.2).trans
      (by omega),
    fun hz hi => (pre_need_le hBud hs0 hs1 hs2 hnRow hβ hz.2 hi).trans (by omega)⟩

end Need

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
