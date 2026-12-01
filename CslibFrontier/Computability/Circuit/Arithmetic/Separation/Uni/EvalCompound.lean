/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Uni.EvalCore
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith

/-!
# The universal machine evaluates formulas: `hd`, `tl`, `cons`, `ite`

For a construct with subformulas the machine pushes a frame, evaluates the first subformula, and
on the return to the frame goes on: it takes a subtree of the value (`hd`, `tl`), evaluates the
second subformula and builds a record (`cons`), or chooses the subformula to evaluate
(`ite`). Each case is a chain of forced steps (`Uni.InMode.sumTo_step`) between the uses of the
induction hypotheses.

## Main results

* `Uni.EvalsTo.hd_tl` (both `hd` and `tl`), `Uni.EvalsTo.cons`, `Uni.EvalsTo.ite`.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Appendix I (the proof of Proposition I.1, "The pointer machine"), module `Nc.Uni.EvThm2`
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Uni

open Interpreter (Tree Fm Run)

variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)} {o a x : Tree}

/-- `hd` (for `b = true`, opcode `2`) and `tl` (for `b = false`, opcode `3`). -/
theorem EvalsTo.hd_tl (b : Bool) {j : Fin 11} (hj : j = bif b then 2 else 3) (ho : o.len = j)
    {l : List (Run A)} (ih : EvalsTo θ supp a x l) :
    EvalsTo θ supp (.cons o a) x (l.map fun r => r.tick (bif b then r.out.hd else r.out.tl)) := by
  intro σ H k inp hσ m B h
  rw [plainValue_map_tick]
  simp only [List.forall_mem_map] at h
  have hC := codeCost_ge (supp := supp)
  subst hj
  cases b
  all_goals
    refine .mono (hσ.sumTo_decode (B := B - 12) _ ho rfl fun σ₁ ha hx hk h₂ => ?_) (by omega)
    refine ih _ _ _ _ ⟨h₂.self, ha.step, hx.step, rfl⟩ _ _ fun r hr hb σ₃ h₃ hk₃ hv => ?_
    refine h₃.sumTo_step (h₃.frame_mem hk₃) rfl fun h₄ => ?_
    obtain ⟨p, q, s, hrec, hp, hq⟩ := hv.step.load h₄.wf
    generalize decide (r.out ≠ .nil) = c at hrec
    cases c <;> refine h₄.sumTo_step hrec rfl fun h₅ => ?_ <;>
      exact .mono (h r hr hb _ (h₅.mono h₂.heap) hk (by first | exact hp.step | exact hq.step))
        (by push_cast [Run.tick]; linarith)

/-- Decode a binary-compound opcode `j`, push a frame storing `(a.tl, x, k)`, evaluate `a.hd`
at `x`, and take the return rule `rr` on the pushed frame. -/
theorem EvalReady.sumTo_evalHd {σ : Config supp} {H : List (Rec RecKind)} {k : ℕ}
    {inp : List Bool} (hσ : EvalReady σ (.cons o a) x H k inp) (j : Fin 11) (ho : o.len = j)
    {r₀ rr : Rule supp} {rf : Bool → Rule supp} {md₁ : Mode (Name supp)} {ak : RecKind}
    {la : List (Run A)} (iha : EvalsTo θ supp a.hd x la) {m : Run A → A} {B : ℤ}
    (hcont : ∀ r ∈ la, r.bill = [] → ∀ q rx (σ₄ : Config supp),
      let σ₅ := step θ σ₄ rr q rx k
      InMode σ₅ (rule θ supp rr).dst H inp → Represents σ₅.heap q a.tl →
      Represents σ₅.heap rx x → Represents σ₅.heap (σ₄.regs 1) r.out →
      Mach.SumTo (universalMachine θ supp) σ₅ (m r) (B - 14 - codeCost supp * r.cost))
    (hr₀ : nextRule supp (.decode j) .nil = some r₀ := by rfl)
    (hd₀ : rule θ supp r₀ = .basic (.decode j) md₁ .nil 1 .garbage 0 0 0 2 3 4 0 := by rfl)
    (hl : loadReg md₁ = 1 := by rfl)
    (hrf : ∀ b, nextRule supp md₁ (consOrNil b) = some (rf b) := by intro b; cases b <;> rfl)
    (hf : ∀ b, rule θ supp (rf b) =
      .basic md₁ .eval (consOrNil b) 1 ak 6 2 3 5 2 8 0 := by intro b; cases b <;> rfl)
    (hrr : nextRule supp .ret ak = some rr := by rfl)
    (hsr : (rule θ supp rr).src = .ret := by rfl)
    (hkr : (rule θ supp rr).lk = ak := by rfl)
    (hrdr : (rule θ supp rr).rd = none := by rfl)
    (hwr : (rule θ supp rr).wt = 1 := by rfl) :
    Mach.SumTo (universalMachine θ supp) σ (plainValue m la) B := by
  refine .mono (hσ.sumTo_decode (B := B - 12) j ho hr₀ (fun σ₁ ha hx hk h₂ => ?_)
    (by rw [hd₀]; rfl) (by rw [hd₀]; rfl) (by rw [hd₀]; rfl) (by rw [hd₀]; rfl)) (by omega)
  let σ₂ := step θ σ₁ r₀ 0 0 0
  have hdst : (rule θ supp r₀).dst = md₁ := by rw [hd₀]; rfl
  have hdr₁ : σ₂.regs 1 = σ₁.regs 2 := by
    change env σ₁ 0 0 0 ((rule θ supp r₀).dr 1) = σ₁.regs 2; rw [hd₀]; rfl
  have hdr₂ : σ₂.regs 2 = σ₁.regs 3 := by
    change env σ₁ 0 0 0 ((rule θ supp r₀).dr 2) = σ₁.regs 3; rw [hd₀]; rfl
  have hdr₃ : σ₂.regs 3 = k := by
    change env σ₁ 0 0 0 ((rule θ supp r₀).dr 3) = k; rw [hd₀]; exact hk
  have h₂' : InMode σ₂ md₁ H inp := hdst ▸ h₂
  obtain ⟨p, q, s, hrec, hp, hq⟩ := (hdr₁ ▸ ha.step).load h₂'.wf
  rw [← hl] at hrec
  generalize decide (a ≠ .nil) = c at hrec
  refine h₂'.sumTo_step hrec (hrf c) (fun h₃ => ?_)
    (by rw [hf]; rfl) (by rw [hf]; rfl) (by rw [hf]; rfl) (by rw [hf]; rfl)
  let σ₃ := step θ σ₂ (rf c) p q s
  have h₃' : InMode σ₃ .eval σ₃.heap inp := by
    have : (rule θ supp (rf c)).dst = .eval := by rw [hf]; rfl
    exact (this ▸ h₃).self
  have hr₁ : σ₃.regs 1 = p := by
    change env σ₂ p q s ((rule θ supp (rf c)).dr 1) = p; rw [hf]; rfl
  have hr₂ : σ₃.regs 2 = σ₂.regs 2 := by
    change env σ₂ p q s ((rule θ supp (rf c)).dr 2) = σ₂.regs 2; rw [hf]; rfl
  have hr₃ : σ₃.regs 3 = σ₂.n + 1 := by
    change env σ₂ p q s ((rule θ supp (rf c)).dr 3) = σ₂.n + 1; rw [hf]; rfl
  refine iha _ _ _ _ ⟨h₃', hr₁ ▸ hp.step, hr₂ ▸ hdr₂ ▸ hx.step.step, hr₃⟩ _ _
    fun r hr hb σ₄ h₄ hk₄ hv => ?_
  have hfr := h₄.frame_mem hk₄
  rw [hf] at hfr
  dsimp only [RuleData.basic, env, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val] at hfr
  rw [hdr₃] at hfr
  refine h₄.sumTo_step hfr hrr (fun h₅ => ?_) hsr hkr hrdr hwr
  exact .mono (hcont r hr hb q (σ₂.regs 2) σ₄ (h₅.mono h₃.heap)
    (hq.step.mono h₄.heap).step ((hdr₂ ▸ hx.step.step).mono h₄.heap).step hv.step)
    (by omega)

theorem EvalsTo.cons (ho : o.len = 4) {la lb : List (Run A)} (iha : EvalsTo θ supp a.hd x la)
    (ihb : EvalsTo θ supp a.tl x lb) : EvalsTo θ supp (.cons o a) x
      (la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out)) := by
  intro σ H k inp hσ m B h
  rw [plainValue_seq m la (fun _ => lb) fun r s => .cons r.out s.out]
  simp only [List.forall_mem_flatMap, List.forall_mem_map] at h
  have hC := codeCost_ge (supp := supp)
  refine hσ.sumTo_evalHd 4 ho (r₀ := .base .decode₄) (rf := fun b => .base (.frameCons b))
    (rr := .base .retCons₁) iha fun r hr hb q rx σ₄ h₅ hq hx hv => ?_
  refine ihb _ _ _ _ ⟨h₅.self, hq, hx, rfl⟩ _ _ fun s' hs hb' σ₆ h₆ hk₆ hv' => ?_
  refine h₆.sumTo_step (h₆.frame_mem hk₆) rfl fun h₇ => ?_
  exact .mono (h r hr s' hs (List.append_eq_nil_iff.2 ⟨hb, hb'⟩) _ (h₇.mono h₅.heap) rfl
    ⟨_, _, _, mem_heap_step σ₆ _ _ _ _, (hv.mono h₆.heap).step, hv'.step⟩)
    (by push_cast [Run.tick, Run.seq]; linarith)

theorem EvalsTo.ite (ho : o.len = 5) {la : List (Run A)} {L : Run A → List (Run A)}
    (iha : EvalsTo θ supp a.hd x la)
    (ihb : ∀ r ∈ la, r.out ≠ .nil → EvalsTo θ supp a.tl.hd x (L r))
    (ihc : ∀ r ∈ la, r.out = .nil → EvalsTo θ supp a.tl.tl x (L r)) :
    EvalsTo θ supp (.cons o a) x
      (la.flatMap fun r => (L r).map fun s => (r.seq s).tick s.out) := by
  intro σ H k inp hσ m B h
  rw [plainValue_seq m la L fun _ s => s.out]
  simp only [List.forall_mem_flatMap, List.forall_mem_map] at h
  have hC := codeCost_ge (supp := supp)
  refine hσ.sumTo_evalHd 5 ho (r₀ := .base .decode₅) (rf := fun b => .base (.frameIte b))
    (rr := .base .retIte) iha fun r hr hb q rx σ₄ h₅ hq hx hv => ?_
  have ih : EvalsTo θ supp (bif decide (r.out ≠ .nil) then a.tl.hd else a.tl.tl) x (L r) := by
    by_cases hn : r.out = .nil
    · simpa [hn] using ihc r hr hn
    · simpa [hn] using ihb r hr hn
  obtain ⟨y₁, y₂, y₃, hy, -, -⟩ := hv.load h₅.wf
  generalize decide (r.out ≠ .nil) = d at hy ih
  cases d
  all_goals
    refine h₅.sumTo_step hy rfl fun h₆ => ?_
    obtain ⟨z₁, z₂, z₃, hz, hz₁, hz₂⟩ := hq.step.load h₆.wf
    generalize decide (a.tl ≠ .nil) = e at hz
    cases e <;> refine h₆.sumTo_step hz rfl fun h₇ => ?_ <;>
      exact ih _ _ _ _ ⟨h₇, by first | exact hz₁.step | exact hz₂.step,
        hx.step.step, rfl⟩ _ _ fun s' hs hb' σ' hσ' hk' hv' =>
          .mono (h r hr s' hs (List.append_eq_nil_iff.2 ⟨hb, hb'⟩) σ' hσ' hk' hv')
            (by push_cast [Run.tick, Run.seq]; linarith)

end Cslib.Circuits.Arithmetic.Separation.Uni
