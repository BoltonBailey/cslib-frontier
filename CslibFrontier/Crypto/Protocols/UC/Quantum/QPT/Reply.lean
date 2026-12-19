/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentCompGrowth
import CslibFrontier.Crypto.Protocols.UC.PPT.WordCodec
import CslibFrontier.Tactic.RealizePPT

/-! # Reply bounds for composed quantum machines

A length bound on supported middle replies lets the caller run under a new reply cap.
The theorem concerns support and does not require any bound on imported-call counts.
-/

public section
noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

namespace QMachine.IsDepReplyBounded

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LJ J : (κ : ℕ) → ιJ κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {ci : ∀ κ, ιI κ → ℕ} {cj : ∀ κ, ιJ κ → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) (J κ) (LE κ) (E κ)}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) (I κ) (LJ κ) (J κ)}
  {iI : DepWordInterface I} {iJ : DepWordInterface J} {iE : DepWordInterface E}

/-- Composition preserves the caller's uniform reply bound after rebasing its
middle reply cap. No runtime or state-growth bound on the callee is needed. -/
theorem comp (hA : QMachine.IsDepReplyBounded A iJ iE lj)
    (hB : QMachine.IsDepReplyBounded B iI iJ li) :
    QMachine.IsDepReplyBounded (fun k C => (A k C).comp (B k C)) iI iE li := by
  obtain ⟨bound, hbound, hreply⟩ := hA
  obtain ⟨cap, hcap, fits⟩ := hB.exists_computable_cap
  let rebase (p : PPTParam n) := p.withCap (cap p)
  have hp : ComputableInPolyTime rebase (encPPTParam n) (encPPTParam n) := by
    realize_ppt [rebase, PPTParam.withCap]
  refine ⟨bound ∘ rebase, hbound.comp hp.polyBounded_length, fun p q pos s x hx => ?_⟩
  rw [QMachine.comp_handle_run, QMachine.host_runFrom_wireMap] at hx
  simp only [ProbOracleComp.simulate_map, simulate_wireMap_wireMap, qpt_simps,
    OracleComp.mem_supportWith_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hreply (rebase p) q _ s.1 y.1
    (AsymComp.runFrom_nonincreasing (B := B) (li := li) (lj := lj) (iI := iI) (iJ := iJ) p
      (cap p) (fits p) (fun _ => 0) (fun _ _ _ _ _ => le_rfl) (compWires.trans pos) _
      (((A p.secParam p.corrupted).handle q).run s.1) s.2 y hy).1

end QMachine.IsDepReplyBounded

end Cslib.Crypto.Protocols.UC.Quantum
