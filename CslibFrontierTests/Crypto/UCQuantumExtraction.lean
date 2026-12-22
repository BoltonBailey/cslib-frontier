/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.FirstHit

/-!
# First-hit comparison on two eleven-bit cells

A one-bit address selects the cell for a coherent query. We then read cell
`true` classically. Even a score that sees both the read and the extraction
outcome changes by at most one half on a unit vector.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Extraction

open Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum
  OracleLayout OracleHistory Extraction RoutedOracle

private abbrev Device := (Fin 1 ⊕ Fin 11) ⊕ ROWires Bool 11

private noncomputable abbrev layout : DBLayout Device Bool 11 := roLayout.map Function.Embedding.inr

private abbrev address : Fin 1 ↪ Device := Function.Embedding.inl.trans Function.Embedding.inl

private abbrev answer : Fin 11 ↪ Device := Function.Embedding.inr.trans Function.Embedding.inl

private theorem wires : layout.QueryWires address answer :=
  ⟨⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩,
    ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩,
    fun _ _ h => Sum.inl_ne_inr (Sum.inl_injective h)⟩

private noncomputable def probe : ProbOracleComp (ClosedPorts Device) (Fin 11 → Bool) :=
  PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨_, layout.queryEmb address answer wires,
    .unitary (typedQueryGate (fun _ => .refl _) fun b => some (b 0))⟩)) fun _ =>
      readStep (fun _ => .refl _) layout true PFunctor.FreeM.pure

private theorem cost : DBLocal layout 2 probe :=
  .query address answer wires (fun b => some (b 0)) _
    (.read true PFunctor.FreeM.pure fun v => .pure v)

example {Ref : Type} [Fintype Ref] [DecidableEq Ref] (t : Fin 11 → Bool)
    (f : (Fin 11 → Bool) → Option Bool → ℝ)
    (hf : ∀ a i, 0 ≤ f a i) (hf' : ∀ a i, f a i ≤ 1)
    (ψ : EuclideanSpace ℂ (ClosedDev Device Ref)) (hψ : ‖ψ‖ = 1) :
    |massFirst (layout.firstHitMeas Ref t) probe ψ f -
      massLast (layout.firstHitMeas Ref t) probe ψ f| ≤ 1 / 2 := by
  refine (cost.abs_massFirst_sub_massLast_le Ref t f hf hf' ψ).trans ?_
  rw [hψ, show (2 : ℝ) / 2 ^ 11 = (1 / 32 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  norm_num

end CslibFrontierTests.Crypto.Extraction
