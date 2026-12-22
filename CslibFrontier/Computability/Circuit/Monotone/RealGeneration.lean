/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Monotone.Generation
public import CslibFrontier.Computability.Communication.Lifting.ComparisonSimulation
public import CslibFrontier.Computability.Pebbling.Reversible
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Monotone.RealFormula
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Pebbling.RealLifting

/-!
# Generation lower bounds for monotone real computation

Give each vertex as many copies as there are rows of the index gadget used for real lifting.
The real protocol lower bound for finding a violated pebbling clause then applies to the
balanced search protocol on the generating formula. Unfolding a circuit into a formula also
transfers this bound to circuit depth.

## Main results

* `le_clog_leafSize_of_realFormula_generationFn` bounds the logarithm of the number of
  input leaves from below in terms of reversible pebbling space.
* `le_depth_of_realCircuit_generationFn` gives the corresponding depth lower bound.

These original bounds use arbitrary real-valued monotone operations of arity at most two,
including constants. Evaluation needs to agree with the Boolean function only on Boolean inputs.
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.Communication.Lifting Cslib.Pebbling

variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} {t : V} {d : ℕ}
  {σ : Signature} {I : Interpretation σ ℝ}

/-- A visiting price of at least `d` forces exponentially many input leaves of any
monotone real formula for generation with eight-bit addresses. -/
theorem le_clog_leafSize_of_realFormula_generationFn
    (hwf : WellFounded G.Adj) (hne : ¬ ReversiblePebblable G (d - 1) t)
    (hσ : ∀ op, σ.Arity op ≤ 2) (hI : ∀ op, Monotone (I op))
    {F : Formula σ (generationInputSize G IndexAddress)}
    (hF : ∀ x : BitString (generationInputSize G IndexAddress),
      F.eval I (fun i => if x i then 1 else 0) = if generationFn G t IndexAddress x then 1 else 0) :
    d ≤ 9300 * Nat.clog 2 F.leafSize + 3115 := by
  obtain ⟨p, hp, hdepth⟩ := exists_realProtocol_of_computes_generationFn (t := t) hwf
    (fun (a : IndexAddress) (b : IndexAddress → Bool) => b a) hσ hI hF
  have := le_real_depth_of_pebblingClause hne p hp
  omega

/-- The same generation function requires linear depth in the visiting price even
for monotone real circuits with unrestricted gate count. -/
theorem le_depth_of_realCircuit_generationFn
    (hwf : WellFounded G.Adj) (hne : ¬ ReversiblePebblable G (d - 1) t)
    (hσ : ∀ op, σ.Arity op ≤ 2) (hI : ∀ op, Monotone (I op))
    {C : Circuit σ (generationInputSize G IndexAddress) 1}
    (hC : ∀ x : BitString (generationInputSize G IndexAddress),
      C.eval I (fun i => if x i then 1 else 0) 0 =
        if generationFn G t IndexAddress x then 1 else 0) :
    d ≤ 9300 * C.depth + 3115 := by
  have h := le_clog_leafSize_of_realFormula_generationFn hwf hne hσ hI
    (F := C.toFormula 0) (fun x => (C.eval_toFormula 0 I _).trans (hC x))
  have hsize := Formula.leafSize_le_pow_depth (Formula.fanInAtMost_of_arity_le hσ (C.toFormula 0))
  have hclog := Nat.clog_mono_right 2 hsize
  rw [Nat.clog_pow 2 _ (by decide)] at hclog
  have := C.depth_toFormula_le 0
  omega

end Cslib.Circuits.Monotone
