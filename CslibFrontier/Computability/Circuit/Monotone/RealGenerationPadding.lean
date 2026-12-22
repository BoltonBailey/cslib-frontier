/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
import CslibFrontier.Computability.Circuit.Monotone.GenerationLowerBound
import CslibFrontier.Computability.Circuit.Monotone.GenerationPadding
import CslibFrontier.Computability.Circuit.Monotone.GenerationSpan
import CslibFrontier.Computability.Circuit.Monotone.RealGeneration
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Pebbling.ReversiblePTC

/-!
# One monotone function hard for real formulas, real circuits of small depth and span programs

Take the alphabet of eight-bit addresses for generation on the Paul–Tarjan–Celoni graphs.
The real lifting theorem applies with this alphabet, and it has enough letters for the rank
lower bound over every field. Selecting the largest parameter that fits gives simultaneous
lower bounds at every sufficiently large length.

## Main results

* `Cslib.Circuits.Monotone.exists_linear_circuit_hard_real_formula` gives the original
  simultaneous separation. The function has a linear-size monotone Boolean circuit.
  Its monotone real circuit depth is at least of order `n / log n`, and monotone real
  formulas and monotone span programs require size exponential in `n / log n`.
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.Communication.Lifting Cslib.Pebbling Finset

/-- Even after padding, a lower bound on reversible space yields a lower bound on the
number of input leaves used by a monotone real formula. -/
private theorem le_clog_leafSize_of_realFormula_generationFn_wiring {V : Type} [Fintype V]
    [DecidableEq V] {G : Digraph V} {t : V} {d n : ℕ} {σ : Signature} {I : Interpretation σ ℝ}
    (hwf : WellFounded G.Adj) (hne : ¬ ReversiblePebblable G (d - 1) t)
    (incl : Fin (generationInputSize G IndexAddress) ↪ Fin n)
    (hσ : ∀ op, σ.Arity op ≤ 2) (hI : ∀ op, Monotone (I op))
    {F : Formula σ n} (hF : ∀ x : BitString n,
      F.eval I (fun i => if x i then 1 else 0) =
        if generationFn G t IndexAddress (x ∘ incl) then 1 else 0) :
    d ≤ 9300 * Nat.clog 2 F.leafSize + 3115 := by
  let : Nonempty V := ⟨t⟩
  have hpos := Fintype.card_pos.trans_le (card_le_generationInputSize G IndexAddress)
  let : Nonempty (Fin (generationInputSize G IndexAddress)) := ⟨⟨0, hpos⟩⟩
  let ret := Function.invFun incl
  have hret : Function.LeftInverse ret incl := Function.leftInverse_invFun incl.injective
  rw [← Formula.leafSize_rename ret F]
  apply le_clog_leafSize_of_realFormula_generationFn hwf hne hσ hI
  intro x
  rw [Formula.eval_rename]
  have hr := hF (x ∘ ret)
  rw [show (x ∘ ret) ∘ incl = x from funext fun i => congrArg x (hret i)] at hr
  exact hr

/-- For each sufficiently large input length there exists a monotone Boolean function with
at most four Boolean circuit gates per input and simultaneous lower bounds on monotone span
program rows over any field, monotone real formula input leaves and monotone real circuit depth.
Both real models allow arbitrary monotone operations of arity at most two. -/
theorem exists_linear_circuit_hard_real_formula (n : ℕ) (hn : 2 ^ 70 ≤ n) :
    ∃ f : BooleanFunction n, Monotone f ∧
      (∃ C : Circuit signature n 1, C.Computes interpretation (single f) ∧ C.size ≤ 4 * n) ∧
      (∀ {K : Type*} [Field K] (P : MonotoneSpanProgram K (Fin n)),
        (∀ x : BitString n, P.Accepts (univ.filter fun i => x i = true) ↔ f x = true) →
          2 ^ (n / (2 ^ 56 * Nat.log 2 n)) < P.size) ∧
      ∀ (σ : Signature) (I : Interpretation σ ℝ), (∀ op, σ.Arity op ≤ 2) →
        (∀ op, Monotone (I op)) →
        (∀ F : Formula σ n, (∀ x : BitString n,
          F.eval I (fun i => if x i then 1 else 0) = if f x then 1 else 0) →
          2 ^ (n / (2 ^ 56 * Nat.log 2 n)) < F.leafSize) ∧
        ∀ D : Circuit σ n 1, (∀ x : BitString n,
          D.eval I (fun i => if x i then 1 else 0) 0 = if f x then 1 else 0) →
          n / (2 ^ 56 * Nat.log 2 n) < D.depth := by
  obtain ⟨k, hk, hfit, hgap⟩ := exists_generation_parameter (n := n) 33 22 32
    (by decide) (by decide) hn
  have hk₈ : 8 ≤ k := by omega
  have wf := wellFounded_ptcSinkDAG k
  have hd := ncard_pred_ptcSinkDAG_le_two k
  have hprice := not_reversiblePebblable_ptcSink hk₈
  have hA : Fintype.card IndexAddress = 256 := by
    simp [IndexAddress]
  have hm := (generationInputSize_ptcSinkDAG_le (a := 33) hk₈ IndexAddress
    (by rw [hA]; decide)).trans hfit
  let g := generationFn (ptcSinkDAG k) (ptcSink k) IndexAddress
  let incl := Fin.castLEEmb hm
  obtain ⟨C, hC, hs⟩ := exists_monotoneCircuit_generationFn _ (ptcSink k) IndexAddress wf hd
  obtain ⟨hmono, hsize⟩ := monotone_and_exists_circuit_of_wiring incl hC hs
  let q := n / (2 ^ 56 * Nat.log 2 n)
  change q < 2 ^ (k - 22) at hgap
  have hexp : 2 ^ (k - 8) = 2 ^ (k - 22) * 2 ^ 14 := by
    rw [← Nat.pow_add, show k - 22 + 14 = k - 8 by omega]
  refine ⟨fun x => g (x ∘ incl), hmono, hsize, ?_, ?_⟩
  · intro K inst P hP
    obtain ⟨Q, hQ, hQ'⟩ := exists_spanProgram_of_wiring incl g P hP
    have hlow := two_pow_le_six_mul_spanProgramSize_generationFn_of_card_le
      (d := 2 ^ (k - 8)) (A := IndexAddress) (by omega) wf hprice Q hQ'
    have hlt : q + 3 ≤ 2 ^ (k - 8) / 4 := by
      have := Nat.zero_le q
      omega
    have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) hlt).trans hlow
    rw [Nat.pow_add] at ht
    have := Nat.two_pow_pos q
    change 2 ^ q < P.size
    omega
  · intro σ I hσ hI
    have H (F : Formula σ n) (hF : ∀ x : BitString n,
        F.eval I (fun i => if x i then 1 else 0) = if g (x ∘ incl) then 1 else 0) :
        2 ^ q < F.leafSize := by
      have hl := le_clog_leafSize_of_realFormula_generationFn_wiring (d := 2 ^ (k - 8))
        wf hprice incl hσ hI (F := F) hF
      exact Nat.pow_lt_of_lt_clog (by omega)
    refine ⟨H, fun D hD => ?_⟩
    have ht := H (D.toFormula 0) (fun x => (D.eval_toFormula 0 I _).trans (hD x))
    have hle := Formula.leafSize_le_pow_depth (Formula.fanInAtMost_of_arity_le hσ (D.toFormula 0))
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (ht.trans_le hle)).trans_le (D.depth_toFormula_le 0)

end Cslib.Circuits.Monotone
