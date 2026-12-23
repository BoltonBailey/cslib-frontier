/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WilliamsSeparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.LinarithCast

/-!
# Unconditional `DSPACE(n)` lower bounds against uniform `{NOT, AND, OR, XOR}` circuits

Following [SibgatullinWilliams2026] and [Shalunov2025], combining the
`O(√(g log g) + log |enc|)`-space evaluator for unbounded-fan-in `{NOT, AND, OR, XOR}` circuits
(`Cslib.Complexity.UnboundedCircuitSpace.computableInSpace_eval_unboundedXorCircuit`) with
space-bounded composition (`ComputableInTimeAndSpace.comp_space`) and configuration-counting time
bounds (`ComputableInTimeAndSpace.exists_time_two_pow`) proves that any language decided by a
`u(n)`-space-uniform family of unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate
count `s(n)` (`∀ᶠ n in atTop, (C n).size ≤ s n`) — with **no** bound on gate fan-ins or total wire
count — belongs to
`DSPACE encBits (fun n => u n + √(s n · (⌊log₂ (s n)⌋ + 1)) + ⌊log₂ n⌋)`
(`SpaceUniformUnboundedXorSize_subset_DSPACE`).

Together with the deterministic space hierarchy theorem (`Cslib.Complexity.DSPACE_ssubset_DSPACE`,
[Stearns, Hartmanis and Lewis][StearnsHartmanisLewis1965]) and the budgeted space diagonalization
(`Cslib.Complexity.spaceDiagonal`), this yields unconditional separations of linear deterministic
space `DSPACE(n)` from `o(n)`-space-uniform (and in particular `L`-uniform) unbounded-fan-in
`{NOT, AND, OR, XOR}` circuits of eventual size `n² / (⌊log₂ n⌋ + 1)²` and `⌊n ^ (2 - ε)⌋₊` for
every `ε > 0`, witnessed explicitly by `{x | spaceDiagonal (fun n => 4 * n) x = true}`.

## Source → Lean mapping

* **Uniform circuit classes**: `SpaceUniformUnboundedXorSize u s` formalizes languages decided by
  single-output `Circuit Unbounded.extSignature n 1` families under
  `Unbounded.extInterpretation (modGate 2)` of eventual gate count
  `∀ᶠ n in atTop, (C n).size ≤ s n` whose binary encoding
  `encUnary n ↦ Unbounded.encExtCircuit 1 ⟨n, C n⟩` is generated on a deterministic `MultiTapeTM`
  in space `O(u n)` (with no fan-in or wire-count bound); `LUniformUnboundedXorSize s` specializes
  to `ComputableInLogSpace` generators. Requiring `∀ᶠ n in atTop, (C n).size ≤ s n` (rather than a
  pointwise bound at `n = 0`, where `Wire 0 0` is uninhabited so every `0`-input circuit has size at
  least `1`) ensures bounds with `s 0 = 0` do not collapse the classes to `∅`, and makes
  non-membership assert the genuine infinitely-often lower bound
  `∃ᶠ n in atTop, s n < (C n).size`.
* **Uniform space simulation**: `SpaceUniformUnboundedXorSize_subset_DSPACE` and
  `LUniformUnboundedXorSize_subset_DSPACE` lift `computableInSpace_eval_unboundedXorCircuit` to
  `DSPACE encBits`.
* **Unconditional `DSPACE` separations & explicit diagonal witness**:
  `SpaceUniformUnboundedXorSize_ssubset_DSPACE`,
  `setOf_spaceDiagonal_notMem_SpaceUniformUnboundedXorSize`,
  `SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id`,
  `SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id`,
  `LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id`, and
  `LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id`, combining the simulation with
  `Cslib.Complexity.DSPACE_ssubset_DSPACE` and `Cslib.Complexity.spaceDiagonal`.
* **Scope**: uniformity is explicit full-circuit generation in space `O(u n)`
  (`encUnary n ↦ Unbounded.encExtCircuit 1 ⟨n, C n⟩`) rather than `DLOGTIME` direct-connection
  uniformity; the gate basis is unbounded-fan-in `{NOT, AND, OR, XOR}` with arbitrary fan-in and
  wire count.

## Main definitions

* `Cslib.Complexity.UnboundedCircuitSpace.SpaceUniformUnboundedXorSize`:
  `u`-space-uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate count `s`.
* `Cslib.Complexity.UnboundedCircuitSpace.LUniformUnboundedXorSize`:
  logspace-uniform (`ComputableInLogSpace`) unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of
  eventual gate count `s`.

## Main results

* `Cslib.Complexity.UnboundedCircuitSpace.LUniformUnboundedXorSize_eq_SpaceUniformUnboundedXorSize`:
  `L`-uniform unbounded `{NOT, AND, OR, XOR}` circuits coincide with
  `(⌊log₂ n⌋ + 1)`-space-uniform circuits.
* `Cslib.Complexity.UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_subset_DSPACE`:
  `SpaceUniformUnboundedXorSize u s ⊆ DSPACE encBits (u + √(s log s) + log n)`.
* `Cslib.Complexity.UnboundedCircuitSpace.LUniformUnboundedXorSize_subset_DSPACE`:
  `LUniformUnboundedXorSize s ⊆ DSPACE encBits (√(s log s) + log n)`.
* `Cslib.Complexity.UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_ssubset_DSPACE`:
  general space-constructible `S` separation.
* `SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id`,
  `SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id`:
  `DSPACE(n)` strictly contains `o(n)`-space-uniform `{NOT, AND, OR, XOR}` circuits of eventual
  size `n² / (⌊log₂ n⌋ + 1)²` and `⌊n ^ (2 - ε)⌋₊`.
* `LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id`,
  `LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id`:
  `L`-uniform linear-space circuit lower bounds.
* `setOf_spaceDiagonal_notMem_SpaceUniformUnboundedXorSize`:
  non-membership of the explicit diagonal language `{x | spaceDiagonal (fun n => 4 * S n) x = true}`
  in `SpaceUniformUnboundedXorSize u s` (which belongs to `DSPACE encBits S` by
  `Cslib.Complexity.setOf_spaceDiagonal_mem_DSPACE` whenever `SpaceConstructible S`).

## References

* [D. Sibgatullin and R. Williams, *Space-Efficient Simulations Beyond Multitape Turing Machines*,
  ECCC TR26-223, 2026][SibgatullinWilliams2026]
* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*,
  arXiv:2504.20950, 2025][Shalunov2025]
* [R. E. Stearns, J. Hartmanis, P. M. Lewis II, *Hierarchies of memory limited
  computations*][StearnsHartmanisLewis1965]
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM Filter

/-! ### 1. Uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuit classes -/

/-- **`u`-space-uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate count
`s`**: languages `L : Language Bool` decided by a family of single-output unbounded-fan-in
`{NOT, AND, OR, XOR}` circuits `C n` satisfying `∀ᶠ n in atTop, (C n).size ≤ s n` whose binary
description `1^n ↦ ⟨n, C n⟩` (from `encUnary` to `Unbounded.encExtCircuit 1`) is computable by a
deterministic multitape Turing machine in space `O(u n)` (with no bound on gate fan-ins or total
wire count). The eventual size bound prevents size functions with `s 0 = 0` from collapsing the
class to `∅`, so non-membership asserts the genuine infinitely-often lower bound
`∃ᶠ n in atTop, s n < (C n).size`. -/
@[expose] def SpaceUniformUnboundedXorSize (u s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.extSignature n 1) (c₁ c₂ : ℕ) (t : ℕ → ℕ),
    ComputableInTimeAndSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) t (fun n => c₁ * u n + c₂) ∧
    (∀ n, (C n).Computes (Unbounded.extInterpretation (modGate 2)) (single (L.slice n))) ∧
    ∀ᶠ n in atTop, (C n).size ≤ s n}

/-- **`L`-uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate count `s`**:
languages decided by a logspace-uniform (`Circuit.IsLogspaceUniform Unbounded.encExtOp`) family
of single-output unbounded-fan-in `{NOT, AND, OR, XOR}` circuits satisfying
`∀ᶠ n in atTop, (C n).size ≤ s n`. -/
@[expose] def LUniformUnboundedXorSize (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.extSignature n 1),
    Circuit.IsLogspaceUniform Unbounded.encExtOp C ∧
    (∀ n, (C n).Computes (Unbounded.extInterpretation (modGate 2)) (single (L.slice n))) ∧
    ∀ᶠ n in atTop, (C n).size ≤ s n}

/-- `L`-uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuits coincide with
`(⌊log₂ n⌋ + 1)`-space-uniform circuits. -/
theorem LUniformUnboundedXorSize_eq_SpaceUniformUnboundedXorSize (s : ℕ → ℕ) :
    LUniformUnboundedXorSize s = SpaceUniformUnboundedXorSize (fun n => Nat.log2 n + 1) s := by
  ext L
  constructor
  · rintro ⟨C, ⟨t, c, hgen⟩, hC, hsize⟩
    refine ⟨C, c, 0, t, hgen.mono (fun _ => le_rfl) fun n => ?_, hC, hsize⟩
    simp only [encUnary_apply, List.length_replicate, Nat.add_zero, le_rfl]
  · rintro ⟨C, c₁, c₂, t, hgen, hC, hsize⟩
    refine ⟨C, ⟨t, c₁ + c₂, hgen.mono (fun _ => le_rfl) fun n => ?_⟩, hC, hsize⟩
    simp only [encUnary_apply, List.length_replicate]
    nlinarith

/-- `SpaceUniformUnboundedXorSize` is monotone in both the eventual uniformity space and eventual
gate count. -/
theorem SpaceUniformUnboundedXorSize_mono {u₁ u₂ s₁ s₂ : ℕ → ℕ}
    (hu : ∀ᶠ n in atTop, u₁ n ≤ u₂ n) (hs : ∀ᶠ n in atTop, s₁ n ≤ s₂ n) :
    SpaceUniformUnboundedXorSize u₁ s₁ ⊆ SpaceUniformUnboundedXorSize u₂ s₂ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu
  rintro L ⟨C, c₁, c₂, t, hgen, hC, hsize⟩
  refine ⟨C, c₁, c₂ + c₁ * (Finset.range N).sup u₁, t,
    hgen.mono (fun _ => le_rfl) fun n => ?_, hC,
    hsize.and hs |>.mono fun _ ⟨h1, h2⟩ => h1.trans h2⟩
  by_cases hge : N ≤ n
  · have := Nat.mul_le_mul_left c₁ (hN n hge)
    omega
  · have := Nat.mul_le_mul_left c₁
      (Finset.le_sup (f := u₁) (Finset.mem_range.mpr (Nat.lt_of_not_ge hge)))
    omega

/-! ### 2. Space-bounded simulation of uniform `{NOT, AND, OR, XOR}` circuits -/

private theorem mul_log2_le_of_le {a b : ℕ} (h : a ≤ b) :
    a * (Nat.log2 a + 1) ≤ b * (Nat.log2 b + 1) :=
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.log2_mono_le h) 1)

private theorem bigO_encNat_succ {α : Type*} {f g : α → ℕ}
    (h : (fun a => Nat.log2 (f a)) ≼ g) :
    (fun a => (encNat (f a + 1)).length) ≼ g :=
  BigOLe.trans ⟨2, fun _ => (length_encNat_le_log2_add_two le_rfl).trans (by omega)⟩ h

/-- Space-bounded instance formatter: given a `u`-space generator for a circuit family `C`, formats
each input `x` into `⟨x.length, C x.length, fun i => x[i.val]⟩` in space `O(u |x| + log |x|)`
with logarithmic encoded-instance length `O(u |x| + log |x|)`. -/
private theorem computableInO_unboundedXorInstance {u : ℕ → ℕ}
    {C : ∀ n, Circuit Unbounded.extSignature n 1} {c₁ c₂ : ℕ} {tgen : ℕ → ℕ}
    (hgen : ComputableInTimeAndSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) tgen (fun n => c₁ * u n + c₂)) :
    let inst : List Bool → UnboundedXorCircuitValueInstance :=
      fun x => ⟨x.length, C x.length, fun i => x[i.val]⟩
    ∃ tInst,
      ComputableInO inst encBits encUnboundedXorCircuitValue tInst
        (fun x => u x.length + Nat.log2 x.length) ∧
      (fun x => Nat.log2 (encUnboundedXorCircuitValue (inst x)).length) ≼
        (fun x => u x.length + Nat.log2 x.length) := by
  intro inst
  let gen : ℕ → Σ n, Circuit Unbounded.extSignature n 1 := fun n => ⟨n, C n⟩
  obtain ⟨Klen, hKlen⟩ := (hgen.mono (fun _ => le_rfl) fun n => by
    simp only [encUnary_apply, List.length_replicate, le_rfl]).exists_log2_output_le
    (s := fun m => c₁ * u m + c₂)
  set U : List Bool → ℕ := fun x => u x.length + Nat.log2 x.length
  have hu : (fun x : List Bool => u x.length) ≼ U := .of_le fun _ => Nat.le_add_right _ _
  have hl : (fun x : List Bool => Nat.log2 x.length) ≼ U := .of_le fun _ => Nat.le_add_left _ _
  have hN : (fun x : List Bool => (encNat (x.length + 1)).length) ≼ U := bigO_encNat_succ hl
  have hm_log : (fun x : List Bool =>
      Nat.log2 ((Unbounded.encExtCircuit 1 (gen x.length)).length + 1)) ≼ U :=
    ⟨Klen * (c₁ + c₂ + 1), fun x => by
      have h := hKlen x.length
      simp only [encUnary_apply, List.length_replicate] at h
      exact h.trans (by
        dsimp only [U]
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left Klen (by nlinarith))⟩
  have hlog_circ : (fun x : List Bool =>
      (encNat ((Unbounded.encExtCircuit 1 (gen x.length)).length + 1)).length) ≼ U :=
    BigOLe.trans ⟨1, fun _ => by simpa only [one_mul] using length_encNat_le_log2 le_rfl⟩ hm_log
  obtain ⟨tlen, clen, hlen⟩ := ComputableInLogSpace.bitsLength
  obtain ⟨cA, hcirc⟩ := hlen.comp_space hgen
  obtain ⟨cB, hframed⟩ := hcirc.comp_space
    (Encodings.frameT.computableInTimeAndSpace (encIn := Unbounded.encExtCircuit 1)
      (encOut := encDelimited encBits)
      (f := fun c : Σ n, Circuit Unbounded.extSignature n 1 => Unbounded.encExtCircuit 1 c)
      fun c => by rw [encDelimited_apply, encBits_apply, Encodings.frameT_run])
  have hframed_bigO : ComputableInO
      (fun x : List Bool => Unbounded.encExtCircuit 1 (gen x.length))
      encBits (encDelimited encBits) _ U :=
    ComputableInO.of_bounds hframed (.refl _) (by
      simp only [Function.comp_apply, encBits_apply, encUnary_apply, List.length_replicate]
      bigO)
  obtain ⟨tid, cid, hid_c⟩ := ComputableInLogSpace.id (encIn := encBits)
  have hid_bigO : ComputableInO (fun x : List Bool => x) encBits encBits tid U :=
    ComputableInO.of_bounds hid_c (.refl tid) (by
      simp only [encBits_apply]
      bigO)
  have hinst_enc (x : List Bool) :
      encUnboundedXorCircuitValue (inst x) =
        encDelimited encBits (Unbounded.encExtCircuit 1 (gen x.length)) ++ encBits x := by
    simp only [inst, gen, encUnboundedXorCircuitValue_apply, encProd_apply, encDelimited_apply,
      encBits_apply]
    congr 1
    exact List.ofFn_getElem
  have hlog_inst : (fun x : List Bool => Nat.log2 (encUnboundedXorCircuitValue (inst x)).length) ≼
      U := by
    refine BigOLe.trans (v := fun x =>
        Nat.log2 ((Unbounded.encExtCircuit 1 (gen x.length)).length + 1) + Nat.log2 x.length + 2)
      (.of_le fun x => ?_) (by bigO)
    have hlen_eq : (encUnboundedXorCircuitValue (inst x)).length =
        2 * (Unbounded.encExtCircuit 1 (gen x.length)).length + 1 + x.length := by
      simp only [hinst_enc, List.length_append, encDelimited_apply, length_delimit, encBits_apply]
    set m := (Unbounded.encExtCircuit 1 (gen x.length)).length + 1
    have h1 := Nat.log2_mono_le (show (encUnboundedXorCircuitValue (inst x)).length ≤
      2 * m + x.length by omega)
    have h2 := Nat.log2_add_le_sum (2 * m) x.length
    have h3 := Nat.log2_two_mul_le m
    omega
  exact ⟨_, (hframed_bigO.append hid_bigO hinst_enc).weaken (.refl _) (by bigO), hlog_inst⟩

/-- **Core uniform simulation** (following [SibgatullinWilliams2026] and [Shalunov2025]): every
`u`-space-uniform family of unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate count
`s` (`∀ᶠ n in atTop, (C n).size ≤ s n`) is decided in deterministic space
`O(u n + √(s n · (⌊log₂ (s n)⌋ + 1)) + ⌊log₂ n⌋)` with no restriction on gate fan-ins or wire
count. -/
theorem SpaceUniformUnboundedXorSize_subset_DSPACE (u s : ℕ → ℕ) :
    SpaceUniformUnboundedXorSize u s ⊆
      DSPACE encBits
        (fun n => u n + Nat.sqrt (s n * (Nat.log2 (s n) + 1)) + Nat.log2 n) := by
  rintro L ⟨C, c₁, c₂, tgen, hgen, hC, hsize⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsize
  let inst (x : List Bool) : UnboundedXorCircuitValueInstance :=
    ⟨x.length, C x.length, fun i => x[i.val]⟩
  obtain ⟨tInst, ⟨cInst, hinst_comp⟩, hlog_inst⟩ := computableInO_unboundedXorInstance hgen
  obtain ⟨tEval, cEval, hEval⟩ := computableInSpace_eval_unboundedXorCircuit
  obtain ⟨cComp, hAll⟩ := hinst_comp.comp_space hEval
  set R : List Bool → ℕ :=
    fun x => u x.length + Nat.sqrt (s x.length * (Nat.log2 (s x.length) + 1)) + Nat.log2 x.length
  have hul : (fun x : List Bool => u x.length + Nat.log2 x.length) ≼ R :=
    .of_le fun _ => Nat.add_le_add_right (Nat.le_add_right _ _) _
  have hN_len : (fun x : List Bool => (encNat (x.length + 1)).length) ≼ R :=
    bigO_encNat_succ (.of_le fun _ => Nat.le_add_left _ _)
  have hlog_R : (fun x : List Bool => Nat.log2 (encUnboundedXorCircuitValue (inst x)).length) ≼ R :=
    hlog_inst.trans hul
  have hlog_enc_R : (fun x : List Bool =>
      (encNat ((encUnboundedXorCircuitValue (inst x)).length + 1)).length) ≼ R :=
    bigO_encNat_succ hlog_R
  set M := (Finset.range N).sup (fun n => (C n).size)
  have hsqrt_R : (fun x : List Bool =>
      Nat.sqrt ((C x.length).size * (Nat.log2 (C x.length).size + 1))) ≼ R :=
    .of_le_linear 1 (Nat.sqrt (M * (Nat.log2 M + 1))) fun x => by
      have hle : Nat.sqrt ((C x.length).size * (Nat.log2 (C x.length).size + 1)) ≤
          Nat.sqrt (s x.length * (Nat.log2 (s x.length) + 1)) +
            Nat.sqrt (M * (Nat.log2 M + 1)) := by
        by_cases hge : N ≤ x.length
        · exact (Nat.sqrt_le_sqrt (mul_log2_le_of_le (hN x.length hge))).trans
            (Nat.le_add_right _ _)
        · exact (Nat.sqrt_le_sqrt (mul_log2_le_of_le (Finset.le_sup (f := fun m => (C m).size)
            (Finset.mem_range.mpr (Nat.lt_of_not_ge hge))))).trans (Nat.le_add_left _ _)
      dsimp only [R]
      omega
  obtain ⟨Ctot, hCtot⟩ : (fun x : List Bool =>
      cComp * (cInst * (u x.length + Nat.log2 x.length + 1) +
        cEval * (Nat.sqrt ((C x.length).size * (Nat.log2 (C x.length).size + 1)) +
          Nat.log2 (encUnboundedXorCircuitValue (inst x)).length + 1) +
        (encNat (x.length + 1)).length +
        (encNat ((encUnboundedXorCircuitValue (inst x)).length + 1)).length + 1)) ≼ R := by
    bigO
  obtain ⟨kF, QF, hfinF, tmF, htmF⟩ :=
    hAll.mono (fun _ => le_rfl) fun x => by simpa only [inst, encBits_apply] using hCtot x
  have hfn_eq (x : List Bool) : (C x.length).eval (Unbounded.extInterpretation (modGate 2))
      (fun i : Fin x.length => x[i.val]) 0 = indicator L x := by
    have hcomp := congrFun (hC x.length (fun i : Fin x.length => x[i.val])) 0
    simp only [single, Language.slice] at hcomp
    rw [hcomp, List.ofFn_getElem, Bool.eq_iff_iff]
    simp only [indicator, decide_eq_true_eq, ite_eq_left_iff, Bool.false_eq_true, imp_false,
      not_not]
    exact Iff.rfl
  exact mem_DSPACE_iff.mpr ⟨Ctot, Ctot, _, kF, QF, hfinF, tmF, fun x =>
    ⟨by simpa only [Function.comp_apply, inst, hfn_eq, encBool_apply,
        Function.Embedding.coeFn_mk] using (htmF x).1, (htmF x).2.1,
      by simpa only [R, encBits_apply, Nat.mul_add, Nat.mul_one] using (htmF x).2.2⟩⟩

/-- **`L`-uniform corollary**: any language decided by an `L`-uniform family of unbounded-fan-in
`{NOT, AND, OR, XOR}` circuits of eventual gate count `s n` (`∀ᶠ n in atTop, (C n).size ≤ s n`)
belongs to `DSPACE encBits (fun n => Nat.sqrt (s n * (Nat.log2 (s n) + 1)) + Nat.log2 n)`. -/
theorem LUniformUnboundedXorSize_subset_DSPACE (s : ℕ → ℕ) :
    LUniformUnboundedXorSize s ⊆
      DSPACE encBits (fun n => Nat.sqrt (s n * (Nat.log2 (s n) + 1)) + Nat.log2 n) := by
  rw [LUniformUnboundedXorSize_eq_SpaceUniformUnboundedXorSize]
  refine (SpaceUniformUnboundedXorSize_subset_DSPACE _ s).trans ?_
  exact DSPACE_mono_of_le_mul_add (C := 2) fun n => by omega

/-! ### 3. Unconditional `DSPACE` uniform circuit lower bounds -/

private theorem eventually_combined_dom {u s S : ℕ → ℕ}
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ S n)
    (hlog : ∀ c, ∀ᶠ n in atTop, c * Nat.log2 n + c ≤ S n)
    (hs : ∀ c, ∀ᶠ n in atTop, c * (s n * (Nat.log2 (s n) + 1)) + c ≤ S n ^ 2) :
    ∀ c, ∀ᶠ n in atTop,
      c * (u n + Nat.sqrt (s n * (Nat.log2 (s n) + 1)) + Nat.log2 n) + c ≤ S n := by
  intro c
  filter_upwards [hu (3 * c + 1), eventually_mul_sqrt_add_le_of_mul_add_le_sq hs (3 * c + 1),
    hlog (3 * c + 1)] with n h1 h2 h3
  nlinarith

/-- **General space-constructible uniform `{NOT, AND, OR, XOR}` circuit lower bound**:
for any space-constructible `S` with `⌊log₂ n⌋ = o(S n)`, any uniformity space `u = o(S)`, and
any gate bound `s` with `s(n) · (⌊log₂ (s n)⌋ + 1) = o(S(n)²)`, `DSPACE(S)` strictly contains
`SpaceUniformUnboundedXorSize u s`. -/
theorem SpaceUniformUnboundedXorSize_ssubset_DSPACE {u s S : ℕ → ℕ}
    (hS : SpaceConstructible S)
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ S n)
    (hlog : ∀ c, ∀ᶠ n in atTop, c * Nat.log2 n + c ≤ S n)
    (hs : ∀ c, ∀ᶠ n in atTop, c * (s n * (Nat.log2 (s n) + 1)) + c ≤ S n ^ 2) :
    SpaceUniformUnboundedXorSize u s ⊂ DSPACE encBits S := by
  obtain ⟨c₀, hS', hlog', hEq⟩ :=
    exists_shift_of_eventually_log2_le hS ((hlog 1).mono fun _ h => by omega)
  exact (SpaceUniformUnboundedXorSize_subset_DSPACE u s).trans_ssubset
    (lt_of_lt_of_eq (DSPACE_ssubset_DSPACE hS' hlog' fun c =>
      (eventually_combined_dom hu hlog hs c).mono fun _ h => h.trans (Nat.le_add_right _ _)) hEq)

/-- **Explicit separating diagonal witness** for uniform `{NOT, AND, OR, XOR}` circuits:
proves `{x | spaceDiagonal (fun n => 4 * S n) x = true} ∉ SpaceUniformUnboundedXorSize u s`
(when `SpaceConstructible S`, membership in `DSPACE encBits S` follows from
`Cslib.Complexity.setOf_spaceDiagonal_mem_DSPACE` via `SpaceConstructible.const_mul`). -/
theorem setOf_spaceDiagonal_notMem_SpaceUniformUnboundedXorSize {u s S : ℕ → ℕ}
    (hlog_le : ∀ n, Nat.log2 n ≤ S n)
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ S n)
    (hlog : ∀ c, ∀ᶠ n in atTop, c * Nat.log2 n + c ≤ S n)
    (hs : ∀ c, ∀ᶠ n in atTop, c * (s n * (Nat.log2 (s n) + 1)) + c ≤ S n ^ 2) :
    {x | spaceDiagonal (fun n => 4 * S n) x = true} ∉ SpaceUniformUnboundedXorSize u s := by
  intro hmem
  exact setOf_spaceDiagonal_notMem_DSPACE
    (G := fun n => 4 * S n) (fun n => Nat.mul_le_mul_left 4 (hlog_le n))
    (fun c => (eventually_combined_dom hu hlog hs c).mono fun _ h => by omega)
    (SpaceUniformUnboundedXorSize_subset_DSPACE u s hmem)

private theorem eventually_log2_o_id : ∀ c, ∀ᶠ n in atTop, c * Nat.log2 n + c ≤ n := by
  intro c
  have h1 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 1
    (show (0 : ℝ) < (c + 1 : ℕ) by positivity) one_pos
  filter_upwards [h1] with n hn
  simp only [add_zero, pow_one, Real.rpow_one, ← Nat.log2_eq_log_two] at hn
  cast_nlinarith

private theorem eventually_sq_div_log2_sq_dom_id :
    ∀ c, ∀ᶠ n in atTop,
      c * ((n ^ 2 / (Nat.log2 n + 1) ^ 2) *
        (Nat.log2 (n ^ 2 / (Nat.log2 n + 1) ^ 2) + 1)) + c ≤ n ^ 2 := fun c =>
  (eventually_sq_div_log2_sq_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl) c).mono
    fun _ hn =>
      (Nat.add_le_add_right (Nat.mul_le_mul_left c (mul_log2_le_of_le (le_max_right _ _))) c).trans
        hn

private theorem eventually_rpow_sub_dom_id {ε : ℝ} (hε : 0 < ε) :
    ∀ c : ℕ, ∀ᶠ n : ℕ in atTop,
      c * (⌊(n : ℝ) ^ (2 - ε)⌋₊ * (Nat.log2 ⌊(n : ℝ) ^ (2 - ε)⌋₊ + 1)) + c ≤ n ^ 2 := fun c =>
  (eventually_rpow_lt_two_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl)
    (sub_lt_self 2 hε) c).mono fun _ hn =>
      (Nat.add_le_add_right (Nat.mul_le_mul_left c (mul_log2_le_of_le (le_max_right _ _))) c).trans
        hn

/-! ### 4. Headline `DSPACE(n)` uniform `{NOT, AND, OR, XOR}` circuit lower bounds -/

/-- **Unconditional `DSPACE(n)` uniform circuit lower bound (`n² / (⌊log₂ n⌋ + 1)²` gates)**
(following [SibgatullinWilliams2026] and [Shalunov2025]): for any uniformity space `u = o(n)`,
`DSPACE(n)` strictly contains `u`-space-uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of
size `n² / (⌊log₂ n⌋ + 1)²` (with arbitrary fan-in and up to `Θ(n⁴ / log⁴ n)` wires). -/
theorem SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id {u : ℕ → ℕ}
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ n) :
    SpaceUniformUnboundedXorSize u (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits (fun n => n) :=
  SpaceUniformUnboundedXorSize_ssubset_DSPACE spaceConstructible_id
    hu eventually_log2_o_id eventually_sq_div_log2_sq_dom_id

/-- **Subquadratic-exponent `DSPACE(n)` uniform circuit lower bound** (following
[SibgatullinWilliams2026] and [Shalunov2025]): for every `ε > 0` and `u = o(n)`, `DSPACE(n)`
strictly contains `u`-space-uniform `{NOT, AND, OR, XOR}` circuits of size `⌊n ^ (2 - ε)⌋₊`. -/
theorem SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id {u : ℕ → ℕ}
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ n) {ε : ℝ} (hε : 0 < ε) :
    SpaceUniformUnboundedXorSize u (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) ⊂
      DSPACE encBits (fun n => n) :=
  SpaceUniformUnboundedXorSize_ssubset_DSPACE spaceConstructible_id
    hu eventually_log2_o_id (eventually_rpow_sub_dom_id hε)

/-- **`L`-uniform `DSPACE(n)` separation at `n² / (⌊log₂ n⌋ + 1)²` gates** (following
[SibgatullinWilliams2026] and [Shalunov2025]). -/
theorem LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id :
    LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits (fun n => n) := by
  rw [LUniformUnboundedXorSize_eq_SpaceUniformUnboundedXorSize]
  exact SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id fun c =>
    (eventually_log2_o_id (2 * c)).mono fun _ hn => by nlinarith

/-- **`L`-uniform `DSPACE(n)` separation at `⌊n ^ (2 - ε)⌋₊` gates** (`∀ ε > 0`; following
[SibgatullinWilliams2026] and [Shalunov2025]). -/
theorem LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id {ε : ℝ} (hε : 0 < ε) :
    LUniformUnboundedXorSize (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) ⊂
      DSPACE encBits (fun n => n) := by
  rw [LUniformUnboundedXorSize_eq_SpaceUniformUnboundedXorSize]
  exact SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id
    (fun c => (eventually_log2_o_id (2 * c)).mono fun _ hn => by nlinarith) hε

end Cslib.Complexity.UnboundedCircuitSpace
