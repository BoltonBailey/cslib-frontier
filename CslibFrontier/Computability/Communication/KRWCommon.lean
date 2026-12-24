/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Complexity.Classes.P.Slices
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared KRW Reduction, Protocol, and Polynomial-Time Uniformity Helpers

Shared building blocks factored out across the Karchmer–Raz–Wigderson (KRW) communication and
formula-complexity modules (`KRWUniversal`, `MultiplexorHalfDuplexXORKRW`, and
`XorPeriodAndMuxSensitivityKRW`):

* **Formula-depth restriction and zero-arity helpers (`formulaDepth_eq_zero_of_arity_eq_zero`,
  `formulaDepth_le_of_literal_sub`):** zero-depth evaluation for `0`-bit Boolean functions and
  monotone formula-depth pullbacks along depth-`0` literal/constant substitutions.
* **Deterministic protocol reduction helpers (`ecomplexity_le_of_comap_map`,
  `depth_bind_comap_map_le`):** input/output protocol reductions and sequential `bind`/`comap`/`map`
  depth bounds.
* **Bit-list slicing (`drop_take_ofList_eq_ofFn`):** extracting contiguous
  windows from raw `List Bool` inputs as `List.ofFn` (for `List.ofFn` itself, see
  `Cslib.ForMathlib.List.drop_take_ofFn` in `CslibFrontier.Foundations.Data.List.OfFnPositions`).
* **Super-logarithmic `∉ NC¹` amplification (`notMem_NC_one_of_depth_amplification`):** shared
  diagonalization refuter turning linear depth growth `K * (α * S - c)` against `log₂ n + 1 ≤ β * S`
  into `L ∉ NC 1`.
* **Iterated polynomial-time slice membership (`polyTime_log_div`, `polyTime_two_pow_log_div`,
  `ofSlices_mem_P_of_iteratedHead`):** shared `P encBits` uniformity
  engine for threshold-guarded slice languages evaluated by `iterateWith`.

## Main results

* `Cslib.Communication.formulaDepth_eq_zero_of_arity_eq_zero`: every `0`-ary Boolean function has
  formula depth `0`.
* `Cslib.Communication.formulaDepth_le_of_literal_sub`: depth-`0` literal/constant substitution
  does not increase De Morgan formula depth.
* `Cslib.Communication.ecomplexity_le_of_comap_map`: deterministic communication complexity
  reduction via `Protocol.comap` and `Protocol.map`.
* `Cslib.Communication.depth_bind_comap_map_le`: depth bound for sequential
  `comap`–`bind`–`comap`–`map` protocol composition.
* `Cslib.Communication.notMem_NC_one_of_depth_amplification`: super-logarithmic depth
  amplification implies `L ∉ NC 1`.
* `Cslib.Communication.ofSlices_mem_P_of_iteratedHead`: polynomial-time slice-language membership
  from bounded `iterateWith` evaluation.
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM
open scoped Cslib.Circuits

/-- Every constant function on `0` bits has De Morgan formula depth `0`. -/
theorem formulaDepth_eq_zero_of_arity_eq_zero {k : ℕ} (hk : k = 0)
    (h : BooleanFunction k) : formulaDepth h = 0 := by
  subst hk
  have hcomp : (Cslib.Circuits.Formula.const (h Fin.elim0) :
      Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature 0).Computes
      Cslib.Circuits.Boolean.interpretation h := fun x => by
    simp only [Cslib.Circuits.Formula.eval_const, Subsingleton.elim x Fin.elim0]
  exact Nat.eq_zero_of_le_zero ((formulaDepth_le hcomp).trans (by simp))

/-- Substituting depth-`0` formulas (literals and constants) into a Boolean function `g` yields a
function `f` with `formulaDepth f ≤ formulaDepth g`. -/
theorem formulaDepth_le_of_literal_sub {n m : ℕ} {f : BooleanFunction m}
    {g : BooleanFunction n}
    (s : Fin n → Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature m)
    (hs0 : ∀ i, (s i).depthWith binaryCost = 0)
    (heval : ∀ x : BitString m,
      g (fun i => (s i).eval Cslib.Circuits.Boolean.interpretation x) = f x) :
    formulaDepth f ≤ formulaDepth g := by
  obtain ⟨F, hF, hdF⟩ := exists_computes_depthWith_eq_formulaDepth g
  have hcomp : (F.bind s).Computes Cslib.Circuits.Boolean.interpretation f := fun x => by
    rw [Cslib.Circuits.Formula.eval_bind, hF, heval]
  exact (formulaDepth_le hcomp).trans
    ((Cslib.Circuits.Formula.depthWith_bind_le (c := 0) (fun i => (hs0 i).le) F).trans_eq hdF)

/-- Dropping `off` bits and taking `len` bits from a raw bit list `w` agrees with `List.ofFn` of
the corresponding slice of `ofList w.length w`. -/
theorem drop_take_ofList_eq_ofFn (w : List Bool) {off len : ℕ}
    (hb : off + len ≤ w.length) :
    (w.drop off).take len =
      List.ofFn (fun i : Fin len => ofList w.length w ⟨off + i.val, by omega⟩) :=
  List.ext_getElem
    (by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega)
    fun i hi _ => by
      simp only [List.length_take, List.length_drop] at hi
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, ofList,
        List.getD_eq_getElem _ _ (by omega : off + i < w.length)]

/-- Deterministic communication complexity reduction along input maps `(fa, fb)` and output decoder
`g`: if any valid `R'`-answer on `(fa x, fb y)` decodes under `g` to a valid `R`-answer on `(x, y)`,
then `Protocol.ecomplexity R A B ≤ Protocol.ecomplexity R' A' B'`. -/
theorem ecomplexity_le_of_comap_map {X Y Z X' Y' Z' : Type*}
    {R : X → Y → Z → Prop} {R' : X' → Y' → Z' → Prop}
    {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (fa : X → X') (fb : Y → Y') (g : Z' → Z)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z',
      (fa x ∈ A' → fb y ∈ B' → R' (fa x) (fb y) z') → R x y (g z')) :
    Protocol.ecomplexity R A B ≤ Protocol.ecomplexity R' A' B' :=
  Protocol.le_ecomplexity_iff.mpr fun p hp =>
    (Protocol.ecomplexity_le_depth (p := (p.comap fa fb).map g) fun x hx y hy => by
      simpa only [Protocol.run_map, Protocol.run_comap] using
        h x hx y hy (p.run (fa x) (fb y)) fun hfa hfb => hp _ hfa _ hfb).trans_eq
      (by simp only [Protocol.depth_map, Protocol.depth_comap])

/-- Sequential composition of a `comap`'d outer protocol `p` with a `comap`/`map`'d inner protocol
`q` has depth at most `p.depth + q.depth`. -/
theorem depth_bind_comap_map_le {X Y Z₁ Z₂ Z₃ X₁ Y₁ X₂ Y₂ : Type*}
    (p : Protocol X₁ Y₁ Z₁) (a₁ : X → X₁) (b₁ : Y → Y₁)
    (q : Protocol X₂ Y₂ Z₂) (a₂ : Z₁ → X → X₂) (b₂ : Z₁ → Y → Y₂) (f : Z₁ → Z₂ → Z₃) :
    ((p.comap a₁ b₁).bind fun i => (q.comap (a₂ i) (b₂ i)).map (f i)).depth ≤ p.depth + q.depth :=
  (Protocol.depth_bind_le (d := q.depth) fun _ => by
    rw [Protocol.depth_map, Protocol.depth_comap]).trans_eq (by rw [Protocol.depth_comap])

/-- Shared `∉ NC 1` diagonalization refuter from super-logarithmic depth amplification: if for
every threshold `M` there exist `n, K : ℕ` and `S : ℝ` with `M < S`, `M < K`,
`log₂ n + 1 ≤ β * S`, and `K * (α * S - c) ≤ formulaDepth (L.slice n)`, then `L ∉ NC 1`. -/
theorem notMem_NC_one_of_depth_amplification (L : Language Bool)
    {α β c : ℝ} (hα : 0 < α)
    (hamp : ∀ M : ℕ, ∃ (n K : ℕ) (S : ℝ),
      (M : ℝ) < S ∧ (M : ℝ) < (K : ℝ) ∧
      ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ β * S ∧
      (K : ℝ) * (α * S - c) ≤ (formulaDepth (L.slice n) : ℝ)) :
    L ∉ NC 1 := by
  intro hmem
  obtain ⟨C, hC⟩ := mem_NC_one_iff_formulaDepth_le.1 hmem
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((2 * max c 0) / α)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((2 * β * (C : ℝ)) / α)
  obtain ⟨n, K, S, hSM, hKM, hlog, hfd⟩ := hamp (max M₁ M₂)
  have hM₁_lt : (M₁ : ℝ) < S := lt_of_le_of_lt (by exact_mod_cast le_max_left M₁ M₂) hSM
  have hM₂_lt : (M₂ : ℝ) < (K : ℝ) := lt_of_le_of_lt (by exact_mod_cast le_max_right M₁ M₂) hKM
  have hS_pos : 0 < S := lt_of_le_of_lt (Nat.cast_nonneg _) hM₁_lt
  have hc_le : c ≤ (α / 2) * S := by
    have h1 : 2 * max c 0 < (M₁ : ℝ) * α := (div_lt_iff₀ hα).1 hM₁
    have h2 : (M₁ : ℝ) * α < S * α := mul_lt_mul_of_pos_right hM₁_lt hα
    linarith [le_max_left c 0]
  have hcoeff : β * (C : ℝ) < (K : ℝ) * (α / 2) := by
    have h1 : 2 * β * (C : ℝ) < (M₂ : ℝ) * α := (div_lt_iff₀ hα).1 hM₂
    have h2 : (M₂ : ℝ) * α < (K : ℝ) * α := mul_lt_mul_of_pos_right hM₂_lt hα
    linarith
  have hCn : (formulaDepth (L.slice n) : ℝ) ≤ (C : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hC n
  have hstrict : (C : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) < (formulaDepth (L.slice n) : ℝ) := by
    calc (C : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)
        ≤ (C : ℝ) * (β * S) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg C)
      _ = (β * (C : ℝ)) * S := by ring
      _ < ((K : ℝ) * (α / 2)) * S := mul_lt_mul_of_pos_right hcoeff hS_pos
      _ = (K : ℝ) * ((α / 2) * S) := by ring
      _ ≤ (K : ℝ) * (α * S - c) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg K)
      _ ≤ (formulaDepth (L.slice n) : ℝ) := hfd
  linarith

/-- For any divisor `d` and positive `n`, `2 ^ (d * (Nat.log 2 n / d)) ≤ n`. -/
theorem two_pow_mul_log_div_le (d : ℕ) {n : ℕ} (hn : 0 < n) :
    2 ^ (d * (Nat.log 2 n / d)) ≤ n :=
  (Nat.pow_le_pow_right two_pos (Nat.mul_div_le (Nat.log 2 n) d)).trans
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt hn))

/-- Any polynomial-time `ℕ`-valued function bounded by `Nat.log 2 w.length` has unary-encoded
power `2 ^ f w` computable in polynomial time. -/
private theorem polyTime_two_pow_of_le_log {f : List Bool → ℕ}
    (hf : ComputableInPolyTime f encBits encUnary)
    (hle : ∀ w : List Bool, f w ≤ Nat.log 2 w.length) :
    ComputableInPolyTime (fun w : List Bool => 2 ^ f w) encBits encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_two_pow.comp hf)
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits (.const 1)) fun w => by
      rcases Nat.eq_zero_or_pos w.length with h0 | hpos
      · have hf0 : f w = 0 := by
          have := hle w
          rw [h0, Nat.log_zero_right] at this
          omega
        rw [hf0, pow_zero]
        omega
      · have := (Nat.pow_le_pow_right two_pos (hle w)).trans (Nat.pow_log_le_self 2 (by omega))
        omega

/-- `w ↦ Nat.log 2 w.length / d` is computable in polynomial time (unary output). -/
theorem polyTime_log_div (d : ℕ) :
    ComputableInPolyTime (fun w : List Bool => Nat.log 2 w.length / d) encBits encUnary := by
  polytime

/-- `w ↦ 2 ^ (Nat.log 2 w.length / d)` is computable in polynomial time (unary output). -/
theorem polyTime_two_pow_log_div (d : ℕ) :
    ComputableInPolyTime (fun w : List Bool => 2 ^ (Nat.log 2 w.length / d)) encBits encUnary :=
  polyTime_two_pow_of_le_log (polyTime_log_div d) fun _ => Nat.div_le_self _ _

/-- Shared `P encBits` membership engine for threshold-guarded slice languages computed by
`iterateWith` followed by reading bit `0` of an output bit-list projection. -/
theorem ofSlices_mem_P_of_iteratedHead {Par S : Type}
    (slice : (n : ℕ) → BooleanFunction n) (threshold : ℕ)
    (encP : Par ↪ List Bool) (encS : S ↪ List Bool)
    (par : List Bool → Par) (k : List Bool → ℕ) (init : List Bool → S)
    (step : Par → S → S) (outBits : S → List Bool)
    (hpar : ComputableInPolyTime par encBits encP)
    (hk : ComputableInPolyTime k encBits encUnary)
    (hinit : ComputableInPolyTime init encBits encS)
    (hstep : ComputableInPolyTime (fun q : Par × S => step q.1 q.2) (encProd encP encS) encS)
    (hout : ComputableInPolyTime outBits encS encBits)
    (bound : List Bool → ℕ) (hbound : PolyBounded (fun w => (encBits w).length) bound)
    (hlen : ∀ w i, i ≤ k w → (encS ((step (par w))^[i] (init w))).length ≤ bound w)
    (heq : ∀ w, slice w.length (ofList w.length w) =
      if threshold ≤ w.length then ((outBits ((step (par w))^[k w] (init w)))[0]?).getD false
      else false) :
    (Language.ofSlices slice : Set (List Bool)) ∈ P encBits := by
  refine ofSlices_mem_P ?_
  have hiter := ComputableInPolyTime.iterateWith (step := step) hpar hk hinit hstep
    (bound := bound) hbound hlen
  have hfn : (fun w : List Bool => slice w.length (ofList w.length w)) = fun w =>
      if threshold ≤ w.length then
        ((outBits ((step (par w))^[k w] (init w)))[0]?).getD false
      else false := funext heq
  rw [hfn]
  polytime

end Cslib.Communication
