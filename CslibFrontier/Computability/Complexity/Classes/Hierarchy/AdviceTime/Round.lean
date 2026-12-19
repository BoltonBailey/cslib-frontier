/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Defs
public import CslibFrontier.Computability.Complexity.Problems.MissingString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Counter

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic greedy minority-bit round machine for the advice time hierarchy

Internal engine module implementing one dyadic greedy minority-bit round (`dyadicRoundStep`) over
`RoundState` and its iterated `MultiTapeTM` complexity (`exists_computableInO_dyadicBlockRun`),
together with the exact correspondence to `MissingString.greedyMinorityRun`
(`dyadicRoundStep_iterate_eq_greedyMinorityRun`).

Each round evaluates all surviving candidates via `candEval` in a single linear streaming pass,
computes the minority bit via `ComputableInOWithOutput.streamFold_pair_final`, filters survivors
via `computableInO_streamFlatMapWith`, and records the chosen bit at the target offset using
linear-time `ComputableInOWithOutput.bitsEq`. Iterating via `iterate_unary_stream_sum` preserves
the geometric halving sum `∑ i, |active| / 2 ^ i`.

## Main definitions

* `Cslib.Complexity.AdviceTime.BlockParams`, `Cslib.Complexity.AdviceTime.encBlockParams`:
  constant block parameters and their encoding.
* `Cslib.Complexity.AdviceTime.RoundState`, `Cslib.Complexity.AdviceTime.encRoundState`:
  per-round loop state and its encoding.
* `Cslib.Complexity.AdviceTime.dyadicRoundStep`: one greedy minority-bit halving round.
* `Cslib.Complexity.AdviceTime.roundStateWeight`: per-candidate round-cost weight.

## Main results

* `Cslib.Complexity.AdviceTime.dyadicRoundStep_iterate_eq_greedyMinorityRun`: exact agreement
  between iterated `dyadicRoundStep` and `MissingString.greedyMinorityRun`.
* `Cslib.Complexity.AdviceTime.exists_computableInO_dyadicBlockRun`: geometric-sum native
  `MultiTapeTM` complexity bound for iterating `dyadicRoundStep`.
-/

public section

namespace Cslib.Complexity.AdviceTime

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Cslib.Complexity.MissingString

/-! ### 1. Padded-description transducer and list-encoding length helpers -/

private theorem length_decodePaddedDesc_le (bs : List Bool) :
    (decodePaddedDesc bs).length ≤ bs.length := by
  unfold decodePaddedDesc
  have h1 : ((bs.dropWhile (! ·)).tail).length ≤ (bs.dropWhile (! ·)).length := by
    simp only [List.length_tail]
    omega
  exact h1.trans (List.IsSuffix.length_le (List.dropWhile_suffix _))

private def decodePaddedDescT : Transducer Bool Bool where
  q₀ := false
  step q b := if q then (true, [b]) else (b, [])
  final _ := []
  length_step_le q b := by cases q <;> simp
  length_final_le _ := by simp

private theorem decodePaddedDescT_run_true (bs : List Bool) :
    decodePaddedDescT.run true bs = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [Transducer.run_cons]
    simpa [decodePaddedDescT] using ih

private theorem decodePaddedDescT_run_false (bs : List Bool) :
    decodePaddedDescT.run false bs = decodePaddedDesc bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [Transducer.run_cons]
    cases b
    · simpa [decodePaddedDescT, decodePaddedDesc] using ih
    · simpa [decodePaddedDescT, decodePaddedDesc] using decodePaddedDescT_run_true rest

private theorem computableInDegree_decodePaddedDesc :
    ComputableInDegree decodePaddedDesc encBits encBits 1 1 :=
  ComputableInDegree.of_transducer decodePaddedDescT fun bs => by
    rw [show decodePaddedDescT.q₀ = false from rfl, decodePaddedDescT_run_false]
    rfl

private theorem length_encList_bits_le_listMax (L : List (List Bool)) :
    (encList encBits L).length ≤ L.length * (2 * listMax List.length L + 2) :=
  (length_encList_le encBits L (b := listMax List.length L) fun _ hu => le_listMax hu).trans
    (Nat.mul_le_mul_left _ (by omega))

private theorem length_encList_tagged_le (f : List Bool → Bool) (L : List (List Bool)) :
    (encList (encProd encBool encBits) (L.map fun a => (f a, a))).length ≤
      L.length * (4 * listMax List.length L + 12) := by
  have hmem : ∀ p ∈ L.map fun a => (f a, a),
      (encProd encBool encBits p).length ≤ 2 * listMax List.length L + 5 := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    have hlu := le_listMax (f := List.length) hu
    enc_len
  refine (length_encList_le (encProd encBool encBits) _ hmem).trans ?_
  rw [List.length_map]
  exact Nat.mul_le_mul_left _ (by omega)

/-! ### 2. Generic linear-in-length streaming map and unary iteration -/

private theorem streamEmit_const_map {π α β : Type*} {encB : β ↪ List Bool}
    (f : π × α → β) (p : π) (L : List α) :
    streamEmit (fun q : π × α => q.1) (fun q => encList encB [f q]) p L =
      encList encB (L.map fun a => f (p, a)) := by
  induction L with
  | nil => simp [streamEmit, encList_nil]
  | cons a rest ih =>
    dsimp only [streamEmit]
    rw [ih, List.map_cons, encList_cons, encList_cons, encList_nil, List.append_nil]

private theorem streamMap_step_bound {c1 ce cn pLen aLen v X : ℕ}
    (hp : pLen + 1 ≤ X) (hv : v + aLen + pLen + 1 ≤ X) :
    cn * (2 * pLen + 1 + aLen + 1) + c1 * (ce * (v + 1) + 1) + pLen + pLen + aLen + 1 ≤
      (c1 * (ce + 1) + 4 * cn + 8) * X := by
  have h1 : c1 * (ce * (v + 1) + 1) ≤ c1 * (ce + 1) * X := by
    have hle : ce * (v + 1) + 1 ≤ (ce + 1) * X := by
      have hmul := Nat.mul_le_mul_left ce (by omega : v + 1 ≤ X)
      rw [Nat.add_mul, one_mul]
      omega
    exact (Nat.mul_le_mul_left c1 hle).trans_eq (by ring)
  have h2 : cn * (2 * pLen + 1 + aLen + 1) ≤ 4 * cn * X :=
    (Nat.mul_le_mul_left cn (by omega : 2 * pLen + 1 + aLen + 1 ≤ 4 * X)).trans_eq (by ring)
  have hK : (c1 * (ce + 1) + 4 * cn + 8) * X = c1 * (ce + 1) * X + 4 * cn * X + 8 * X := by ring
  omega

private theorem length_encList_map_le {π α β : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : π × α → β} {Sf : π × α → ℕ} {ce : ℕ}
    (he_len : ∀ q : π × α, (encList encB [f q]).length ≤ ce * (Sf q + 1))
    (p : π) (L : List α) :
    (encList encB (L.map fun a => f (p, a))).length ≤
      ce * (L.length + 1) * ((encP p).length +
        listMax (fun a => Sf (p, a) + (encA a).length) L + 1) := by
  set M := (encP p).length + listMax (fun a => Sf (p, a) + (encA a).length) L + 1
  rw [length_encList, List.map_map]
  have hbound : ∀ x ∈ L.map ((fun b => 2 * (encB b).length + 1) ∘ fun a => f (p, a)),
      x ≤ ce * M := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hma := le_listMax (f := fun a => Sf (p, a) + (encA a).length) ha
    have h1 : 2 * (encB (f (p, a))).length + 1 ≤ ce * (Sf (p, a) + 1) := by
      simpa only [encList_cons, encList_nil, List.append_nil, length_delimit] using he_len (p, a)
    exact h1.trans (Nat.mul_le_mul_left ce (by omega))
  calc (L.map ((fun b => 2 * (encB b).length + 1) ∘ fun a => f (p, a))).sum
      ≤ (L.map ((fun b => 2 * (encB b).length + 1) ∘ fun a => f (p, a))).length * (ce * M) :=
        List.sum_le_length_nsmul _ _ hbound
    _ = ce * L.length * M := by rw [List.length_map]; ring
    _ ≤ ce * (L.length + 1) * M :=
        Nat.mul_le_mul_right M (Nat.mul_le_mul_left ce (Nat.le_succ _))

private theorem add_mul_le_scale {k c K E A C : ℕ} (hk : k ≤ c) (hA : A ≤ K * C) :
    k * E + A ≤ (K + c) * (E + C + 1) := by
  have h1 : k * E ≤ (K + c) * E := Nat.mul_le_mul_right E (by omega)
  have h2 : A ≤ (K + c) * C := hA.trans (Nat.mul_le_mul_right C (Nat.le_add_right K c))
  calc k * E + A ≤ (K + c) * E + (K + c) * C := Nat.add_le_add h1 h2
    _ ≤ (K + c) * E + (K + c) * C + (K + c) := Nat.le_add_right _ _
    _ = (K + c) * (E + C + 1) := by ring

private theorem streamMap_outer_bound {c K cf ce E L X lM main : ℕ}
    (hlM : lM + 1 ≤ (L + 1) * X) (hmain : main ≤ K * ((L + 1) * X)) :
    c * (cf + E + main + lM + 1) ≤
      (c * (K + cf + 4) + ce + 1) * (E + (L + 1) * X + 1) := by
  have hinner : cf + E + main + lM + 1 ≤ (K + cf + 4) * (E + (L + 1) * X + 1) := by nlinarith
  calc c * (cf + E + main + lM + 1)
      ≤ c * ((K + cf + 4) * (E + (L + 1) * X + 1)) := Nat.mul_le_mul_left c hinner
    _ = c * (K + cf + 4) * (E + (L + 1) * X + 1) := by ring
    _ ≤ (c * (K + cf + 4) + ce + 1) * (E + (L + 1) * X + 1) :=
      Nat.mul_le_mul_right _ (by omega)

/-- Single-pass linear-in-length streaming `List.map` with a `ComputableInOWithOutput` callback. -/
private theorem computableInO_streamMapWith_inO {π α β : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : π × α → β} {Tf Sf : π × α → ℕ}
    (hf : ComputableInOWithOutput f (encProd encP encA) encB Tf Sf) :
    ComputableInOWithOutput (fun q : π × List α => q.2.map fun a => f (q.1, a))
      (encProd encP (encList encA)) (encList encB)
      (fun q => (encProd encP (encList encA) q).length +
        (q.2.length + 1) * ((encP q.1).length +
          listMax (fun a => Tf (q.1, a) + (encA a).length) q.2 + 1))
      (fun q => (encProd encP (encList encA) q).length +
        (q.2.length + 1) * ((encP q.1).length +
          listMax (fun a => Sf (q.1, a) + (encA a).length) q.2 + 1)) := by
  obtain ⟨ce, hce_comp, he_len⟩ :=
    ((ComputableInOWithOutput.of_linear
        (ComputableInDegree.of_delimit (encIn := encB) (encMid := encList encB) (f := fun b => [b])
          fun b => by rw [encList_cons, encList_nil, List.append_nil])).comp_linear hf).of_enc_eq
      (g := fun q : π × α => [f q]) fun _ => rfl
  obtain ⟨c1, -, k1, S1, hfin1, tm1, htm1⟩ := Internal.NormalForm.exactBounds hce_comp
  obtain ⟨cn, hn_tidy⟩ := Internal.NormalForm.linear (PairEncoding.fst (enc₁ := encP) (enc₂ := encA)
    (enc := encProd encP encA))
  obtain ⟨cf, hf_fin⟩ := computableInTimeAndSpace_of_const (encIn := encP) (encOut := encUnit) ()
  let lMax : π × List α → ℕ :=
    fun q => (encP q.1).length + listMax (fun a => (encA a).length) q.2
  let K : ℕ := c1 * (ce + 1) + 4 * cn + 8
  have hstep (G : π × α → ℕ) (q : π × List α) (j : ℕ) (hj : j < q.2.length) :
      cn * ((encProd encP encA (q.1, q.2[j])).length + 1) + c1 * (ce * (G (q.1, q.2[j]) + 1) + 1) +
        (encP q.1).length + (encP q.1).length + (encA q.2[j]).length + 1 ≤
        K * ((encP q.1).length + listMax (fun a => G (q.1, a) + (encA a).length) q.2 + 1) := by
    have hmax := le_listMax (f := fun a => G (q.1, a) + (encA a).length) (List.getElem_mem hj)
    rw [length_encProd]
    dsimp only
    exact streamMap_step_bound (by omega) (by omega)
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := fun q : π × List α => q.2.map fun a => f (q.1, a))
    (encIn := encProd encP (encList encA)) (encOut := encList encB)
    (encE := encList encB) (encF := encUnit) frameValueReader
    (fun a => delimit (encA a)) (fun a => delimit_ne_nil (encA a))
    (fun a rest => read_frameValueReader (encA a) rest)
    Prod.fst Prod.snd (fun q => by rw [encProd_apply]; rfl)
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hn_tidy)
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace ⟨k1, S1, hfin1, tm1, htm1⟩) hf_fin
    (fun q => by
      simpa only [encUnit_apply, List.append_nil] using (streamEmit_const_map f q.1 q.2).symm)
    (roundCost := fun q _ => K * ((encP q.1).length +
      listMax (fun a => Tf (q.1, a) + (encA a).length) q.2 + 1))
    (sMax := fun q => K * ((encP q.1).length +
      listMax (fun a => Sf (q.1, a) + (encA a).length) q.2 + 1))
    (lMax := lMax)
    (fun q j hj => by rw [streamState_const, streamState_const]; exact hstep Tf q j hj)
    (fun q j hj => by rw [streamState_const]; have := hstep Sf q j hj; omega)
    (fun q _ _ => by rw [streamState_const]; exact Nat.le_add_right _ _)
    (fun q j hj => (le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
  have hlmax_le (G : π × α → ℕ) (q : π × List α) :
      lMax q + 1 ≤ (q.2.length + 1) * ((encP q.1).length +
        listMax (fun a => G (q.1, a) + (encA a).length) q.2 + 1) :=
    (Nat.add_le_add_right (Nat.add_le_add_left (listMax_le fun a ha =>
      (Nat.le_add_left (encA a).length (G (q.1, a))).trans
        (le_listMax (f := fun a => G (q.1, a) + (encA a).length) ha)) (encP q.1).length) 1).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine ComputableInOWithOutput.of_bounds hc (c * (K + cf + 4) + ce + 1)
    (fun q => ?_) (fun q => ?_) (fun q => ?_)
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact streamMap_outer_bound (hlmax_le Tf q)
      ((by ring : q.2.length * (K * _) = K * (q.2.length * _)).trans_le
        (Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ (Nat.le_succ _))))
  · exact (Nat.mul_le_mul_left c (by omega)).trans
      (streamMap_outer_bound (hlmax_le Sf q)
        (Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  · exact ((length_encList_map_le (encP := encP) (encA := encA) he_len q.1 q.2).trans_eq
      (mul_assoc _ _ _)).trans (Nat.mul_le_mul (by omega) (by omega))

/-- Iterating `f : σ → σ` a unary count `n` times from `s`, charging the exact sum of per-step
costs `R (s, n) i` over `i < n`. -/
private theorem computableInO_iterate_unary_sum {σ : Type} {enc : σ ↪ List Bool}
    {f : σ → σ} {tN sN : σ → ℕ}
    (hnext : ComputableInOWithOutput f enc enc tN sN)
    {R : σ × ℕ → ℕ → ℕ} {Q B : σ × ℕ → ℕ}
    (hcost : ∀ x i, i < x.2 → tN (f^[i] x.1) + (enc (f^[i] x.1)).length +
      (enc (f^[i + 1] x.1)).length + 1 ≤ R x i)
    (hspace : ∀ x i, i < x.2 → sN (f^[i] x.1) ≤ Q x)
    (hstate : ∀ x i, i ≤ x.2 → (enc (f^[i] x.1)).length ≤ B x) :
    ComputableInOWithOutput (fun x : σ × ℕ => f^[x.2] x.1) (encProd enc encUnary) enc
      (fun x => (∑ i ∈ Finset.range x.2, R x i) + B x + 1)
      (fun x => Q x + B x + 1) := by
  obtain ⟨cN, hN, -⟩ := hnext
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const (encIn := enc) (encOut := encBits) []
  obtain ⟨cF, hF, -⟩ :=
    (ComputableInOWithOutput.id' (encMid := enc)).of_enc_eq
      (encC := encBits) (g := enc) fun _ => rfl
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum
    (f := f) (emit := fun _ => []) (finish := fun s => enc s) hN hE hF
    (R := fun x i => (cN + cE + 4) * R x i)
    (Q := fun x => (cN + cE + 2) * (Q x + 1)) (B := B)
    (fun x i hi => by have hr := hcost x i hi; clear * - hr; nlinarith)
    (fun x i hi => by have hs := hspace x i hi; clear * - hs; nlinarith)
    hstate
  have hplain : ComputableInTimeAndSpace (fun x : σ × ℕ => f^[x.2] x.1)
      (encProd enc encUnary) enc
      (fun x => c * (cF * ((enc (f^[x.2] x.1)).length + 1) +
        (∑ i ∈ Finset.range x.2, (cN + cE + 4) * R x i) + B x + 1))
      (fun x => c * (cF * ((enc (f^[x.2] x.1)).length + 1) +
        (cN + cE + 2) * (Q x + 1) + B x + 1)) := by
    obtain ⟨k, State, hfin, tm, htm⟩ := hc
    refine ⟨k, State, hfin, tm, fun x => ?_⟩
    simpa only [encBits_apply, List.map_const', List.flatten_replicate_nil, List.nil_append] using
      htm x
  have hscale {a b : ℕ} (h : a ≤ (cF + cN + cE + 8) * (b + 1)) :
      c * a ≤ (c * (cF + cN + cE + 8) + 2) * (b + 1) :=
    calc c * a ≤ c * ((cF + cN + cE + 8) * (b + 1)) := Nat.mul_le_mul_left c h
      _ = (c * (cF + cN + cE + 8)) * (b + 1) := by ring
      _ ≤ (c * (cF + cN + cE + 8) + 2) * (b + 1) := Nat.mul_le_mul_right _ (by omega)
  refine ComputableInOWithOutput.of_bounds hplain (c * (cF + cN + cE + 8) + 2)
    (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · have hB := hstate x x.2 le_rfl
    rw [← Finset.mul_sum]
    set S := ∑ i ∈ Finset.range x.2, R x i
    exact hscale (by clear * - hB; nlinarith)
  · have hB := hstate x x.2 le_rfl
    exact hscale (by clear * - hB; nlinarith)
  · have hB := hstate x x.2 le_rfl
    exact (by omega : (enc (f^[x.2] x.1)).length ≤ 1 * (Q x + B x + 1 + 1)).trans
      (Nat.mul_le_mul_right _ (by omega))

/-! ### 3. Single-candidate universal simulation (`candEval`) complexity -/

/-- Candidate evaluation key pairing block prefix, offset, advice-tail width, and clock budget. -/
private structure CandKey where
  prefixBits : List Bool
  pos : List Bool
  advTailLen : ℕ
  clock : ℕ

private enc_structure encCandKey : CandKey where
  prefixBits : encBits, pos : encBits, advTailLen : encUnary, clock : encNat

private theorem computableInO_universalAccepts :
    ComputableInOWithOutput universalAccepts eOut encBool
      (fun r => (eOut r).length) (fun r => (eOut r).length) := by
  have heq := (ComputableInOWithOutput.eq (encList encUnary)).comp
    ((ComputableInOWithOutput.const (encMid := encList encUnary) [eBit true]).prod
      (ComputableInOWithOutput.fst (encList encUnary) encBool))
  have h := (ComputableInOWithOutput.snd (encList encUnary) encBool).and' heq
  refine (h.of_enc_eq (encC := encBool) (g := universalAccepts) fun r => by
    simp only [Function.comp_apply, universalAccepts, eq_comm]).mono 64 (fun r => ?_) fun r => ?_
  all_goals
    enc_len [Function.comp_apply, show eBit true = 1 from rfl]

private theorem exists_computableInO_candDesc :
    ∃ dd ed ce : ℕ,
      (∀ w : List Bool, descLen (decodeDesc w) ≤ ce * (w.length + 1) ^ ed) ∧
      ComputableInOWithOutput
        (fun q : CandKey × List Bool => decodeDesc (decodePaddedDesc (q.2.drop q.1.advTailLen)))
        (encProd encCandKey encBits) eDesc
        (fun q => (encProd encCandKey encBits q).length +
          ((q.2.drop q.1.advTailLen).length + 1) ^ dd)
        (fun q => (encProd encCandKey encBits q).length +
          ((q.2.drop q.1.advTailLen).length + 1) ^ dd) := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨ce, hce⟩ := hdec.2
  have hra := encCandKey_advTailLen_inO.comp_linear
    (ComputableInOWithOutput.fst encCandKey encBits)
  have hpad := computableInDegree_decodePaddedDesc.inO_one.comp_linear
    ((ComputableInOWithOutput.snd encCandKey encBits).bitsDrop' hra)
  have hdesc := hdec.inO.comp hpad
  refine ⟨dd, ed, ce, fun w => by simpa only [descLen, encBits_apply] using hce w,
    hdesc.weaken_same 4 fun q => ?_⟩
  have hpow : ((decodePaddedDesc (q.2.drop q.1.advTailLen)).length + 1) ^ dd ≤
      ((q.2.drop q.1.advTailLen).length + 1) ^ dd :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (length_decodePaddedDesc_le _) 1) dd
  simp only [Function.comp_apply, encBits_apply]
  omega

private theorem computableInO_candSyms :
    ComputableInOWithOutput
      (fun q : CandKey × List Bool =>
        (encProd encBits encBits
          (q.1.prefixBits ++ q.1.pos, q.1.prefixBits ++ q.2.take q.1.advTailLen)).map eBit)
      (encProd encCandKey encBits) (encList encUnary)
      (fun q => (encProd encCandKey encBits q).length)
      (fun q => (encProd encCandKey encBits q).length) := by
  have hfst := ComputableInOWithOutput.fst encCandKey encBits
  have hg := encCandKey_prefixBits_inO.comp_linear hfst
  have hs := encCandKey_pos_inO.comp_linear hfst
  have hra := encCandKey_advTailLen_inO.comp_linear hfst
  have htake := (ComputableInOWithOutput.snd encCandKey encBits).bitsTake' hra
  have hpairBits :=
    ((hg.bitsAppend' hs).delimit'.bitsAppend' (hg.bitsAppend' htake)).of_enc_eq
      (encC := encBits)
      (g := fun q : CandKey × List Bool =>
        encProd encBits encBits
          (q.1.prefixBits ++ q.1.pos, q.1.prefixBits ++ q.2.take q.1.advTailLen))
      fun q => by simp [encProd_apply]
  exact (Universal.computableInO_map_eBit.comp hpairBits).weaken_same 64 fun q => by
    enc_len [encCandKey_apply, encCandKeyFields, List.length_take]

private theorem exists_computableInO_candInput :
    ∃ dd ed ce : ℕ,
      (∀ w : List Bool, descLen (decodeDesc w) ≤ ce * (w.length + 1) ^ ed) ∧
      ComputableInOWithOutput
        (fun q : CandKey × List Bool =>
          (decodeDesc (decodePaddedDesc (q.2.drop q.1.advTailLen)),
           (encProd encBits encBits
             (q.1.prefixBits ++ q.1.pos, q.1.prefixBits ++ q.2.take q.1.advTailLen)).map eBit,
           q.1.clock))
        (encProd encCandKey encBits) eIn
        (fun q => q.1.prefixBits.length + q.1.pos.length + q.1.advTailLen + q.2.length +
          (Nat.log 2 (q.1.clock + 1) + 1) + ((q.2.drop q.1.advTailLen).length + 1) ^ dd)
        (fun q => q.1.prefixBits.length + q.1.pos.length + q.1.advTailLen + q.2.length +
          (Nat.log 2 (q.1.clock + 1) + 1) + ((q.2.drop q.1.advTailLen).length + 1) ^ dd) := by
  obtain ⟨dd, ed, ce, hce, hdesc⟩ := exists_computableInO_candDesc
  have hJ := encCandKey_clock_inO.comp_linear (ComputableInOWithOutput.fst encCandKey encBits)
  have hall := hdesc.prod (computableInO_candSyms.prod hJ)
  refine ⟨dd, ed, ce, hce, hall.weaken_same 128 fun q => ?_⟩
  have hlen_J : (encNat q.1.clock).length ≤ Nat.log 2 (q.1.clock + 1) + 1 :=
    Nat.log2_eq_log_two ▸ length_encNat_le_log2 (Nat.le_succ _)
  have hlen_in : (encProd encCandKey encBits q).length ≤
      8 * (q.1.prefixBits.length + q.1.pos.length + q.1.advTailLen + q.2.length +
        (Nat.log 2 (q.1.clock + 1) + 1) + 4) := by
    enc_len [encCandKey_apply, encCandKeyFields]
  omega

private theorem candEval_cost_bound {dd ed ce : ℕ}
    (hce : ∀ w : List Bool, descLen (decodeDesc w) ≤ ce * (w.length + 1) ^ ed)
    (q : CandKey × List Bool) :
    let k := q.1
    let u := q.2
    let D := max dd (6 * ed) + 1
    let d := decodeDesc (decodePaddedDesc (u.drop k.advTailLen))
    let syms := (encProd encBits encBits
      (k.prefixBits ++ k.pos, k.prefixBits ++ u.take k.advTailLen)).map eBit
    let Y := (k.clock + 1) * (Nat.log 2 (k.clock + 1) + 1)
    let R := k.prefixBits.length + k.pos.length + k.advTailLen + u.length +
      ((u.drop k.advTailLen).length + 1) ^ D * Y
    (k.prefixBits.length + k.pos.length + k.advTailLen + u.length +
        (Nat.log 2 (k.clock + 1) + 1) + ((u.drop k.advTailLen).length + 1) ^ dd) +
      ((eIn (d, syms, k.clock)).length + (descLen d + listMax id syms + 2) ^ 6 * Y) ≤
    (64 * (ce + 4) ^ 6 + 64) * (R + 1) := by
  intro k u D d syms Y R
  set b := (u.drop k.advTailLen).length
  have hlen_J : (encNat k.clock).length ≤ Nat.log 2 (k.clock + 1) + 1 :=
    Nat.log2_eq_log_two ▸ length_encNat_le_log2 (Nat.le_succ _)
  have hY1 : 1 ≤ Y := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hlogY : Nat.log 2 (k.clock + 1) + 1 ≤ Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hbY : (b + 1) ^ D ≤ (b + 1) ^ D * Y := Nat.le_mul_of_pos_right _ hY1
  have hYR : Y ≤ R :=
    (Nat.le_mul_of_pos_left Y (Nat.one_le_pow _ _ (Nat.succ_pos b))).trans (Nat.le_add_left _ _)
  have hdd : (b + 1) ^ dd ≤ R :=
    (Nat.pow_le_pow_right (Nat.succ_pos b) (by omega)).trans (hbY.trans (Nat.le_add_left _ _))
  have hlen_pair :
      (encProd encBits encBits (k.prefixBits ++ k.pos, k.prefixBits ++ u.take k.advTailLen)).length
        ≤ 3 * R + 1 := by
    enc_len [List.length_take]
  have hlen_sym := length_encList_map_eBit_le
    (encProd encBits encBits (k.prefixBits ++ k.pos, k.prefixBits ++ u.take k.advTailLen))
  have hdesc_len : descLen d ≤ ce * (b + 1) ^ ed :=
    (hce _).trans (Nat.mul_le_mul_left ce
      (Nat.pow_le_pow_left (Nat.add_le_add_right (length_decodePaddedDesc_le _) 1) ed))
  have hmax_sym : listMax id syms ≤ 1 := listMax_le fun a ha => by
    obtain ⟨bit, -, rfl⟩ := List.mem_map.mp ha
    cases bit <;> decide
  have h1 : descLen d + listMax id syms + 2 ≤ (ce + 4) * (b + 1) ^ ed := by
    have h1pow : 1 ≤ (b + 1) ^ ed := Nat.one_le_pow _ _ (Nat.succ_pos b)
    have : (ce + 4) * (b + 1) ^ ed = ce * (b + 1) ^ ed + 4 * (b + 1) ^ ed := by ring
    omega
  have h2 : (descLen d + listMax id syms + 2) ^ 6 ≤ (ce + 4) ^ 6 * (b + 1) ^ D := by
    calc _ ≤ ((ce + 4) * (b + 1) ^ ed) ^ 6 := Nat.pow_le_pow_left h1 6
      _ = (ce + 4) ^ 6 * (b + 1) ^ (6 * ed) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (ce + 4) ^ 6 * (b + 1) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos b) (by omega))
  have hbase6 : (descLen d + listMax id syms + 2) ^ 6 * Y ≤ (ce + 4) ^ 6 * R := by
    calc _ ≤ ((ce + 4) ^ 6 * (b + 1) ^ D) * Y := Nat.mul_le_mul_right Y h2
      _ = (ce + 4) ^ 6 * ((b + 1) ^ D * Y) := by ring
      _ ≤ (ce + 4) ^ 6 * R := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hce_le : ce ≤ (ce + 4) ^ 6 := by
    have := Nat.le_self_pow (by decide : 6 ≠ 0) (ce + 4)
    omega
  have hdR : descLen d ≤ (ce + 4) ^ 6 * R :=
    hdesc_len.trans (Nat.mul_le_mul hce_le
      ((Nat.pow_le_pow_right (Nat.succ_pos b) (by omega)).trans
        (hbY.trans (Nat.le_add_left _ _))))
  have hEin : (eIn (d, syms, k.clock)).length ≤ 2 * ((ce + 4) ^ 6 * R) + 20 * R + 16 := by
    have hlen : (eIn (d, syms, k.clock)).length =
        2 * descLen d + 1 + 2 * (encList encUnary syms).length + 1 + (encNat k.clock).length := by
      enc_len [eIn, descLen]
    dsimp only [syms] at hlen ⊢
    omega
  have hbig : (64 * (ce + 4) ^ 6 + 64) * (R + 1) =
      64 * ((ce + 4) ^ 6 * R) + 64 * (ce + 4) ^ 6 + 64 * R + 64 := by ring
  omega

private theorem exists_computableInO_candEval :
    ∃ D : ℕ, ComputableInOWithOutput (fun q : CandKey × List Bool =>
        candEval q.1.prefixBits q.1.pos q.1.advTailLen q.1.clock q.2)
      (encProd encCandKey encBits) encBool
      (fun q => q.1.prefixBits.length + q.1.pos.length + q.1.advTailLen + q.2.length +
        ((q.2.drop q.1.advTailLen).length + 1) ^ D *
          ((q.1.clock + 1) * (Nat.log 2 (q.1.clock + 1) + 1)))
      (fun q => q.1.prefixBits.length + q.1.pos.length + q.1.advTailLen + q.2.length +
        ((q.2.drop q.1.advTailLen).length + 1) ^ D *
          ((q.1.clock + 1) * (Nat.log 2 (q.1.clock + 1) + 1))) := by
  obtain ⟨dd, ed, ce, hce, hin⟩ := exists_computableInO_candInput
  have hacc := computableInO_universalAccepts.comp_linear (computableInO_universal_nlogn.comp hin)
  refine ⟨max dd (6 * ed) + 1,
    (hacc.of_enc_eq (g := fun q : CandKey × List Bool =>
      candEval q.1.prefixBits q.1.pos q.1.advTailLen q.1.clock q.2) fun _ => rfl).weaken_same
      (64 * (ce + 4) ^ 6 + 64) (candEval_cost_bound hce)⟩

/-! ### 4. Streaming minority-bit vote and survivor filtering -/

/-- Pass 2 minority-bit vote over a tagged list `List (Bool × List Bool)`. -/
private def minorityBit (tagged : List (Bool × List Bool)) : Bool :=
  let counts := tagged.foldl (fun (c : ℕ × ℕ) (p : Bool × List Bool) =>
    if p.1 then (c.1, c.2 + 1) else (c.1 + 1, c.2)) (0, 0)
  decide (counts.2 < counts.1)

private theorem foldl_count_eq (tagged : List (Bool × List Bool)) (z o : ℕ) :
    tagged.foldl (fun (c : ℕ × ℕ) (p : Bool × List Bool) =>
      if p.1 then (c.1, c.2 + 1) else (c.1 + 1, c.2)) (z, o) =
    (z + (tagged.filter fun p => !p.1).length, o + (tagged.filter fun p => p.1).length) := by
  induction tagged generalizing z o with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases p.1 <;> simp [ih] <;> omega

private theorem minorityBit_eq (tagged : List (Bool × List Bool)) :
    minorityBit tagged =
      decide ((tagged.filter fun p => p.1).length < (tagged.filter fun p => !p.1).length) := by
  simp only [minorityBit, foldl_count_eq, zero_add]

private theorem exists_computableInO_minorityBit :
    ∃ D : ℕ, ComputableInOWithOutput minorityBit (encList (encProd encBool encBits)) encBool
      (fun L => (encList (encProd encBool encBits) L).length +
        (L.length + 1) * (Nat.log 2 (L.length + 1) + listMax (fun p => p.2.length) L + 1) ^ D)
      (fun L => (encList (encProd encBool encBits) L).length +
        (Nat.log 2 (L.length + 1) + listMax (fun p => p.2.length) L + 1) ^ D) := by
  have hnext : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (Bool × List Bool) =>
        if q.2.1 then (q.1.1, q.1.2 + 1) else (q.1.1 + 1, q.1.2))
      (encProd (encProd encNat encNat) (encProd encBool encBits)) (encProd encNat encNat) := by
    polytime
  have hfin : ComputableInPolyTime (fun c : ℕ × ℕ => decide (c.2 < c.1))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (by fun_prop)
  obtain ⟨D, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final
    (encA := encProd encBool encBits) (encS := encProd encNat encNat) (encOut := encBool)
    hnext hfin
    (lMax := fun p => 4 * (Nat.log 2 (p.2.length + p.1.1 + p.1.2 + 1) +
      listMax (fun a => a.2.length) p.2 + 4))
    (fun ⟨⟨z, o⟩, L⟩ j hj => by
      change (encProd encNat encNat ((L.take j).foldl
        (fun (c : ℕ × ℕ) (a : Bool × List Bool) =>
          if a.1 then (c.1, c.2 + 1) else (c.1 + 1, c.2)) (z, o))).length ≤ _
      rw [foldl_count_eq]
      have hcount (p : Bool × List Bool → Bool) (k : ℕ) (hk : k ≤ z + o) :
          (encNat (k + ((L.take j).filter p).length)).length ≤
            Nat.log 2 (L.length + z + o + 1) + 1 := by
        have hle : ((L.take j).filter p).length ≤ L.length :=
          (List.length_filter_le p (L.take j)).trans ((List.length_take_le j L).trans hj)
        exact Nat.log2_eq_log_two ▸
          length_encNat_le_log2 (N := L.length + z + o + 1) (by omega)
      have h1 := hcount (fun p => !p.1) z (by omega)
      have h2 := hcount (fun p => p.1) o (by omega)
      enc_len)
    (fun p j hj => by
      have hmem := le_listMax (f := fun a : Bool × List Bool => a.2.length) (List.getElem_mem hj)
      enc_len)
  have hcomp := hsf.comp ((ComputableInOWithOutput.const ((0 : ℕ), (0 : ℕ))).prod
    (ComputableInOWithOutput.id' (encMid := encList (encProd encBool encBits))))
  have hpow (L : List (Bool × List Bool)) :
      (4 * (Nat.log 2 (L.length + 1) +
        listMax (fun p : Bool × List Bool => p.2.length) L + 4) + 1) ^ D ≤
        20 ^ D * (Nat.log 2 (L.length + 1) +
          listMax (fun p : Bool × List Bool => p.2.length) L + 1) ^ D :=
    pow_scale_le_of_pos (by decide) (Nat.succ_pos _) le_rfl (by omega)
  refine ⟨D, (hcomp.of_enc_eq (g := minorityBit) fun _ => rfl).mono (20 ^ D + 8)
    (fun L => ?_) fun L => ?_⟩
  · simpa only [add_zero, ← two_mul] using
      add_mul_le_scale (k := 2) (c := 8) (K := 20 ^ D) (by decide)
        ((Nat.mul_le_mul_left _ (hpow L)).trans_eq (by ring))
  · simpa only [add_zero, ← two_mul] using
      add_mul_le_scale (k := 2) (c := 8) (K := 20 ^ D) (by decide) (hpow L)

/-- Pass 3 filter keeping all elements `u` whose tag equals `chosenBit`. -/
private def filterMatched (q : Bool × List (Bool × List Bool)) : List (List Bool) :=
  (q.2.filter fun p => p.1 == q.1).map Prod.snd

private theorem filterMatched_eq_flatMap (q : Bool × List (Bool × List Bool)) :
    filterMatched q = q.2.flatMap fun p => if p.1 == q.1 then [p.2] else [] := by
  rcases q with ⟨b, L⟩
  induction L with
  | nil => rfl
  | cons p rest ih =>
    simp only [filterMatched, List.filter_cons, List.flatMap_cons] at ih ⊢
    cases p.1 == b <;> simp [ih]

private theorem exists_computableInO_filterMatched :
    ∃ D : ℕ,
      ComputableInOWithOutput filterMatched (encProd encBool (encList (encProd encBool encBits)))
        (encList encBits)
        (fun q => (encProd encBool (encList (encProd encBool encBits)) q).length +
          (q.2.length + 1) * (listMax (fun p => p.2.length) q.2 + 1) ^ D)
        (fun q => (encProd encBool (encList (encProd encBool encBits)) q).length +
          (q.2.length + 1) * (listMax (fun p => p.2.length) q.2 + 1) ^ D) := by
  have hemit : ComputableInPolyTime
      (fun r : Bool × (Bool × List Bool) => if r.2.1 == r.1 then [r.2.2] else [])
      (encProd encBool (encProd encBool encBits)) (encList encBits) := by
    polytime
  obtain ⟨d, hfm⟩ := computableInO_streamFlatMapWith (encP := encBool)
    (encA := encProd encBool encBits) (encB := encBits) _ hemit
  refine ⟨d, (hfm.of_enc_eq fun q => congrArg (encList encBits)
    (filterMatched_eq_flatMap q)).weaken_same (6 ^ d + 1) fun q => ?_⟩
  have hmax : listMax (fun a : Bool × List Bool => (encProd encBool encBits a).length) q.2 ≤
      listMax (fun p : Bool × List Bool => p.2.length) q.2 + 4 := listMax_le fun a ha => by
    have := le_listMax (f := fun p : Bool × List Bool => p.2.length) ha
    enc_len
  have h1 : (encBool q.1).length +
      listMax (fun a : Bool × List Bool => (encProd encBool encBits a).length) q.2 + 1 ≤
      6 * (listMax (fun p : Bool × List Bool => p.2.length) q.2 + 1) := by
    have : (encBool q.1).length = 1 := rfl
    omega
  have hpow : ((encBool q.1).length +
      listMax (fun a : Bool × List Bool => (encProd encBool encBits a).length) q.2 + 1) ^ d ≤
      6 ^ d * (listMax (fun p : Bool × List Bool => p.2.length) q.2 + 1) ^ d :=
    pow_scale_le_of_pos (by decide) (Nat.succ_pos _) le_rfl h1
  have hmul : (q.2.length + 1) * ((encBool q.1).length +
      listMax (fun a : Bool × List Bool => (encProd encBool encBits a).length) q.2 + 1) ^ d ≤
      6 ^ d * ((q.2.length + 1) * (listMax (fun p : Bool × List Bool => p.2.length) q.2 + 1) ^ d) :=
    (Nat.mul_le_mul_left _ hpow).trans_eq (by ring)
  simpa only [encStateStream, one_mul] using
    add_mul_le_scale (k := 1) (c := 1) (K := 6 ^ d) le_rfl hmul

/-! ### 5. Dyadic round state, `greedyMinorityRun` correspondence, and block complexity -/

/-- Block-level constant parameters for a dyadic `Missing-String` block run. -/
structure BlockParams where
  /-- Block prefix `g` of length `n - r`. -/
  prefixBits : List Bool
  /-- Target block offset `posBits` of length `r`. -/
  posBits : List Bool
  /-- Advice-tail bit width `r + α n`. -/
  advTailLen : ℕ
  /-- Universal simulation clock budget `J n`. -/
  clock : ℕ

/-- Binary encoding of `BlockParams`. -/
enc_structure encBlockParams : BlockParams where
  prefixBits : encBits, posBits : encBits, advTailLen : encUnary, clock : encNat

/-- State carried across the `2 ^ r` halving rounds of a dyadic block. -/
structure RoundState where
  /-- Constant block parameters. -/
  params : BlockParams
  /-- Current counter string `s` in the dyadic block. -/
  pos : List Bool
  /-- Remaining active candidate strings. -/
  active : List (List Bool)
  /-- Recorded output bit once `pos` reaches `params.posBits`. -/
  answer : Bool

/-- Binary encoding of `RoundState`, encoding `(params, pos, active, answer)` in field order as
`encProd encBlockParams (encProd encBits (encProd (encList encBits) encBool))`. -/
enc_structure encRoundState : RoundState where
  params : encBlockParams, pos : encBits, active : (encList encBits), answer : encBool

/-- One dyadic greedy minority-bit round. -/
def dyadicRoundStep (st : RoundState) : RoundState :=
  let params := st.params
  let tagged := st.active.map fun u =>
    (candEval params.prefixBits st.pos params.advTailLen params.clock u, u)
  let chosenBit := minorityBit tagged
  let nextActive := filterMatched (chosenBit, tagged)
  let nextAns := if decide (st.pos = params.posBits) then chosenBit else st.answer
  ⟨params, Cslib.BitString.increment st.pos, nextActive, nextAns⟩

private theorem dyadicRoundStep_snd_eq_greedyMinorityStep (st : RoundState) :
    (minorityBit (st.active.map fun u =>
        (candEval st.params.prefixBits st.pos st.params.advTailLen st.params.clock u, u)),
      (dyadicRoundStep st).active) =
    greedyMinorityStep
      (fun u => candEval st.params.prefixBits st.pos st.params.advTailLen st.params.clock u)
      st.active := by
  set f : List Bool → Bool := fun u =>
    candEval st.params.prefixBits st.pos st.params.advTailLen st.params.clock u
  change (minorityBit (st.active.map fun u => (f u, u)), (dyadicRoundStep st).active) =
    greedyMinorityStep f st.active
  dsimp only [dyadicRoundStep, filterMatched, greedyMinorityStep]
  change (minorityBit (st.active.map fun u => (f u, u)),
      ((st.active.map fun u => (f u, u)).filter fun p =>
        p.1 == minorityBit (st.active.map fun u => (f u, u))).map Prod.snd) = _
  rw [minorityBit_eq]
  have hflT : ((st.active.map fun u => (f u, u)).filter fun p => p.1).length =
      (st.active.filter f).length := by rw [List.filter_map, List.length_map]; rfl
  have hflF : ((st.active.map fun u => (f u, u)).filter fun p => !p.1).length =
      (st.active.filter fun u => !f u).length := by rw [List.filter_map, List.length_map]; rfl
  have hmap_filt (b : Bool) :
      ((st.active.map fun u => (f u, u)).filter fun p => p.1 == b).map Prod.snd =
        st.active.filter fun u => f u == b := by
    rw [List.filter_map, List.map_map]
    simp [Function.comp_def]
  rw [hflT, hflF, hmap_filt]
  by_cases hlt : (st.active.filter f).length < (st.active.filter fun u => !f u).length <;>
    simp [hlt]

private theorem dyadicRoundStep_iterate_params (st : RoundState) (k : ℕ) :
    (dyadicRoundStep^[k] st).params = st.params := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih

private theorem dyadicRoundStep_iterate_s (st : RoundState) (k : ℕ) :
    (dyadicRoundStep^[k] st).pos = Cslib.BitString.increment^[k] st.pos := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg Cslib.BitString.increment ih

private theorem dyadicRoundStep_iterate_s_length (st : RoundState) (k : ℕ) :
    (dyadicRoundStep^[k] st).pos.length = st.pos.length := by
  rw [dyadicRoundStep_iterate_s, Cslib.BitString.length_iterate_increment]

private theorem dyadicRoundStep_iterate_active_mem (st : RoundState) (k : ℕ) {u : List Bool}
    (hu : u ∈ (dyadicRoundStep^[k] st).active) : u ∈ st.active := by
  induction k generalizing u with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hu
    have hstep := congrArg Prod.snd
      (dyadicRoundStep_snd_eq_greedyMinorityStep (dyadicRoundStep^[k] st))
    dsimp only at hstep
    rw [hstep, mem_greedyMinorityStep_snd_iff] at hu
    exact ih hu.1

private theorem dyadicRoundStep_iterate_active_length_le (st : RoundState) (k : ℕ) :
    (dyadicRoundStep^[k] st).active.length ≤ st.active.length / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := congrArg Prod.snd
      (dyadicRoundStep_snd_eq_greedyMinorityStep (dyadicRoundStep^[k] st))
    dsimp only at hstep
    rw [hstep]
    have h1 := greedyMinorityStep_length_le_div_two
      (fun u => candEval (dyadicRoundStep^[k] st).params.prefixBits (dyadicRoundStep^[k] st).pos
        (dyadicRoundStep^[k] st).params.advTailLen (dyadicRoundStep^[k] st).params.clock u)
      (dyadicRoundStep^[k] st).active
    have h2 : (dyadicRoundStep^[k] st).active.length / 2 ≤ (st.active.length / 2 ^ k) / 2 :=
      Nat.div_le_div_right ih
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h2
    exact h1.trans h2

private theorem dyadicRoundStep_iterate_ans_of_ne (params : BlockParams) :
    ∀ k (s : List Bool) (act : List (List Bool)) (a : Bool),
      (∀ i < k, Cslib.BitString.increment^[i] s ≠ params.posBits) →
      (dyadicRoundStep^[k] ⟨params, s, act, a⟩).answer = a := by
  intro k
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ihk =>
    intro s act a hne
    rw [Function.iterate_succ_apply]
    have hsne : s ≠ params.posBits := hne 0 (Nat.zero_lt_succ _)
    have hst0 : dyadicRoundStep ⟨params, s, act, a⟩ =
        ⟨params, Cslib.BitString.increment s,
          (dyadicRoundStep ⟨params, s, act, a⟩).active, a⟩ := by
      simp [dyadicRoundStep, hsne]
    rw [hst0]
    exact ihk _ _ a fun i hi heq =>
      hne (i + 1) (Nat.succ_lt_succ hi) (by simpa [Function.iterate_succ_apply] using heq)

private theorem greedyMinorityRun_cons_eq {α : Type*} (bit : α → Bool) (rest : List (α → Bool))
    (active : List α) :
    greedyMinorityRun (bit :: rest) active =
      ((greedyMinorityStep bit active).1 ::
        (greedyMinorityRun rest (greedyMinorityStep bit active).2).1,
      (greedyMinorityRun rest (greedyMinorityStep bit active).2).2) := by
  cases active with
  | nil =>
    cases rest with
    | nil => simp [greedyMinorityRun, greedyMinorityStep]
    | cons _ _ => simp [greedyMinorityRun, greedyMinorityStep, List.replicate_succ]
  | cons _ _ => simp [greedyMinorityRun]

/-- Iterating `dyadicRoundStep` for `m` rounds computes `MissingString.greedyMinorityRun` on the
`m` successive counter strings starting at `s₀`, recording the `j`-th chosen bit in `answer` when
`params.posBits` is visited uniquely at round `j < m`. -/
theorem dyadicRoundStep_iterate_eq_greedyMinorityRun
    (params : BlockParams) (s₀ : List Bool) (active : List (List Bool)) (ans : Bool) (m : ℕ) :
    let bits : List (List Bool → Bool) :=
      (List.range m).map fun i u =>
        candEval params.prefixBits (Cslib.BitString.increment^[i] s₀)
          params.advTailLen params.clock u
    (dyadicRoundStep^[m] ⟨params, s₀, active, ans⟩).active =
      (greedyMinorityRun bits active).2 ∧
    ∀ j, j < m →
      (∀ i < m, Cslib.BitString.increment^[i] s₀ = params.posBits ↔ i = j) →
      (dyadicRoundStep^[m] ⟨params, s₀, active, ans⟩).answer =
        (greedyMinorityRun bits active).1.getD j false := by
  induction m generalizing s₀ active ans with
  | zero => exact ⟨rfl, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    let bit0 : List Bool → Bool := fun u =>
      candEval params.prefixBits s₀ params.advTailLen params.clock u
    let bitsRest : List (List Bool → Bool) :=
      (List.range m).map fun i u =>
        candEval params.prefixBits (Cslib.BitString.increment^[i] (Cslib.BitString.increment s₀))
          params.advTailLen params.clock u
    have hbits_eq :
        ((List.range (m + 1)).map fun i u =>
          candEval params.prefixBits (Cslib.BitString.increment^[i] s₀)
            params.advTailLen params.clock u) =
        bit0 :: bitsRest := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (bit0 :: ·) (List.map_congr_left fun i _ => ?_)
      funext u
      simp [Function.iterate_succ_apply]
    have hstep := dyadicRoundStep_snd_eq_greedyMinorityStep ⟨params, s₀, active, ans⟩
    have hbit0_eq : minorityBit (active.map fun u =>
        (candEval params.prefixBits s₀ params.advTailLen params.clock u, u)) =
        (greedyMinorityStep bit0 active).1 := congrArg Prod.fst hstep
    have hstep_full :
        dyadicRoundStep ⟨params, s₀, active, ans⟩ =
        ⟨params, Cslib.BitString.increment s₀, (greedyMinorityStep bit0 active).2,
          if decide (s₀ = params.posBits) then (greedyMinorityStep bit0 active).1 else ans⟩ := by
      simp only [dyadicRoundStep, RoundState.mk.injEq, true_and]
      exact ⟨congrArg Prod.snd hstep, by rw [hbit0_eq]⟩
    rw [Function.iterate_succ_apply, hstep_full, hbits_eq]
    dsimp only
    rw [greedyMinorityRun_cons_eq]
    have ih' := ih (Cslib.BitString.increment s₀) (greedyMinorityStep bit0 active).2
      (if decide (s₀ = params.posBits) then (greedyMinorityStep bit0 active).1 else ans)
    refine ⟨ih'.1, fun j hj huniq => ?_⟩
    cases j with
    | zero =>
      have h0 : s₀ = params.posBits := (huniq 0 hj).mpr rfl
      have hdec : decide (s₀ = params.posBits) = true := decide_eq_true h0
      simp only [hdec, ↓reduceIte, List.getD_cons_zero]
      exact dyadicRoundStep_iterate_ans_of_ne params m (Cslib.BitString.increment s₀)
        (greedyMinorityStep bit0 active).2 (greedyMinorityStep bit0 active).1 fun i hi heq => by
          have := (huniq (i + 1) (Nat.succ_lt_succ hi)).mp
            (by simpa [Function.iterate_succ_apply] using heq)
          omega
    | succ j' =>
      simp only [List.getD_cons_succ]
      exact ih'.2 j' (Nat.lt_of_succ_lt_succ hj) fun i hi => by
        simpa [Function.iterate_succ_apply] using huniq (i + 1) (Nat.succ_lt_succ hi)

private theorem dyadicRoundStep_sub_bounds (Dc Dm Df : ℕ) (st : RoundState) :
    let D := max Dc (max Dm Df) + 2
    let p := st.params
    let s := st.pos
    let act := st.active
    let key : CandKey := ⟨p.prefixBits, s, p.advTailLen, p.clock⟩
    let tagged := act.map fun a => (candEval p.prefixBits s p.advTailLen p.clock a, a)
    let Y := (p.clock + 1) * (Nat.log 2 (p.clock + 1) + 1)
    let U := p.prefixBits.length + s.length + p.advTailLen +
      (Nat.log 2 (act.length + 1) + listMax List.length act + 1) ^ D +
      (listMax (fun u => (u.drop p.advTailLen).length) act + 1) ^ D * Y
    (encCandKey key).length ≤ 48 * U ∧
    (encList (encProd encBool encBits) tagged).length ≤ 16 * ((act.length + 1) * U) ∧
    (act.length + 1) * ((encCandKey key).length +
      listMax (fun a => (p.prefixBits.length + s.length + p.advTailLen + a.length +
        ((a.drop p.advTailLen).length + 1) ^ Dc * Y +
        (encProd encCandKey encBits (key, a)).length) + (encBits a).length) act + 1) ≤
      153 * ((act.length + 1) * U) ∧
    (tagged.length + 1) * (Nat.log 2 (tagged.length + 1) +
      listMax (fun p : Bool × List Bool => p.2.length) tagged + 1) ^ Dm ≤
      (act.length + 1) * U ∧
    (tagged.length + 1) * (listMax (fun p : Bool × List Bool => p.2.length) tagged + 1) ^ Df ≤
      (act.length + 1) * U ∧
    1 ≤ (act.length + 1) * U := by
  rcases st with ⟨⟨g, posBits, ra, J⟩, s, act, _⟩
  dsimp only
  set D := max Dc (max Dm Df) + 2
  set key : CandKey := ⟨g, s, ra, J⟩
  set tagged := act.map fun a => (candEval g s ra J a, a)
  set Y := (J + 1) * (Nat.log 2 (J + 1) + 1)
  set W := Nat.log 2 (act.length + 1) + listMax List.length act + 1
  set B := listMax (fun u => (u.drop ra).length) act + 1
  set U := g.length + s.length + ra + W ^ D + B ^ D * Y
  have hWpos : 1 ≤ W ^ D := Nat.one_le_pow _ _ (by omega)
  have hWD1 : W ≤ W ^ D := Nat.le_self_pow (by omega) W
  have hBDY : Y ≤ B ^ D * Y := Nat.le_mul_of_pos_left Y (Nat.one_le_pow _ _ (by omega))
  have hlen_J : (encNat J).length ≤ Nat.log 2 (J + 1) + 1 :=
    Nat.log2_eq_log_two ▸ length_encNat_le_log2 (Nat.le_succ _)
  have hlogY : Nat.log 2 (J + 1) + 1 ≤ Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hlen_key : (encCandKey key).length ≤ 48 * U := by
    have h1 : (encCandKey key).length ≤
        8 * (g.length + s.length + ra + (Nat.log 2 (J + 1) + 1) + 4) := by
      enc_len [encCandKey_apply, encCandKeyFields, key] at hlen_J ⊢
    omega
  have htagged_len : tagged.length = act.length := List.length_map _
  have htagged_max : listMax (fun p : Bool × List Bool => p.2.length) tagged ≤
      listMax List.length act := listMax_le fun p hp => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    exact le_listMax hu
  have htagged_le : (encList (encProd encBool encBits) tagged).length ≤
      16 * ((act.length + 1) * U) :=
    calc _ ≤ (act.length + 1) * (4 * listMax List.length act + 12) :=
          (length_encList_tagged_le _ act).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      _ ≤ (act.length + 1) * (16 * U) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * ((act.length + 1) * U) := by ring
  have hcb_max : listMax (fun a =>
      (g.length + s.length + ra + a.length + ((a.drop ra).length + 1) ^ Dc * Y +
        (encProd encCandKey encBits (key, a)).length) + (encBits a).length) act ≤ 104 * U :=
    listMax_le fun u hu => by
      have huW : u.length ≤ W := (le_listMax (f := List.length) hu).trans (by omega)
      have huB : (u.drop ra).length + 1 ≤ B :=
        Nat.succ_le_succ (le_listMax (f := fun v : List Bool => (v.drop ra).length) hu)
      have hBD : ((u.drop ra).length + 1) ^ Dc * Y ≤ B ^ D * Y :=
        Nat.mul_le_mul_right Y ((Nat.pow_le_pow_left huB Dc).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
      enc_len
  have hmap_prod : (act.length + 1) * ((encCandKey key).length +
      listMax (fun a => (g.length + s.length + ra + a.length + ((a.drop ra).length + 1) ^ Dc * Y +
        (encProd encCandKey encBits (key, a)).length) + (encBits a).length) act + 1) ≤
      153 * ((act.length + 1) * U) :=
    (Nat.mul_le_mul_left _ (by omega : _ ≤ 153 * U)).trans_eq (by ring)
  have hmul_pow {d b : ℕ} (hb : b ≤ W) (hd : d ≤ D) : (tagged.length + 1) * b ^ d ≤
      (act.length + 1) * U := by
    rw [htagged_len]
    exact Nat.mul_le_mul_left _
      (((Nat.pow_le_pow_left hb d).trans (Nat.pow_le_pow_right (by omega) hd)).trans (by omega))
  exact ⟨hlen_key, htagged_le, hmap_prod,
    hmul_pow (by rw [htagged_len]; omega) (by omega),
    hmul_pow (by omega) (by omega), Nat.mul_pos (Nat.succ_pos _) (by omega)⟩

private theorem exists_computableInO_dyadicRoundStep :
    ∃ D : ℕ, 2 ≤ D ∧ ComputableInOWithOutput dyadicRoundStep encRoundState encRoundState
      (fun st => (encRoundState st).length +
        (st.active.length + 1) *
          (st.params.prefixBits.length + st.pos.length + st.params.advTailLen +
            (Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1) ^ D +
            (listMax (fun u => (u.drop st.params.advTailLen).length) st.active + 1) ^ D *
              ((st.params.clock + 1) * (Nat.log 2 (st.params.clock + 1) + 1))))
      (fun st => (encRoundState st).length +
        (st.active.length + 1) *
          (st.params.prefixBits.length + st.pos.length + st.params.advTailLen +
            (Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1) ^ D +
            (listMax (fun u => (u.drop st.params.advTailLen).length) st.active + 1) ^ D *
              ((st.params.clock + 1) * (Nat.log 2 (st.params.clock + 1) + 1)))) := by
  obtain ⟨Dc, hcand⟩ := exists_computableInO_candEval
  obtain ⟨Dm, hmin⟩ := exists_computableInO_minorityBit
  obtain ⟨Df, hfilt⟩ := exists_computableInO_filterMatched
  have hmap :=
    computableInO_streamMapWith_inO (hcand.prod (ComputableInOWithOutput.snd encCandKey encBits))
  have hparams := encRoundState_params_inO
  have hs := encRoundState_pos_inO
  have hact := encRoundState_active_inO
  have hans := encRoundState_answer_inO
  have hg := encBlockParams_prefixBits_inO.comp_linear hparams
  have hpos := encBlockParams_posBits_inO.comp_linear hparams
  have hra := encBlockParams_advTailLen_inO.comp_linear hparams
  have hJ := encBlockParams_clock_inO.comp_linear hparams
  have hkey := encCandKey_mk_inO hg hs hra hJ
  have htagged := hmap.comp (hkey.prod hact)
  have hchosen := hmin.comp htagged
  have hnextAct := hfilt.comp (hchosen.prod htagged)
  have hinc := ComputableInDegree.increment.inO_one.comp_linear hs
  have hposEq := ComputableInOWithOutput.bitsEq.comp_linear (hs.prod hpos)
  have hnextAns := hposEq.ite hchosen hans
  have hall := encRoundState_mk_inO hparams hinc hnextAct hnextAns
  set D := max Dc (max Dm Df) + 2
  refine ⟨D, by omega, (hall.of_enc_eq (g := dyadicRoundStep) fun _ => rfl).mono 1024
    (fun st => ?_) fun st => ?_⟩
  all_goals
    obtain ⟨hlen_key, htagged_le, hmap_prod, hmul_m, hmul_f, h1_act⟩ :=
      dyadicRoundStep_sub_bounds Dc Dm Df st
    set U := st.params.prefixBits.length + st.pos.length + st.params.advTailLen +
      (Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1) ^ D +
      (listMax (fun u => (u.drop st.params.advTailLen).length) st.active + 1) ^ D *
        ((st.params.clock + 1) * (Nat.log 2 (st.params.clock + 1) + 1))
    have hWDm_le := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hmul_m
    have hpair_f : (encProd encBool (encList (encProd encBool encBits))
        (minorityBit (st.active.map fun a =>
            (candEval st.params.prefixBits st.pos st.params.advTailLen st.params.clock a, a)),
          st.active.map fun a =>
            (candEval st.params.prefixBits st.pos st.params.advTailLen st.params.clock a,
              a))).length ≤ 16 * ((st.active.length + 1) * U) + 4 := by enc_len
    have hU_goal : U ≤ (st.active.length + 1) * U := Nat.le_mul_of_pos_left U (Nat.succ_pos _)
    have hpair_ka : (encProd encCandKey (encList encBits)
        (⟨st.params.prefixBits, st.pos, st.params.advTailLen, st.params.clock⟩,
          st.active)).length ≤
        96 * ((st.active.length + 1) * U) + (encRoundState st).length + 1 := by
      have := encRoundState_active_length_le st
      enc_len
    simp only [Function.comp_apply, encBits_apply] at hmap_prod ⊢
    change _ ≤ 1024 * _
    split_ifs <;> omega

/-- Per-candidate weight summarizing the non-active-count factors of a `RoundState`. -/
@[expose] def roundStateWeight (Dr : ℕ) (st : RoundState) : ℕ :=
  st.params.prefixBits.length + st.params.posBits.length + st.pos.length + st.params.advTailLen +
    (Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1) ^ Dr +
    (listMax (fun u => (u.drop st.params.advTailLen).length) st.active + 1) ^ Dr *
      ((st.params.clock + 1) * (Nat.log 2 (st.params.clock + 1) + 1)) + 8

private theorem length_encRoundState_iterate_le (st : RoundState) (m : ℕ) :
    (encRoundState (dyadicRoundStep^[m] st)).length ≤
      32 * (st.params.prefixBits.length + st.params.posBits.length + st.pos.length +
        st.params.advTailLen + (Nat.log 2 (st.params.clock + 1) + 1) +
        (st.active.length / 2 ^ m) * (listMax List.length st.active + 1) + 8) := by
  have hp1 := dyadicRoundStep_iterate_params st m
  have hs1 := dyadicRoundStep_iterate_s_length st m
  have hact_le := dyadicRoundStep_iterate_active_length_le st m
  have hmax_le : listMax List.length (dyadicRoundStep^[m] st).active ≤
      listMax List.length st.active :=
    listMax_le fun u hu => le_listMax (dyadicRoundStep_iterate_active_mem st m hu)
  have henc_act : (encList encBits (dyadicRoundStep^[m] st).active).length ≤
      2 * ((st.active.length / 2 ^ m) * (listMax List.length st.active + 1)) := by
    have h1 : (encList encBits (dyadicRoundStep^[m] st).active).length ≤
        (st.active.length / 2 ^ m) * (2 * listMax List.length st.active + 2) :=
      (length_encList_bits_le_listMax _).trans (Nat.mul_le_mul hact_le (by omega))
    exact h1.trans_eq (by ring)
  have hlen_J : (encNat st.params.clock).length ≤ Nat.log 2 (st.params.clock + 1) + 1 :=
    Nat.log2_eq_log_two ▸ length_encNat_le_log2 (Nat.le_succ _)
  enc_len [encRoundState_apply, encRoundStateFields, encBlockParams_apply, encBlockParamsFields,
    hp1, hs1]

private theorem dyadicRoundStep_iterate_bounds {Dr : ℕ} (hDr2 : 2 ≤ Dr) (st : RoundState) (i : ℕ) :
    (encRoundState (dyadicRoundStep^[i] st)).length ≤
      64 * ((st.active.length / 2 ^ i + 1) * roundStateWeight Dr st) ∧
    (encRoundState (dyadicRoundStep^[i + 1] st)).length ≤
      64 * ((st.active.length / 2 ^ i + 1) * roundStateWeight Dr st) ∧
    ((dyadicRoundStep^[i] st).active.length + 1) *
      ((dyadicRoundStep^[i] st).params.prefixBits.length + (dyadicRoundStep^[i] st).pos.length +
        (dyadicRoundStep^[i] st).params.advTailLen +
        (Nat.log 2 ((dyadicRoundStep^[i] st).active.length + 1) +
          listMax List.length (dyadicRoundStep^[i] st).active + 1) ^ Dr +
        (listMax (fun u => (u.drop (dyadicRoundStep^[i] st).params.advTailLen).length)
          (dyadicRoundStep^[i] st).active + 1) ^ Dr *
          (((dyadicRoundStep^[i] st).params.clock + 1) *
            (Nat.log 2 ((dyadicRoundStep^[i] st).params.clock + 1) + 1))) ≤
      (st.active.length / 2 ^ i + 1) * roundStateWeight Dr st := by
  set W0 := Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1
  set B0 := listMax (fun u => (u.drop st.params.advTailLen).length) st.active + 1
  set Y0 := (st.params.clock + 1) * (Nat.log 2 (st.params.clock + 1) + 1)
  set Z := roundStateWeight Dr st
  have hZ_def : Z = st.params.prefixBits.length + st.params.posBits.length + st.pos.length +
      st.params.advTailLen + W0 ^ Dr + B0 ^ Dr * Y0 + 8 := rfl
  have hp1 := dyadicRoundStep_iterate_params st i
  have hs1 := dyadicRoundStep_iterate_s_length st i
  have hact_le := dyadicRoundStep_iterate_active_length_le st i
  have hact_orig := hact_le.trans (Nat.div_le_self _ _)
  have hmax_le : listMax List.length (dyadicRoundStep^[i] st).active ≤
      listMax List.length st.active :=
    listMax_le fun u hu => le_listMax (dyadicRoundStep_iterate_active_mem st i hu)
  have hdrop_le : listMax (fun u => (u.drop st.params.advTailLen).length)
      (dyadicRoundStep^[i] st).active ≤
      listMax (fun u => (u.drop st.params.advTailLen).length) st.active :=
    listMax_le fun u hu =>
      le_listMax (f := fun v : List Bool => (v.drop st.params.advTailLen).length)
        (dyadicRoundStep_iterate_active_mem st i hu)
  have hW0_le : listMax List.length st.active + 1 ≤ W0 ^ Dr := by
    have := Nat.le_self_pow (by omega : Dr ≠ 0) W0
    omega
  have hlogY0 : Nat.log 2 (st.params.clock + 1) + 1 ≤ B0 ^ Dr * Y0 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left Y0 (Nat.one_le_pow _ _ (by omega)))
  have hZ_le : Z ≤ (st.active.length / 2 ^ i + 1) * Z := Nat.le_mul_of_pos_left Z (Nat.succ_pos _)
  have hW_Z : (st.active.length / 2 ^ i + 1) * W0 ^ Dr ≤ (st.active.length / 2 ^ i + 1) * Z :=
    Nat.mul_le_mul_left _ (by omega)
  have hst_bound (m : ℕ) (hm : st.active.length / 2 ^ m ≤ st.active.length / 2 ^ i) :
      (encRoundState (dyadicRoundStep^[m] st)).length ≤
        64 * ((st.active.length / 2 ^ i + 1) * Z) := by
    have hmul := (Nat.mul_le_mul (hm.trans (Nat.le_succ _)) hW0_le).trans hW_Z
    exact (length_encRoundState_iterate_le st m).trans (by omega)
  have hdiv_succ : st.active.length / 2 ^ (i + 1) ≤ st.active.length / 2 ^ i :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)) (Nat.two_pow_pos i)
  refine ⟨hst_bound i le_rfl, hst_bound (i + 1) hdiv_succ, ?_⟩
  rw [hp1, hs1]
  have hW_i : (Nat.log 2 ((dyadicRoundStep^[i] st).active.length + 1) +
      listMax List.length (dyadicRoundStep^[i] st).active + 1) ^ Dr ≤ W0 ^ Dr :=
    Nat.pow_le_pow_left (by
      have := Nat.log_mono_right (b := 2) (Nat.add_le_add_right hact_orig 1)
      omega) Dr
  have hB_i :
      (listMax (fun u => (u.drop st.params.advTailLen).length)
        (dyadicRoundStep^[i] st).active + 1) ^ Dr ≤ B0 ^ Dr :=
    Nat.pow_le_pow_left (by omega) Dr
  exact Nat.mul_le_mul (by omega) (by
    have hBY := Nat.mul_le_mul_right Y0 hB_i
    dsimp only [Y0] at hBY hZ_def
    omega)

/-- Native `MultiTapeTM` geometric-sum complexity bound for iterating `dyadicRoundStep` a unary
number of rounds `p.2` from initial state `p.1`. -/
theorem exists_computableInO_dyadicBlockRun :
    ∃ Dr : ℕ, 2 ≤ Dr ∧ ComputableInOWithOutput (fun p : RoundState × ℕ => dyadicRoundStep^[p.2] p.1)
      (encProd encRoundState encUnary) encRoundState
      (fun p =>
        (∑ i ∈ Finset.range p.2, 256 * (p.1.active.length / 2 ^ i + 1) * roundStateWeight Dr p.1) +
        32 * (p.1.params.prefixBits.length + p.1.params.posBits.length + p.1.pos.length +
          p.1.params.advTailLen + (Nat.log 2 (p.1.params.clock + 1) + 1) +
          (p.1.active.length + 1) * (listMax List.length p.1.active + 1) + 8) + 1)
      (fun p =>
        256 * (p.1.active.length + 1) * roundStateWeight Dr p.1 +
        32 * (p.1.params.prefixBits.length + p.1.params.posBits.length + p.1.pos.length +
          p.1.params.advTailLen + (Nat.log 2 (p.1.params.clock + 1) + 1) +
          (p.1.active.length + 1) * (listMax List.length p.1.active + 1) + 8) + 1) := by
  obtain ⟨Dr, hDr2, hround⟩ := exists_computableInO_dyadicRoundStep
  refine ⟨Dr, hDr2, computableInO_iterate_unary_sum (enc := encRoundState) hround
    (fun p i _ => ?_) (fun p i _ => ?_) (fun p i _ => ?_)⟩
  · obtain ⟨h1, h2, h3⟩ := dyadicRoundStep_iterate_bounds hDr2 p.1 i
    have hZ : 8 ≤ roundStateWeight Dr p.1 := by unfold roundStateWeight; omega
    have hpos : 1 ≤ (p.1.active.length / 2 ^ i + 1) * roundStateWeight Dr p.1 :=
      Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hassoc : 256 * (p.1.active.length / 2 ^ i + 1) * roundStateWeight Dr p.1 =
        256 * ((p.1.active.length / 2 ^ i + 1) * roundStateWeight Dr p.1) := by ring
    omega
  · obtain ⟨h1, -, h3⟩ := dyadicRoundStep_iterate_bounds hDr2 p.1 i
    have hdiv := Nat.mul_le_mul_right (roundStateWeight Dr p.1)
      (Nat.add_le_add_right (Nat.div_le_self p.1.active.length (2 ^ i)) 1)
    have hassoc : 256 * (p.1.active.length + 1) * roundStateWeight Dr p.1 =
        256 * ((p.1.active.length + 1) * roundStateWeight Dr p.1) := by ring
    omega
  · have hdiv : p.1.active.length / 2 ^ i ≤ p.1.active.length + 1 :=
      (Nat.div_le_self _ _).trans (Nat.le_succ _)
    exact (length_encRoundState_iterate_le p.1 i).trans (Nat.mul_le_mul_left 32 (by
      have := Nat.mul_le_mul_right (listMax List.length p.1.active + 1) hdiv
      omega))

end Cslib.Complexity.AdviceTime
