/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.BalancedTable
public import CslibFrontier.Computability.Communication.RealProtocol
public import CslibFrontier.Computability.Communication.Protocol
import CslibFrontier.Computability.Communication.Lifting.ComparisonSplit
import CslibFrontier.Computability.Communication.Lifting.MaskTable
import CslibFrontier.Computability.Communication.Lifting.PromiseColumns
import CslibFrontier.Computability.Communication.Lifting.TripleRows
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.Communication.Announce

/-!
# Lifting from eight to sixteen balanced addresses

For a promise search relation on a finite Boolean cube, let `B_q` replace a
bit by the question whether Alice's address belongs to Bob's set of exactly
`q / 2` letters. Every depth-`c` real comparison tree for the lift by `B₁₆`
gives a deterministic protocol of depth at most `50672 * c` for the lift by `B₈`.

The four address bits serve two purposes. On a fixed set `I` we encode three
bits, leaving one free. On the complement we use two bits as data and two as
a shared mask. Both choices give balanced tables. The one-sided hitting lemma
finds a witness for every completion in a single rectangle of constant output.

## Main results

* `exists_balanced16_core` fixes the set of coordinates and gives simultaneous
  witnesses for all completions, with the same protocol output.
* `exists_balanced16_protocol` transfers correctness for any output relation.
  To encode a promise on the logical string, allow every answer off the promise.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Logic.PL.StabbingPlanes

variable {ι Z : Type*}

private noncomputable def largeCode : (Fin 4 → Bool) ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    decide)

private noncomputable def smallCode : (Fin 3 → Bool) ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    decide)

private noncomputable def largeAddress (a : ι × Fin 4 → Bool) (i : ι) : Fin 16 :=
  largeCode fun j => a (i, j)

private noncomputable def translate [DecidableEq ι] (I : Finset ι) (s : ι → Fin 4)
    (w : ι × Fin 4 → Bool) (y : I → BalancedTable (Fin 8)) (b : ι → Probe)
    (i : ι) : BalancedTable (Fin 16) :=
  if h : i ∈ I then broadcastTable largeCode smallCode (s i) (fun d => w (i, d)) (y ⟨i, h⟩)
  else maskTable largeCode (b i)

private theorem translate_correct [DecidableEq ι] (I : Finset ι) (s : ι → Fin 4)
    (w : ι × Fin 4 → Bool) (x : I → Fin 8) (y : I → BalancedTable (Fin 8))
    (z : ι → Bool) (hz : ∀ i : I, z i = decide (x i ∈ (y i).val))
    (a r : ι × Fin 4 → Bool) (b : ι → Probe)
    (hin : ∀ (i : I) (d : Fin 3), a (i.val, (s i.val).succAbove d) =
      (w (i.val, (s i.val).succAbove d) ^^ smallCode.symm (x i) d))
    (hout : ∀ i ∉ I, ∀ d, a (i, d) = r (i, d))
    (hread : ∀ i,
      (maskRead ((b i).group, (b i).tag.position) (fun j => r (i, j)) ^^ (b i).tag.value) = z i)
    (i : ι) : decide (largeAddress a i ∈ (translate I s w y b i).val) = z i := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, largeAddress, translate]
  by_cases hi : i ∈ I
  · have h : (fun d => w (i, (s i).succAbove d) ^^ a (i, (s i).succAbove d)) =
        smallCode.symm (x ⟨i, hi⟩) := by
      funext d
      simp [hin ⟨i, hi⟩ d]
    rw [dite_eq_left hi, mem_broadcastTable, h, smallCode.apply_symm_apply]
    rw [show z i = _ from hz ⟨i, hi⟩, decide_eq_true_eq]
  · rw [dite_eq_right hi, mem_maskTable]
    simp only [hout i hi, hread]

variable [Finite ι]

/-- The smaller bit protocol needs only a fixed set of coordinates, independent of
both inputs. For every completion, some pair of larger inputs realizes exactly that
logical string with the very same answer. No correctness assumption is needed. -/
theorem exists_balanced16_core
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z) :
    ∃ I : Finset ι, I.card ≤ 2 ^ (50000 * p.depth) ∧
      ∃ q : Protocol (I → Fin 8) (I → BalancedTable (Fin 8)) Z,
        q.depth ≤ 50672 * p.depth ∧
        ∀ x y (z : ι → Bool), (∀ i : I, z i = decide (x i ∈ (y i).val)) →
          ∃ (a : ι → Fin 16) (b : ι → BalancedTable (Fin 16)),
            (∀ i, decide (a i ∈ (b i).val) = z i) ∧ p.run a b = q.run x y := by
  classical
  let := Fintype.ofFinite ι
  by_cases h : p.depth = 0
  · obtain ⟨label, rfl⟩ : ∃ label, p = .output label := by
      cases p with
      | output label => exact ⟨label, rfl⟩
      | query => simp [RealProtocol.depth] at h
    refine ⟨∅, by simp, .output label, Nat.zero_le _, fun _ _ z _ => ?_⟩
    obtain ⟨a, b, hb⟩ := BalancedTable.exists_encoding z
    exact ⟨a, b, hb, rfl⟩
  let c := p.depth
  let j := 336 * c
  let X := (ι × Fin 4 → Bool) × Fin (2 ^ j)
  let Y := ((ι → Probe) → ι → BalancedTable (Fin 16)) × (ι → Probe)
  let P := p.comap (fun a : X => largeAddress a.1) (fun y : Y => y.1 y.2)
  have hj : 2 ^ j ∣ #(univ : Finset X) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.dvd_mul_left _ _
  have hc : P.depth ≤ c := (p.depth_comap _ _).trans_le le_rfl
  obtain ⟨L, H, q, hl, hL, hH, hq, hrun⟩ :=
    exists_split_of_bounds (ε := 1 / 128) (R := 33 / 16) (B₀ := 32)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) P hc univ hj
  simp only [inter_univ, show (1 - 1 / 128 : ℝ) = 127 / 128 by norm_num] at hrun
  simp only [card_univ] at hL
  obtain ⟨I, s, w, hcost, hrows⟩ :=
    exists_triple_rows (Nat.pos_of_ne_zero h) rfl L H hl hL hH
  let bits (x : I → Fin 8) (v : I × Fin 3) := smallCode.symm (x v.1) v.2
  choose k S hs using fun x => hrows (bits x)
  let tables (l : Fin (I.card * 3 + 1)) := translate I (s l) (w l)
  let Q (l) := q.comap S (fun y => probeColumns (tables l y))
  obtain ⟨R, hR, hr⟩ := Protocol.exists_aliceSelect k Q (d := 2 * j)
    (fun _ => by simpa only [Q, Protocol.depth_comap] using hq)
  refine ⟨I, ?_, R, ?_, fun x y z hz => ?_⟩
  · have hcard := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hcost
    omega
  · rw [Fintype.card_fin] at hR
    change R.depth ≤ 50672 * c
    unfold j at hR
    omega
  · let table := tables (k x) y
    obtain ⟨T, hT, W, _, _, hw, hwc, hd, hrect⟩ :=
      hrun (S x) (hs x).2.1 (probeColumns table)
    obtain ⟨f, hf, hsmall, hsupp⟩ := (hs x).2.2 T hT hd
    obtain ⟨r, b, hfpos, hb, hprobe⟩ := exists_mask_hit f hf table W hw hwc hsmall z
    obtain ⟨a, ha, hin, hout⟩ := hsupp r hfpos
    refine ⟨largeAddress a.1, table b,
      translate_correct I _ _ x y z hz a.1 r b hin hout hprobe, ?_⟩
    rw [hr]
    simpa only [P, Q, table, RealProtocol.run_comap, Protocol.run_comap] using
      hrect a ha (table, b) hb

/-- For every promise relation, the deterministic bit complexity of its balanced
eight-letter lift is at most 50672 times the real comparison complexity of its
balanced sixteen-letter lift. This protocol conversion has no additive cost. -/
theorem exists_balanced16_protocol (r : (ι → Bool) → Z → Prop)
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z)
    (hp : ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    ∃ q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z,
      q.depth ≤ 50672 * p.depth ∧
      ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (q.run x y) := by
  obtain ⟨I, _, q, hd, hq⟩ := exists_balanced16_core p
  refine ⟨q.comap (fun x i => x i.val) (fun y i => y i.val), ?_, fun x y => ?_⟩
  · rwa [Protocol.depth_comap]
  · obtain ⟨a, b, hb, he⟩ := hq (fun i => x i.val) (fun i => y i.val)
      (fun i => decide (x i ∈ (y i).val)) (fun _ => rfl)
    rw [Protocol.run_comap, ← he, ← funext hb]
    exact hp a b

end Cslib.Communication.Lifting
