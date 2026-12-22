/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.ComparisonSimulation
import CslibFrontier.Computability.Communication.Lifting.ComparisonSplit
import CslibFrontier.Computability.Communication.Lifting.PromiseColumns
import CslibFrontier.Computability.Communication.Lifting.PromiseRows
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.Communication.Announce

/-!
# Constant-overhead deterministic-to-real lifting for promise relations

For every relation on Boolean strings, a comparison protocol of depth `c` on
256-entry index tables gives a bit protocol of depth at most `22768 * c` on
16-entry tables. Both alphabets here allow all Boolean tables. Encode a promise
by allowing every answer outside the domain.

The protocol reads only a fixed set of at most `2 ^ (22000 * c)` coordinates.
It simulates comparisons on representatives of these inputs. At a stopping leaf,
the remaining rectangle realizes *every* completion of the logical string. The
witness pair may depend on the completion, but the output is fixed. This is why
the argument works for arbitrary answer sets, including disconnected ones.

## Main results

* `exists_index_core` gives the coordinate set and the simultaneous guarantee for
  all completions, even without a correctness hypothesis on the comparison tree.
* `exists_constant_index_protocol` transfers correctness for arbitrary relations.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Logic.PL.StabbingPlanes

variable {ι Z : Type*}

private def packRow (a : RowBit ι → Bool) (i : ι) : IndexAddress :=
  fun r => a ⟨i, r.2, r.1⟩

private def encodeTable [DecidableEq ι] (I : Finset ι) (e : (Fin 4 → Bool) ≃ Fin 16)
    (s : ι × Fin 4 → Bool) (w : PairedRow ι) (y : I → Fin 16 → Bool)
    (b : ι → Probe) (i : ι) (v : IndexAddress) : Bool :=
  if h : i ∈ I then
    y ⟨i, h⟩ (e fun d => w ((i, d), s (i, d)) ^^ v (d, s (i, d)))
  else v ((b i).tag.position, (b i).group) ^^ (b i).tag.value

private theorem encodeTable_correct [DecidableEq ι] (I : Finset ι) (e : (Fin 4 → Bool) ≃ Fin 16)
    (s : ι × Fin 4 → Bool) (w : PairedRow ι) (x : I → Fin 16) (y : I → Fin 16 → Bool)
    (z : ι → Bool) (hz : ∀ i : I, z i = y i (x i))
    (a r : RowBit ι → Bool) (b : ι → Probe)
    (hin : ∀ (i : I) d, a ⟨i.val, s (i.val, d), d⟩ =
      (w ((i.val, d), s (i.val, d)) ^^ e.symm (x i) d))
    (hout : ∀ i ∉ I, ∀ t d, a ⟨i, t, d⟩ = r ⟨i, t, d⟩)
    (hprobe : ∀ i, (r ⟨i, (b i).group, (b i).tag.position⟩ ^^ (b i).tag.value) = z i) (i : ι) :
    encodeTable I e s w y b i (packRow a i) = z i := by
  by_cases hi : i ∈ I
  · have h : (fun d => w ((i, d), s (i, d)) ^^ packRow a i (d, s (i, d))) =
        e.symm (x ⟨i, hi⟩) := by
      funext d
      simp [packRow, hin ⟨i, hi⟩ d]
    rw [encodeTable, dite_eq_left hi, h, e.apply_symm_apply]
    exact (hz ⟨i, hi⟩).symm
  · rw [encodeTable, dite_eq_right hi, packRow, hout i hi, hprobe]

variable [Finite ι]

/-- A depth-`c` comparison tree on unrestricted 256-entry tables has a simulation
on a fixed set of at most `2 ^ (22000 * c)` coordinates. For each input to the
smaller tree its single output is attained by the comparison tree for **every**
completion of the lookup string, using at most `22768 * c` bits of communication. -/
theorem exists_index_core (p : RealProtocol (ι → IndexAddress) (ι → IndexAddress → Bool) Z) :
    ∃ I : Finset ι, I.card ≤ 2 ^ (22000 * p.depth) ∧
      ∃ q : Protocol (I → Fin 16) (I → Fin 16 → Bool) Z,
        q.depth ≤ 22768 * p.depth ∧
        ∀ x y (z : ι → Bool), (∀ i : I, z i = y i (x i)) →
          ∃ (a : ι → IndexAddress) (b : ι → IndexAddress → Bool),
            (∀ i, b i (a i) = z i) ∧ p.run a b = q.run x y := by
  classical
  let := Fintype.ofFinite ι
  by_cases h : p.depth = 0
  · obtain ⟨u, rfl⟩ : ∃ u, p = .output u := by
      cases p with
      | output u => exact ⟨u, rfl⟩
      | query => simp [RealProtocol.depth] at h
    exact ⟨∅, by simp, .output u, Nat.zero_le _, fun _ _ z _ =>
      ⟨fun _ _ => false, fun i _ => z i, fun _ => rfl, rfl⟩⟩
  let c := p.depth
  let j := 384 * c
  let X := (RowBit ι → Bool) × Fin (2 ^ j)
  let Y := ((ι → Probe) → ι → IndexAddress → Bool) × (ι → Probe)
  let P := p.comap (fun a : X => packRow a.1) (fun y : Y => y.1 y.2)
  have hc : P.depth ≤ c := (p.depth_comap _ _).trans_le le_rfl
  have hj : 2 ^ j ∣ #(univ : Finset X) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.dvd_mul_left _ _
  obtain ⟨L, H, q, hl, hL, hH, hq, hrun⟩ :=
    exists_split_of_bounds (ε := 1 / 32) (R := 9 / 4) (B₀ := 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) P hc univ hj
  simp only [inter_univ, show (1 - 1 / 32 : ℝ) = 31 / 32 by norm_num] at hrun
  simp only [card_univ] at hL
  obtain ⟨I, s, w, hcost, hrows⟩ :=
    exists_promise_rows (Nat.pos_of_ne_zero h) rfl L H hl hL hH
  let e : (Fin 4 → Bool) ≃ Fin 16 := Fintype.equivFinOfCardEq
    (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      decide)
  let bits (x : I → Fin 16) (v : I × Fin 4) := e.symm (x v.1) v.2
  choose k S hs using fun x => hrows (bits x)
  let Q (l : Fin (I.card * 4 + 1)) :=
    q.comap S (fun y => probeColumns (encodeTable I e (s l) (w l) y))
  obtain ⟨R, hR, hr⟩ := Protocol.exists_aliceSelect k Q (d := 2 * j)
    (fun _ => by simpa only [Q, Protocol.depth_comap] using hq)
  refine ⟨I, ?_, R, ?_, fun x y z hz => ?_⟩
  · exact le_trans (by omega : I.card ≤ I.card * 4 + 1)
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hcost)
  · rw [Fintype.card_fin] at hR
    change R.depth ≤ 22768 * c
    unfold j at hR
    omega
  · let table := encodeTable I e (s (k x)) (w (k x)) y
    obtain ⟨T, hT, W, _, _, hw, hwc, hd, hrect⟩ :=
      hrun (S x) (hs x).2.1 (probeColumns table)
    obtain ⟨f, hf, hsmall, hsupp⟩ := (hs x).2.2 T hT hd
    obtain ⟨r, b, hfpos, hb, hprobe⟩ := exists_probe_hit f hf table W hw hwc hsmall z
    obtain ⟨a, ha, hin, hout⟩ := hsupp r hfpos
    refine ⟨packRow a.1, table b,
      encodeTable_correct I e _ _ x y z hz a.1 r b hin hout hprobe, ?_⟩
    rw [hr]
    simpa only [P, Q, RealProtocol.run_comap, Protocol.run_comap] using
      hrect a ha (table, b) hb

/-- Constant-overhead deterministic-to-real lifting for every relation on a finite
Boolean cube. The full lookup string is preserved. In particular, allowing every
label off the promise gives the same bound for arbitrary promise search. -/
theorem exists_constant_index_protocol (r : (ι → Bool) → Z → Prop)
    (p : RealProtocol (ι → IndexAddress) (ι → IndexAddress → Bool) Z)
    (hp : ∀ x y, r (fun i => y i (x i)) (p.run x y)) :
    ∃ q : Protocol (ι → Fin 16) (ι → Fin 16 → Bool) Z,
      q.depth ≤ 22768 * p.depth ∧ ∀ x y, r (fun i => y i (x i)) (q.run x y) := by
  obtain ⟨I, _, q, hd, hq⟩ := exists_index_core p
  refine ⟨q.comap (fun x i => x i.val) (fun y i => y i.val), ?_, fun x y => ?_⟩
  · rwa [Protocol.depth_comap]
  · obtain ⟨a, b, hlookup, hout⟩ := hq (fun i => x i.val) (fun i => y i.val)
      (fun i => y i (x i)) (fun _ => rfl)
    rw [Protocol.run_comap, ← hout, ← funext hlookup]
    exact hp a b

end Cslib.Communication.Lifting
