/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshGraphAdmission
public import CslibFrontier.Computability.WordRAM.CheckedChoice

/-!
# Guarded refresh admission on a decoded terminal graph

A rejected prefix skips refresh admission. Otherwise the refresh checker
reads the graph written by the prefix and checks a second candidate
against that graph. Both branches preserve the exterior of the scratch
area as it stood immediately after the prefix.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGraphAdmission

open WordRAM PortRefresh RotationMap ShrinkVertexStep NativeIndexedPayload PlacementTable
open BundlePlan BundlePlan.NativeRegionAdmission

/-- The demand-table cursor starts at zero in the refresh bank. -/
private abbrev zero : Fin 114 := Fin.castAdd 68 (Fin.natAdd 27 (0 : Fin 19))

/-- Attach the refresh checker to any producer of the selected terminal graph. -/
def guarded {k : ℕ} (first : Code .exact k) (flag : Fin k) (p B : ℕ)
    (bound : (RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) → ℕ) : Code .exact (k + 114) :=
  CheckedChoice.code first flag (code p B bound) zero result

/-- The refresh image uses the publicly numbered region and port-edge product. -/
@[expose] def rawWords {D : Type} [Fintype D] (n p r : ℕ) (e : D ≃ Fin (Fintype.card D))
    (raw : ℕ) (mem : ℕ → ℕ) (x : Fin n × BitString r) (j : Fin (2 ^ p) × D) : ℕ :=
  mem (raw + (regionNumber x.1 x.2).val * (2 ^ p * Fintype.card D) + (arcOrder e j).val)

/-- The result equals the paired decoder on every input, and the check preserves every
word through the terminal graph on both branches. A successful read also supplies
the three arrays used by the refresh writer. -/
theorem after_prefix {n p r B s degree C k w t : ℕ} {K D : Type} {I Tape : Type*} [Fintype D]
    {G : RotationMap (Fin (2 ^ p)) D} {rate : ℚ}
    {table : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable G (fun a => s * (z a).val) K}
    {L : I → Level n (2 ^ p) (p + r)} (N : (i : I) → (L i).Network K) {J : I → Type*}
    (idx : ∀ i, (plan (L i) (N i)).RawIndex table degree rate C (J i))
    (e : D ≃ Fin (Fintype.card D)) (T : NativeRegionScan.Arrays) (old raw copies W : ℕ)
    (a : SelectionDecoder Tape I) (tape : Tape) {first : Code .exact k} (flag : Fin k)
    {x y : Data k} (run : ExecWithin w first x y t)
    (bit : y.regs flag = (a.read tape).isSome.toNat)
    (widthAt : ∀ i, a.read tape = some i → ∀ b, y.mem (T.width + (arcNumber _ _ _ b).val) =
      (N i).width b)
    (routeAt : ∀ i, a.read tape = some i → ∀ b, y.mem (T.route + (arcNumber _ _ _ b).val) =
      (arcNumber _ _ _ ((L i).route b)).val)
    (rawAt : (a.read tape).isSome → ∀ region edge,
      rawWords n p r e raw y.mem region edge =
        rawWords n p r e raw x.mem region edge)
    (graph : NativeRegionScan.Layout T (n * 2 ^ p * 2 ^ (p + r)))
    (payload : raw + (n * 2 ^ r) * (2 ^ p * Fintype.card D) ≤ T.maxima)
    (maxEnd : T.maxima + n * 2 ^ r ≤ copies) (copyEnd : copies + n * 2 ^ r ≤ old)
    (bound : ∀ i, a.read tape = some i → ∀ b, (N i).width b ≤ W)
    (degreePos : 0 < degree) (den : s * B ≠ 0)
    (cap : NativeTableAdmission.Capacity w (2 ^ p) (Fintype.card D) degree B s C
      (WireEnergyGrid.copies W B s)
      (old + (n * 2 ^ r) * (2 * (2 ^ p * 2 ^ p)))
      (raw + (n * 2 ^ r) * (2 ^ p * Fintype.card D)) W (Finset.univ.sup fun z => (table z).bound)
      rate) :
    let regs := (initial T n p r B s degree C (Fintype.card D) W raw copies old rate x.mem).regs
    let whole := (a.pair fun i => SelectionDecoder.refresh (idx i)).read
      (tape, rawWords n p r e raw x.mem)
    ∃ z, ExecWithin w (guarded first flag p B (fun dir => (table dir).bound))
        (Data.banks x regs) z
        (t + (if (a.read tape).isSome then time n p r B (Fintype.card D) + 2 else 2)) ∧
      z.regs (flag.castAdd 114) = whole.isSome.toNat ∧
      (∀ addr, addr < T.maxima ∨ old + 2 * (n * 2 ^ p * 2 ^ (p + r)) ≤ addr →
        z.mem addr = y.mem addr) ∧
      ∀ i j, whole = some ⟨i, j⟩ →
        (∀ v g (port : Fin (2 ^ p)) (edge : D),
          z.mem (raw + ((regionNumber v g).val * (2 ^ p * Fintype.card D) +
            (port.val * Fintype.card D + (e edge).val))) =
              ((idx i).rows j (v, g)).val (port, edge)) ∧
        (∀ b, z.mem (T.width + (arcNumber _ _ _ b).val) = (N i).width b) ∧
        ∀ b, z.mem (T.route + (arcNumber _ _ _ b).val) =
          (arcNumber _ _ _ ((L i).route b)).val := by
  intro regs whole
  let words := rawWords n p r e raw x.mem
  let tail (i : I) := ((SelectionDecoder.refresh (idx i)).read words).map (Sigma.mk i)
  let frame (_ : I) (z : Data 114) := ∀ addr,
    addr < T.maxima ∨ old + 2 * (n * 2 ^ p * 2 ^ (p + r)) ≤ addr → z.mem addr = y.mem addr
  have ref : regs zero = 0 := by
    simp only [regs, initial, zero, Data.banks, Fin.addCases_left, Fin.addCases_right]
    rfl
  obtain ⟨z, both, verdict, skip, ran⟩ := CheckedChoice.exec
    (q := code p B (fun z => (table z).bound))
    (u := time n p r B (Fintype.card D)) flag zero result regs run ref
    (a.read tape) tail bit frame (by
      intro i hi
      obtain ⟨v, checked, ans, kept⟩ := exec (idx i) e T old raw copies W y.mem words
        (widthAt i hi) (routeAt i hi) (rawAt (by simp [hi])) graph payload maxEnd copyEnd
        (bound i hi) degreePos den cap
      exact ⟨v, checked, by simpa only [tail, Option.isSome_map] using ans, kept⟩)
  have kept : ∀ addr, addr < T.maxima ∨ old + 2 * (n * 2 ^ p * 2 ^ (p + r)) ≤ addr →
      z.mem addr = y.mem addr := by
    cases head : a.read tape with
    | none => exact fun addr _ => congrArg (fun d => d.mem addr) (skip head)
    | some i => exact ran i head
  refine ⟨z, both, verdict, kept, ?_⟩
  intro i j hit
  obtain ⟨left, right⟩ := (SelectionDecoder.pair_read_some a
    (fun i => SelectionDecoder.refresh (idx i)) tape words ⟨i, j⟩).mp hit
  refine ⟨(read_iff_indices (idx i) e j (rawAt (by simp [left]))
    (fun addr _ h => kept addr (.inl (h.trans_le payload)))).mp right, ?_, ?_⟩
  · intro b
    exact (kept _ (.inl ((Nat.add_lt_add_left (arcNumber _ _ _ b).isLt _).trans_le
      graph.width))).trans (widthAt i left b)
  · intro b
    exact (kept _ (.inl ((Nat.add_lt_add_left (arcNumber _ _ _ b).isLt _).trans_le
      graph.route))).trans (routeAt i left b)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGraphAdmission
