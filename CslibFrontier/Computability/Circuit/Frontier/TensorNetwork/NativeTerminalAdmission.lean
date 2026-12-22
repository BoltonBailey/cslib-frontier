/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalRefreshLayout
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkDecisionTree

/-!
# Refresh admission after a certified shrinking history

Use the terminal arena of a nonempty shrinking schedule. The input width
cap propagates along the decision tree. The prefix frame keeps the raw
refresh words available even though the graph has already been computed.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGraphAdmission

open WordRAM PortRefresh RotationMap ShrinkVertexStep NativeIndexedPayload PlacementTable
open BundlePlan BundlePlan.NativeRegionAdmission NativeBlock

/-- Check the dependent refresh choice immediately after shrinking. The
paired verdict refers to the original raw input. A successful read supplies
the payload and both terminal tapes for the refresh writer. -/
theorem after_shrink {K D I : Type} [CommSemiring K] [Fintype D]
    {n j p r B s degree C k w t base raw limit : ℕ} {js : List ℕ} {S : ShrinkGrid K}
    {A : Level n (2 ^ j) (laneBits p r (j :: js))} {N : A.Network K}
    {F : I → Level (beforeRefresh (j :: js) n) (2 ^ p) (p + r)}
    {M : (i : I) → (F i).Network K}
    {paths : (i : I) → ShrinkVertexHistory p r (j :: js) A (F i)}
    {codec : PayloadCodec (guessRows p r (j :: js) n) I}
    (tree : ShrinkDecisionTree S p r (j :: js) A N I F M paths codec)
    (width : ∀ b, N.width b ≤ limit)
    {G : RotationMap (Fin (2 ^ p)) D} {rate : ℚ}
    {table : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable G (fun a => s * (z a).val) K}
    {J : I → Type*} (idx : ∀ i, (plan (F i) (M i)).RawIndex table degree rate C (J i))
    (e : D ≃ Fin (Fintype.card D)) (tape : PayloadTape (guessRows p r (j :: js) n))
    {first : Code .exact k} (flag : Fin k) {x y : Data k} (run : ExecWithin w first x y t)
    (bit : y.regs flag = (codec.read tape).isSome.toNat)
    (frame : ∀ addr < base, y.mem addr = x.mem addr)
    (degreePos : 0 < degree) (den : s * B ≠ 0) :
    let nodes := beforeRefresh (j :: js) n
    let T := (TerminalArena.finalArena p r js n j base).refreshArrays
    let copies := T.maxima + nodes * 2 ^ r
    let old := copies + nodes * 2 ^ r
    let W := (S.fieldFactor + 1) ^ (j :: js).length * (limit + 1)
    raw + nodes * 2 ^ r * (2 ^ p * Fintype.card D) ≤ base →
    (∀ i, codec.read tape = some i →
      (∀ b, y.mem (T.width + (arcNumber _ _ _ b).val) = (M i).width b) ∧
      ∀ b, y.mem (T.route + (arcNumber _ _ _ b).val) = (arcNumber _ _ _ ((F i).route b)).val) →
    NativeTableAdmission.Capacity w (2 ^ p) (Fintype.card D) degree B s C
      (WireEnergyGrid.copies W B s)
      (old + (nodes * 2 ^ r) * (2 * (2 ^ p * 2 ^ p)))
      (raw + (nodes * 2 ^ r) * (2 ^ p * Fintype.card D)) W
      (Finset.univ.sup fun z => (table z).bound)
      rate →
    let regs := (initial T nodes p r B s degree C (Fintype.card D) W raw copies old rate x.mem).regs
    let whole := (codec.pair fun i => SelectionDecoder.refresh (idx i)).read
      (tape, rawWords nodes p r e raw x.mem)
    ∃ z, ExecWithin w (guarded first flag p B (fun dir => (table dir).bound))
        (Data.banks x regs) z
        (t + (if (codec.read tape).isSome then time nodes p r B (Fintype.card D) + 2 else 2)) ∧
      z.regs (flag.castAdd 114) = whole.isSome.toNat ∧
      (∀ addr < base, z.mem addr = x.mem addr) ∧
      (∀ addr, addr < T.maxima ∨ old + 2 * (nodes * 2 ^ p * 2 ^ (p + r)) ≤ addr →
        z.mem addr = y.mem addr) ∧
      ∀ i j, whole = some ⟨i, j⟩ →
        (∀ v g (port : Fin (2 ^ p)) (edge : D),
          z.mem (raw + ((regionNumber v g).val * (2 ^ p * Fintype.card D) +
            (port.val * Fintype.card D + (e edge).val))) =
              ((idx i).rows j (v, g)).val (port, edge)) ∧
        (∀ b, z.mem (T.width + (arcNumber _ _ _ b).val) = (M i).width b) ∧
        ∀ b, z.mem (T.route + (arcNumber _ _ _ b).val) =
          (arcNumber _ _ _ ((F i).route b)).val := by
  intro nodes T copies old W payload stored cap regs whole
  obtain ⟨layout, below⟩ := TerminalArena.refresh_layout p r js n j base
  have bound (i : I) (_ : codec.read tape = some i) (b) : (M i).width b ≤ W :=
    (Nat.le_succ _).trans ((tree.matches_write i).width_le width b)
  obtain ⟨z, both, verdict, keep, image⟩ :=
    after_prefix M idx e T old raw copies W codec tape flag run bit
      (fun i hit => (stored i hit).1) (fun i hit => (stored i hit).2)
      (fun _ => by rw [rawWords_of_frame e payload frame]; exact fun _ _ => rfl)
      layout (payload.trans below) le_rfl le_rfl bound degreePos den cap
  exact ⟨z, both, verdict, fun a ha =>
    (keep a (.inl (ha.trans_le below))).trans (frame a ha), keep, image⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGraphAdmission
