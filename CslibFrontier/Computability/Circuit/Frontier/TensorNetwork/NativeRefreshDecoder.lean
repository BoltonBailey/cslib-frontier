/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshAdmissionLoop
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectionDecoder

/-!
# The native refresh verdict recognizes exactly the decoder domain

The external tape may contain any natural words. The fixed loop visits every numbered
region and accepts precisely the arrays that decode to a refresh index.

## Main results

* `exec` identifies the verdict, bounds the running time and proves memory preservation.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRefreshDecoder

open WordRAM RotationMap NativeRegionAdmission Finset ShrinkPacking

variable {X K I : Type*} {D : Type} [Fintype D] {n B s degree C R : ℕ} {rate : ℚ}
  {G : RotationMap (Fin n) D} {P : BundlePlan X n}
  {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}

/-- Number of copies determined by the largest width across all ties of the block. -/
abbrev copies (P : BundlePlan X n) (x : X) (B s : ℕ) :=
  WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s

/-- Public register layout for consecutive equal-length rows. -/
@[expose] def layout (oldBase rawBase copyBase W n edges degree s C : ℕ) (rate : ℚ) :
    NativeAdmissionLoop.Layout :=
  ⟨oldBase, rawBase, copyBase, 2 * (n * n), n * edges, W, degree * rate.den,
    n * (-rate.num).toNat, n * rate.num.toNat, n * rate.den * C, s⟩

open Classical in
/-- On arbitrary payload words the machine returns the actual decoder's acceptance bit. -/
theorem exec (idx : P.RawIndex S degree rate C I) (regions : X ≃ Fin R)
    (e : D ≃ Fin (Fintype.card D)) (hn : 0 < n) (hd : 0 < degree) (hs : 0 < s)
    (raw : X → Fin n × D → ℕ) (oldBase rawBase copyBase W : ℕ) (mem : ℕ → ℕ) {w : ℕ}
    (oldReads : ∀ x j, mem (oldBase + (regions x).val * (2 * (n * n)) +
      (tieOrder n j).val) = P.blockWidth x j)
    (rawReads : ∀ x j, mem (rawBase + (regions x).val * (n * Fintype.card D) +
      (arcOrder e j).val) = raw x j)
    (copyReads : ∀ x, mem (copyBase + (regions x).val) = copies P x B s)
    (small : ∀ x j, P.blockWidth x j ≤ W)
    (copyRoom : 0 < R → Fits w (copyBase + R))
    (room : ∀ x, NativeTableAdmission.Capacity w n (Fintype.card D) degree B s C (copies P x B s)
      (oldBase + (regions x).val * (2 * (n * n))) (rawBase + (regions x).val * (n * Fintype.card D))
      W (univ.sup fun z => (S z).bound) rate) :
    ∃ y, ExecWithin w (NativeAdmissionLoop.code n B (fun z => (S z).bound))
      (NativeAdmissionLoop.initial (layout oldBase rawBase copyBase W n (Fintype.card D)
        degree s C rate) R mem) y ((NativeTableAdmission.time n (Fintype.card D) B + 41) * R + 2) ∧
      y.mem = mem ∧ y.regs NativeAdmissionLoop.verdict =
        ((SelectionDecoder.refresh idx).read raw).isSome.toNat := by
  let a := layout oldBase rawBase copyBase W n (Fintype.card D) degree s C rate
  let legal (x : X) := LegalRaw (P.blockWidth x) degree rate C (copies P x B s) s
    (S (idx.direction x)).bound (raw x)
  let numbered (i : ℕ) := ∀ hi : i < R, legal (regions.symm ⟨i, hi⟩)
  let (i : ℕ) : Decidable (numbered i) := propDecidable _
  have check (i : ℕ) (hi : i < R) : ∃ y,
      ExecWithin w (NativeTableAdmission.code n B (fun z => (S z).bound)) (a.row i mem) y
        (NativeTableAdmission.time n (Fintype.card D) B) ∧ y.mem = mem ∧
        y.regs NativeTableAdmission.result = (decide (numbered i)).toNat := by
    let x := regions.symm ⟨i, hi⟩
    have loc : (regions x).val = i := congrArg Fin.val (regions.apply_symm_apply _)
    have cap := room x
    rw [← copyReads x] at cap
    obtain ⟨y, run, ym, ok, bits⟩ := NativeTableAdmission.exec n degree B s C hn hd hs rate e
      (fun z => (S z).bound) (idx.direction x) (P.blockWidth x) (raw x) _ _ _ W mem (oldReads x)
      (rawReads x) (small x) (idx.direction_eq x) (copyReads x) cap
    rw [copyReads x] at ok
    have eq : numbered i ↔ legal x := ⟨fun h => h hi, fun h _ => h⟩
    have bit : y.regs NativeTableAdmission.result = (decide (numbered i)).toNat := by
      by_cases h : numbered i
      · rw [decide_eq_true h]
        exact ok.mpr (eq.mp h)
      · rw [decide_eq_false h]
        exact bits.resolve_right (fun v => h (eq.mpr (ok.mp v)))
    rw [loc] at run
    exact ⟨y, run, ym, bit⟩
  have ends (pos : 0 < R) : Fits w (oldBase + R * (2 * (n * n))) ∧
      Fits w (rawBase + R * (n * Fintype.card D)) := by
    let last : Fin R := ⟨R - 1, by omega⟩
    have top : last.val + 1 = R := Nat.sub_add_cancel pos
    have cap := room (regions.symm last)
    rw [regions.apply_symm_apply] at cap
    rw [← top, Nat.succ_mul last.val, Nat.succ_mul last.val, ← Nat.add_assoc oldBase,
      ← Nat.add_assoc rawBase]
    exact ⟨cap.spanOld, cap.spanRaw⟩
  obtain ⟨y, run, ym, bit⟩ := NativeAdmissionLoop.exec a n B R (fun z => (S z).bound) mem
    numbered (fun h => (ends h).1) (fun h => (ends h).2) copyRoom check
  have allRows : (∀ i < R, numbered i) ↔ ∀ x, legal x := by
    constructor
    · intro h x
      have hx : legal (regions.symm (regions x)) := h _ (regions x).isLt (regions x).isLt
      rwa [Equiv.symm_apply_apply] at hx
    · exact fun h _ _ _ => h _
  refine ⟨y, run, ym, bit.trans ?_⟩
  apply congrArg Bool.toNat
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
    (allRows.trans (SelectionDecoder.refresh_read_isSome idx raw).symm))

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRefreshDecoder
