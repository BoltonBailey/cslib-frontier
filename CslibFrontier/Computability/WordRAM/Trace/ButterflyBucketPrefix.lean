/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLaunch
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorLoop
import CslibFrontier.Computability.WordRAM.BankConjunction

/-!
# Routing and reconstruction of a physical clock bucket

## Main definitions

* `code` pairs the launch and the comparator loop in disjoint banks.

## Main results

* `exec` identifies the result with routing, literal reconstruction and the full neighbor
  check on the selected outgoing and incoming ports.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketPrefix

open Layers

/-- Check the layer-zero launch before traversing all scheduled updates. -/
def code : Code .exact (75 + 70) :=
  BucketLaunch.code.both ComparatorLoop.code BucketLaunch.verdict ComparatorLoop.verdict

/-- The conjunction is stored in the comparator bank. -/
abbrev verdict : Fin (75 + 70) := Fin.natAdd 75 ComparatorLoop.verdict

/-- The combined program verifies the initial layer, all comparisons and the incoming
neighbor conditions. The remaining two chronological checks and sorted memory operate
on the same port image. -/
theorem exec {h low t r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : PublicWiring.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let pre := (Clock.literals h low t advice).length
    let cap := Clock.length_literals advice cover
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let E := BucketEvents.physical v.1 v.2 low r k w base
    let G : BucketLiterals.Scan.Geometry :=
      ⟨min E.rows (pre - E.time), Clock.tickWidth r k w, width, E.source, E.time⟩
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length E.time
    let plen := (r + 2) * k + (w + 1)
    let L : BucketLiterals.Layout :=
      ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := Clock.bucketAdvice h low t advice v.2
    let issued := Clock.issuedLiteral E.time pad first slice
    let mask := Neighbors.mask (Clock.physicalSchedule h low r k w)
    let selected := Butterfly.selected mask v.1 out
    let src := FreeInput.input selected
    let copies := P.outBase true + SlotDirection.cells h low * width
    let last := P.outBase false + (SlotDirection.cells h low - 1) * width
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
      h + low ≤ m → Fits m (fixedAt + plen) → Fits m (tape + slice.length * w) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
      (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat) →
    ∃ y, ExecWithin m code
        ((BucketLaunch.initial P (h * width) copies last E G L mem).banks
          (ComparatorLoop.initial v low r k w base mem).regs) y
        (55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
          30 * (G.rows * G.chron) +
          ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 124) + 14) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ Butterfly.checks mask (fun _ _ => true) v out inc ∧
        Clock.localRows pre cap.le start v.2 issued
          (Clock.recoverTicks pre cap.le v.2 src) = src ∧
        Neighbors.checks (Clock.physicalSchedule h low r k w) (fun _ => src) v.2 selected
          (Butterfly.selected mask ((finRotate _).symm v.1) inc)) := by
  intro pre cap width P E G pad first plen L slice issued mask selected src copies last
    room timeFit header tapeEnd ho hi fixed image
  have hOne : Fits m 1 := room.of_le (by omega)
  have B : ComparatorPlan.Bounds h low r k w base m := ⟨timeFit, room⟩
  obtain ⟨a, ha, hma, hba, hva⟩ :=
    BucketLaunch.exec (base := base) v hv advice cover dense start fixedAt tape mem out inc
      room timeFit header tapeEnd ho hi fixed image
  obtain ⟨b, hb, hmb, hbb, hvb⟩ := ComparatorLoop.exec v B mem out inc ho hi
  obtain ⟨y, hy, hm, hbit, hyb⟩ := ha.both hb BucketLaunch.verdict ComparatorLoop.verdict
    hOne rfl hma hmb hba hbb
  refine ⟨y, hy.mono (by dsimp only [P, width, E, G, pre]; omega), hm, hbit, hyb.trans ?_⟩
  rw [hva, hvb]
  unfold Neighbors.checks
  exact ⟨fun ⟨⟨h₁, h₂, h₃⟩, h₄⟩ => ⟨h₁, h₃, h₄, h₂⟩,
    fun ⟨h₁, h₃, h₄, h₂⟩ => ⟨⟨h₁, h₂, h₃⟩, h₄⟩⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketPrefix
