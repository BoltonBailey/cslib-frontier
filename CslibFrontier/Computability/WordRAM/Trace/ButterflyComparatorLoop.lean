/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorPlan
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorSetup
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyFreeInput
import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorRead
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Scan the physical comparator rectangle

## Main definitions

* `code` reuses the same 31 scratch registers for every layer and offset.

## Main results

* `exec` identifies the final verdict with the complete layer condition on the selected
  port words. Its cost includes address generation, checking and accumulation.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorLoop

open Layers Clock BucketCompare

private abbrev plan : Fin 39 → Fin 70 := Fin.castAdd 31
private abbrev checks : Fin 31 → Fin 70 := Fin.natAdd 39

/-- Accumulated verdict for the completed comparator rows. -/
abbrev verdict : Fin 70 := Fin.castAdd 31 ComparatorPlan.verdict

private def advance : Code .exact 70 :=
  .seq (.op (.exactBin .mul verdict verdict (checks Check.rowVerdict)))
    (.op (.exactBin .add (plan ComparatorPlan.cursor) (plan ComparatorPlan.cursor)
      (plan ComparatorPlan.one)))

private def body : Code .exact 70 :=
  .seq ComparatorPlan.setup (.seq (Check.rowCode.rename checks) advance)

/-- A single fixed read-only program for every comparator row in the bucket. -/
def code : Code .exact 70 :=
  .loop (.lt (plan ComparatorPlan.cursor) (plan ComparatorPlan.limit)) body

/-- The loop starts with an accepting empty prefix, from arbitrary underlying memory. -/
@[expose] def initial {h : ℕ} (v : Position h) (low r k w base : ℕ) (mem : ℕ → ℕ) : Data 70 :=
  (ComparatorPlan.initial v low r k w base 0 true mem).banks (fun _ : Fin 31 => 0)

/-- One predicate for the actual source and destination rows of the physical update. -/
private def ChecksAt {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Clock.Port h low r k w → Bool)
    (t : Fin ((h + low) * (h + low))) (o : Offset low) : Prop :=
  let p := physicalSchedule h low r k w
  let exit := Butterfly.selected (Neighbors.mask p) v.1 out
  let enter := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
  (fun b => exit (.inl (t.succ, o, b))) =
    p.update t v.2 o (fun b => exit (.inl (t.castSucc, o, b)))
      (fun b => enter (.inl (t.castSucc, p.offset t o, b)))

private theorem advance_exec {m n r s : ℕ} (x : Data 70)
    (ht : x.regs (plan ComparatorPlan.cursor) = n)
    (ho : x.regs (plan ComparatorPlan.one) = 1)
    (hv : x.regs verdict = r) (hs : x.regs (checks Check.rowVerdict) = s)
    (hr : r ≤ 1) (hb : s ≤ 1) (hOne : Fits m 1) (hf : Fits m (n + 1)) :
    ∃ y, ExecWithin m advance x y 2 ∧ y.mem = x.mem ∧
      y.regs (plan ComparatorPlan.cursor) = n + 1 ∧
      y.regs verdict = r * s := by
  wram_exec [advance, ht, ho, hv, hs, hOne.of_le (Nat.mul_le_mul hr hb), hf]
  wram_simp

/-- A layer-major index ranges over all comparator layers and all bucket offsets. -/
abbrev Count (h low : ℕ) := (h + low) * (h + low) * 2 ^ low

private def layerAt {h low : ℕ} (i : Fin (Count h low)) :
    Fin ((h + low) * (h + low)) :=
  ⟨i.val / 2 ^ low, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos low)).mpr i.isLt⟩

private def offsetAt {h low : ℕ} (i : Fin (Count h low)) : Offset low :=
  ⟨i.val % 2 ^ low, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem step {h low r k w base m : ℕ} (v : Position h)
    (B : ComparatorPlan.Bounds h low r k w base m) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) (x : Data 70)
    (H : ComparatorPlan.Ready v low r k w base (x.comap plan)) (hm : x.mem = mem)
    (hv : x.regs verdict ≤ 1) (i : Fin (Count h low))
    (hx : x.regs (plan ComparatorPlan.cursor) = i.val)
    (ho : let W := tickWidth r k w + memoryWidth h low w
      let P := RelayScan.physical v.1 low W base
      ∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat)
    (hi : let W := tickWidth r k w + memoryWidth h low w
      let P := RelayScan.physical v.1 low W base
      ∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) :
    ∃ y, ExecWithin m body x y (14 * (w + 1 + (h + low)) +
        11 * (tickWidth r k w + memoryWidth h low w) + 122) ∧
      y.mem = mem ∧ ComparatorPlan.Ready v low r k w base (y.comap plan) ∧
      y.regs (plan ComparatorPlan.cursor) = i.val + 1 ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ x.regs verdict = 1 ∧ ChecksAt v out inc (layerAt i) (offsetAt i)) := by
  let t := layerAt i
  let o := offsetAt i
  let left := x.comap plan
  let scratch := x.regs ∘ checks
  have split : left.banks scratch = x :=
    Data.ext (funext <| Fin.addCases (m := 39) (n := 31) (fun j => by
      simp only [Data.banks, Fin.addCases_left]; rfl) fun j => by
      simp only [Data.banks, Fin.addCases_right]; rfl) rfl
  obtain ⟨a, ha, ham, haIndex, haVerdict, haReady⟩ :=
    ComparatorPlan.setup_exec left scratch H B t o
      (congrArg (· / 2 ^ low) hx) (congrArg (· % 2 ^ low) hx)
  rw [split] at ha
  have hl : left.mem = mem := hm
  rw [hl] at ha ham
  have room := B.memory.of_le (Nat.le_add_right _ _)
  obtain ⟨b, hb, hbm, hcb, hcVerdict⟩ :=
    Check.row_exec (base := base) v t o mem out inc room ho hi
  let regs := (ComparatorPlan.inputs v low r k w base t o mem).regs
  have hr : ExecWithin m Check.rowCode ⟨regs, a.mem⟩ b
      (14 * (w + 1 + (h + low)) + 11 * (tickWidth r k w + memoryWidth h low w) + 14) := by
    rw [ham]
    exact hb
  let C := b.extend checks (a.banks regs)
  have cPlan (j : Fin 39) : C.regs (plan j) = a.regs j := by
    unfold C
    rw [Data.extend_regs_of_forall_ne b _ _ fun i => (Fin.castAdd_ne_natAdd j i).symm]
    simp only [Data.banks, Fin.addCases_left]
  have bit : C.regs (checks Check.rowVerdict) = b.regs Check.rowVerdict :=
    Data.extend_regs_of_eq (Fin.natAdd_injective 31 39) b _ _ _ rfl
  obtain ⟨y, hy, hym, hIndex, hyv⟩ := advance_exec C ((cPlan _).trans (haIndex.trans hx))
    ((cPlan _).trans (haReady _ (by decide) (by decide))) ((cPlan _).trans haVerdict) bit
    hv hcb (B.rows.of_le (Nat.zero_lt_of_lt i.isLt)) (B.rows.of_le i.isLt)
  have hReady : ComparatorPlan.Ready v low r k w base (y.comap plan) := fun j h₁ h₂ =>
    (hy.regs_eq ((by decide : ∀ j : Fin 39, 1 ≤ j.val → j.val ≤ 17 →
      advance.Preserves (plan j)) j h₁ h₂)).trans ((cPlan j).trans (haReady j h₁ h₂))
  exact ⟨y, (ha.seq ((hr.banks_right a regs).seq hy)).mono (by omega), hym.trans hbm,
    hReady, hIndex,
    hyv ▸ Nat.mul_le_mul hv hcb, by rw [hyv, mul_eq_one]; exact and_congr Iff.rfl hcVerdict⟩

private def Prefix {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Clock.Port h low r k w → Bool) (n : ℕ) : Prop :=
  ∀ i : Fin (Count h low), i.val < n → ChecksAt v out inc (layerAt i) (offsetAt i)

private theorem prefix_succ {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Clock.Port h low r k w → Bool) (i : Fin (Count h low)) :
    Prefix v out inc (i.val + 1) ↔
      Prefix v out inc i.val ∧ ChecksAt v out inc (layerAt i) (offsetAt i) :=
  ⟨fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩, fun ⟨h, tail⟩ j hj =>
    (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h j) fun eq => Fin.ext eq ▸ tail⟩

/-- The scalar rectangle checks are precisely the ordinary-layer conjunct of the
physical bucket, evaluated on the selected sides of the actual port packet. -/
private theorem checksAt_iff_layers {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let p := physicalSchedule h low r k w
    let exit := Butterfly.selected (Neighbors.mask p) v.1 out
    let enter := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
    (∀ t o, ChecksAt v out inc t o) ↔
      Layers.Checks p (fun _ => FreeInput.input exit) v.2 (exit ∘ Sum.inl) (enter ∘ Sum.inl) := by
  intro p exit enter
  exact ⟨fun h => ⟨fun _ _ => rfl, fun t o b => congrFun (h t o) b⟩,
    fun h t o => funext (h.2 t o)⟩

/-- The fixed rectangular comparator loop checks every physical update with one verdict.
The bound includes all scalar address generation, register copies and comparator execution. -/
theorem exec {h low r k w m base : ℕ} (v : Position h)
    (B : ComparatorPlan.Bounds h low r k w base m) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let W := tickWidth r k w + memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    let p := physicalSchedule h low r k w
    let exit := Butterfly.selected (Neighbors.mask p) v.1 out
    let enter := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    ∃ y, ExecWithin m code (initial v low r k w base mem) y
        (Count h low * (14 * (w + 1 + (h + low)) + 11 * W + 124) + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        Layers.Checks p (fun _ => FreeInput.input exit) v.2
          (exit ∘ Sum.inl) (enter ∘ Sum.inl)) := by
  intro W P p exit enter ho hi
  let x := initial v low r k w base mem
  let I (i : ℕ) (z : Data 70) := ComparatorPlan.Ready v low r k w base (z.comap plan) ∧
    z.mem = mem ∧ z.regs verdict ≤ 1 ∧ (z.regs verdict = 1 ↔ Prefix v out inc i)
  obtain ⟨y, run, ⟨_, hm, hb, hv⟩, _⟩ := ExecWithin.loop_count
    (N := Count h low) (T := 14 * (w + 1 + (h + low)) + 11 * W + 122)
    (index := plan ComparatorPlan.cursor) (limit := plan ComparatorPlan.limit) (body := body)
    (x := x) I
    (fun _ h => h.1 _ (by decide) (by decide)) (by
      intro z hinv hz
      obtain ⟨hzr, hzm, hzb, hzv⟩ := hinv
      let i : Fin (Count h low) := ⟨z.regs (plan ComparatorPlan.cursor), hz⟩
      obtain ⟨a, ha, ham, har, hai, hab, hav⟩ := step v B mem out inc z hzr hzm hzb i rfl ho hi
      exact ⟨a, ha, ⟨har, ham, hab, hav.trans ((and_congr hzv Iff.rfl).trans
        (prefix_succ v out inc i).symm)⟩, hai⟩)
    (by change 0 ≤ _; omega) ⟨by
      intro j _ _
      simp only [x, initial, Data.banks, Data.comap_regs, Data.comap_mem, Fin.addCases_left]
      rfl,
      rfl, by change 1 ≤ 1; omega, by
      change 1 = 1 ↔ Prefix v out inc 0
      simp [Prefix]⟩
  refine ⟨y, ?_, hm, hb, hv.trans ?_⟩
  · change ExecWithin m _ _ y ((Count h low - 0) *
      (14 * (w + 1 + (h + low)) + 11 * W + 122 + 2) + 2) at run
    simpa only [code, Nat.sub_zero, Nat.add_assoc] using run
  · refine Iff.trans ?_ (checksAt_iff_layers v out inc)
    constructor
    · intro all t o
      let pair := @finProdFinEquiv ((h + low) * (h + low)) (2 ^ low)
      have read (i : Fin (Count h low)) :
          ChecksAt v out inc (pair.symm i).1 (pair.symm i).2 := all i i.isLt
      simpa only [Equiv.symm_apply_apply] using read (pair (t, o))
    · exact fun all i _ => all (layerAt i) (offsetAt i)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorLoop
