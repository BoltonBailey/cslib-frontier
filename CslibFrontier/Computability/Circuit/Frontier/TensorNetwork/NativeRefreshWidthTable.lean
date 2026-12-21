/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDartScan
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RestoredWidths
import CslibFrontier.Computability.WordRAM.ArraySum
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Emit all dense widths of the actual restored term

The external widths sum the old consecutive segments. For an internal arc,
a fixed public port-template word addresses its raw selected payload. The
selected region supplies its copy count and header width. Padding writes zero.

`NativeDartScan.exec` supplies the common decoder and traversal for this pass and the route
pass. `NativeDartScan.readBundle` and `NativeDartScan.readTemplate` justify their shared inputs.

## Main results

* `payloadTag_le` bounds each one-based index into the payload table.
* `exec` writes the width of every restored arc and preserves memory outside the output.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep

namespace NativeWidths

/-- Width inputs and one fresh dense output array for the restored term. -/
structure Arrays where
  /-- Original arc widths in numbered order. -/
  oldWidth : ℕ
  /-- Public table of one-based payload tags. -/
  template : ℕ
  /-- Copy count and header width for each region. -/
  header : ℕ
  /-- Raw internal widths, grouped by region. -/
  payload : ℕ
  /-- Start of the fresh output array. -/
  width : ℕ

variable {n p r restored pad edges : ℕ} {D : Type}

private abbrev cursor : Fin 28 := 0
private abbrev stop : Fin 28 := 1
private abbrev lanes : Fin 28 := 2
private abbrev portsCount : Fin 28 := 3
private abbrev degree : Fin 28 := 4
private abbrev oldWidth : Fin 28 := 5
private abbrev template : Fin 28 := 6
private abbrev headers : Fin 28 := 7
private abbrev payload : Fin 28 := 8
private abbrev target : Fin 28 := 9
private abbrev external : Fin 28 := 10
private abbrev localSpan : Fin 28 := 11
private abbrev one : Fin 28 := 12
private abbrev zero : Fin 28 := 13
private abbrev scratch : Fin 28 := 14
private abbrev slotAt : Fin 28 := 15
private abbrev node : Fin 28 := 16
private abbrev suffix : Fin 28 := 17
private abbrev ptr : Fin 28 := 18
private abbrev index : Fin 28 := 19
private abbrev header : Fin 28 := 20
private abbrev tag : Fin 28 := 21
private abbrev result : Fin 28 := 22
private abbrev sumBank : Fin 5 → Fin 28 := Fin.natAdd 23
private abbrev sumStart : Fin 28 := sumBank ArraySum.ptr
private abbrev sumEnd : Fin 28 := sumBank ArraySum.stop
private abbrev sumOne : Fin 28 := sumBank ArraySum.one
private abbrev sumValue : Fin 28 := sumBank ArraySum.result

private def prepareSum : Code .exact 28 := ram_exact[
  sumStart ← node * lanes; sumStart ← sumStart + suffix; sumStart ← sumStart * portsCount;
  sumStart ← oldWidth + sumStart; sumEnd ← sumStart + portsCount; sumOne ← one; sumValue ← zero]

private def externalWidth : Code .exact 28 := .seq prepareSum
  (.seq (ArraySum.code.rename sumBank) (.op (.copy result sumValue)))

private def lookupTag : Code .exact 28 := ram_exact[
  ptr ← node % portsCount; ptr ← ptr * degree; ptr ← ptr + slotAt; ptr ← template + ptr;
  tag ← *ptr]

private def internalWidth : Code .exact 28 := ram_exact[
  index ← node / portsCount; index ← index * lanes; index ← index + suffix;
  ptr ← index + index; ptr ← headers + ptr; header ← *ptr; ptr ← ptr + one; ptr ← *ptr;
  header ← header * ptr; ptr ← index * localSpan; tag ← tag - one; ptr ← ptr + tag;
  ptr ← payload + ptr; result ← *ptr; result ← header + result]

private def localWidth : Code .exact 28 := .seq lookupTag
  (.branch (.eq tag zero) (.op (.copy result zero)) internalWidth)

private def computeWidth : Code .exact 28 := .branch (.eq slotAt external) externalWidth localWidth

private def store : Code .exact 28 := ram_exact[
  ptr ← target + cursor; *ptr ← result; cursor ← cursor + one]

private def visit : Code .exact 28 :=
  .seq (NativeDartScan.decode cursor lanes degree scratch slotAt node suffix)
    (.seq computeWidth store)

/-- One program computes all restored width words in dense numbered order. -/
def code : Code .exact 28 := .loop (.lt cursor stop) visit

/-- The initial registers contain only public table addresses and dimensions. -/
@[expose] def initial (T : Arrays) (n p r restored edges externalSlot : ℕ) (mem : ℕ → ℕ) :
    Data 28 :=
  ⟨![0, n * 2 ^ p * restored * 2 ^ r, 2 ^ r, 2 ^ p, restored, T.oldWidth,
      T.template, T.header, T.payload, T.width, externalSlot, 2 ^ p * edges, 1, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- The public payload numbering is positive on internal arcs and zero elsewhere. -/
def payloadTag (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges)
    (port : Fin (2 ^ p)) (slot : Fin restored) : ℕ :=
  match slots.symm slot with
  | .inl _ | .inr (.inr _) => 0
  | .inr (.inl edge) => port.val * edges + (edgeNumbers edge).val + 1

private theorem row_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n := by
  simpa only [Nat.mul_comm n] using Nat.mul_add_lt_mul_of_lt_of_lt ha hb

/-- The one-based payload key fits in the number of entries per region. -/
theorem payloadTag_le (slots : Slot D pad ≃ Fin restored) (edgeNumbers : D ≃ Fin edges)
    (port : Fin (2 ^ p)) (slot : Fin restored) :
    payloadTag slots edgeNumbers port slot ≤ 2 ^ p * edges := by
  unfold payloadTag
  split
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · next edge _ => exact row_lt port.isLt (edgeNumbers edge).isLt

/-- Selected header and raw internal payload fields of the actual term. -/
structure Selected {K : Type} {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
    {ports : RotationMap (Fin (2 ^ p)) D} (term : (plan L N).PortTerm (G := ports) (K := K))
    (edgeNumbers : D ≃ Fin edges) (T : Arrays) (mem : ℕ → ℕ) : Prop where
  /-- The first header word is the selected copy count. -/
  copies (v : Fin n) (g : BitString r) :
    mem (T.header + 2 * (v.val * 2 ^ r + (equivFin r g).val)) = (term.template (v, g)).copies
  /-- The second header word is the selected header width. -/
  headerWidth (v : Fin n) (g : BitString r) :
    mem (T.header + 2 * (v.val * 2 ^ r + (equivFin r g).val) + 1) =
      (term.template (v, g)).headerWidth
  /-- Raw widths follow the specified edge numbering. -/
  payload (v : Fin n) (g : BitString r) (port : Fin (2 ^ p)) (edge : D) :
    mem (T.payload + ((v.val * 2 ^ r + (equivFin r g).val) * (2 ^ p * edges) +
      (port.val * edges + (edgeNumbers edge).val))) = (term.template (v, g)).payload (port, edge)

/-- All width data is installed before the fresh numbered output. -/
structure Below (T : Arrays) (n p r restored edges : ℕ) : Prop where
  /-- The old arc widths precede the output. -/
  oldWidth : T.oldWidth + n * 2 ^ p * 2 ^ (p + r) ≤ T.width
  /-- The slot tags precede the output. -/
  template : T.template + 2 ^ p * restored ≤ T.width
  /-- Each region has two header words before the output. -/
  header : T.header + 2 * (n * 2 ^ r) ≤ T.width
  /-- The region payload arrays precede the output. -/
  payload : T.payload + (n * 2 ^ r) * (2 ^ p * edges) ≤ T.width

-- Two original vertices, two ports, and one internal slot per port.
private example : Below ⟨0, 8, 12, 16, 20⟩ 2 1 0 2 1 :=
  ⟨by decide, by decide, by decide, by decide⟩

variable {K : Type} [CommSemiring K] (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
  (term : (plan L N).PortTerm (G := ports) (K := K))

/-- The refresh scan takes at most `5 * 2 ^ p + 33` steps per dart plus two steps.
It writes the selected widths and preserves memory outside the destination. -/
theorem exec {w : ℕ} (edgeNumbers : D ≃ Fin edges) (T : Arrays) (mem : ℕ → ℕ)
    (old : ∀ a, mem (T.oldWidth + (arcNumber _ _ _ a).val) = N.width a)
    (table : ∀ (port : Fin (2 ^ p)) (s : D ⊕ Fin pad),
      mem (T.template + (port.val * restored + (slots (.inr s)).val)) =
        payloadTag slots edgeNumbers port (slots (.inr s)))
    (selected : Selected term edgeNumbers T mem) (before : Below T n p r restored edges)
    (room : Fits w (T.width + n * 2 ^ p * restored * 2 ^ r))
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    ∃ y, ExecWithin w code (initial T n p r restored edges (slots (.inl ())).val mem) y
      ((5 * 2 ^ p + 33) * (n * 2 ^ p * restored * 2 ^ r) + 2) ∧
      (∀ a, y.mem (T.width + (arcNumber _ _ _ a).val) =
        (termNetwork L N hn nl slots term).width a) ∧
      ∀ a, a < T.width ∨ T.width + n * 2 ^ p * restored * 2 ^ r ≤ a → y.mem a = mem a := by
  let d := 2 ^ p
  let h := 2 ^ r
  let ext := (slots (.inl ())).val
  let value := (termNetwork L N hn nl slots term).width
  have baseFit := room.of_le (Nat.le_add_right T.width (n * d * restored * h))
  let stable (k : Fin 28) := 1 ≤ k.val ∧ k.val ≤ 13
  exact NativeDartScan.exec (n := n) (p := p) (r := r) (ticks := 5 * d + 27) slots
    cursor stop lanes degree scratch slotAt node suffix (.seq computeWidth store) value
    (initial T n p r restored edges ext mem) stable ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)
    (Code.preserves_of_preservesAllPred (P := stable) (by decide)) room <| by
    intro v port s g a dart i packed loc ng ix aSlot aNode aSuffix cfg below addrFit stepFit
    have arg (k : Fin 28) (hk : stable k := by decide) := cfg k hk
    have ⟨aH, aOut, aD, aExt, aOne, aZero⟩ : a.regs lanes = h ∧ a.regs degree = restored ∧
        a.regs portsCount = d ∧ a.regs external = ext ∧ a.regs one = 1 ∧ a.regs zero = 0 :=
      ⟨arg lanes, arg degree, arg portsCount, arg external, arg one, arg zero⟩
    obtain ⟨b, comp, bmem, rightWidth⟩ : ∃ b, ExecWithin w computeWidth a b (5 * d + 24) ∧
        b.mem = a.mem ∧ b.regs result = value dart := by
      rcases s with ⟨⟩ | s
      · let addr := T.oldWidth + positionWord (v, port) g * d
        obtain ⟨mulFits, bundleFits, firstFit, bundleAddrFit, sumRoom, read⟩ :=
          NativeDartScan.readBundle (v, port) g baseFit before.oldWidth below
        have oldAt : a.regs oldWidth = T.oldWidth := arg oldWidth
        obtain ⟨q, prep, qMem, qStart, qEnd, qOne, qZero⟩ :
            ∃ q, ExecWithin w prepareSum a q 7 ∧ q.mem = a.mem ∧ q.regs sumStart = addr ∧
              q.regs sumEnd = addr + d ∧ q.regs sumOne = 1 ∧ q.regs sumValue = 0 := by
          wram_exec (disch := assumption) [prepareSum, aNode, aSuffix, aH, aD, aOne, aZero, oldAt]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have sumEq : (∑ k : Fin d, q.mem (addr + k.val)) = value dart := by
          rw [qMem]
          exact (Finset.sum_congr rfl fun k _ => (read k).trans (old _)).trans
            (restoredWidth_external L ports hn nl slots N term (v, port) g).symm
        obtain ⟨u, sum, ⟨uMem, resultAt⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 5 23)
          (ArraySum.exec (q.comap sumBank) qStart qEnd qOne qZero sumRoom
            (sumEq.symm ▸ wordFit dart))
        have positive : (Cond.eq slotAt external).Holds a := aSlot.trans aExt.symm
        refine ⟨_, (ExecWithin.branch_pos positive
          (prep.seq (sum.seq (ExecWithin.copy (B := .exact) (w := w) (x := u))))).mono (by omega),
          uMem.trans qMem, resultAt.trans sumEq⟩
      · obtain ⟨ne, portFit, mulPort, offFit, tmplFit, readyTag⟩ :=
          NativeDartScan.readTemplate slots port s baseFit before.template below (table port s)
        have readV : packed / d = v.val := finProdFinEquiv_val_div (v, port)
        have readPort : packed % d = port.val := finProdFinEquiv_val_mod (v, port)
        have aTable : a.regs template = T.template := arg template
        cases s with
        | inr padding =>
          simp only [payloadTag, Equiv.symm_apply_apply] at readyTag
          have valueZero := restoredWidth_padding L ports hn nl slots N term v port g padding
          wram_exec [computeWidth, aExt, ne, localWidth, lookupTag, aSlot, aNode, aD, aOut,
            aZero, aTable,
            readPort, readyTag, valueZero]
          exact ⟨rfl, valueZero.symm⟩
        | inl edge =>
          let key := port.val * edges + (edgeNumbers edge).val
          let region := v.val * h + ng
          let t := term.template (v, g)
          have rawAt : a.mem (T.template + (port.val * restored + loc)) = key + 1 := by
            simpa only [payloadTag, Equiv.symm_apply_apply, key] using readyTag
          have regionLt : region < n * h := row_lt v.isLt (equivFin r g).isLt
          have keyLt : key < d * edges := row_lt port.isLt (edgeNumbers edge).isLt
          have payloadLt := (Nat.add_lt_add_left (row_lt regionLt keyLt) T.payload).trans_le
            before.payload
          have headerLt : T.header + (region + region) + 1 < T.width := by
            have : T.header + 2 * (n * h) ≤ T.width := before.header
            omega
          have rawFit := baseFit.of_le payloadLt.le
          have headNext := baseFit.of_le headerLt.le
          have ⟨aHeader, aPayload, aSpan⟩ : a.regs headers = T.header ∧ a.regs payload = T.payload ∧
              a.regs localSpan = d * edges := ⟨arg headers, arg payload, arg localSpan⟩
          have copyRead : a.mem (T.header + (region + region)) = t.copies :=
            (below _ (Nat.lt_of_succ_lt headerLt)).trans
              (by simpa only [Nat.two_mul] using! selected.copies v g)
          have headerRead : a.mem (T.header + (region + region) + 1) = t.headerWidth :=
            (below _ headerLt).trans
              (by simpa only [Nat.two_mul] using! selected.headerWidth v g)
          have payloadRead := (below _ payloadLt).trans (selected.payload v g port edge)
          have valueEq := restoredWidth_internal L ports hn nl slots N term v port g edge
          have finalFits : Fits w (t.copies * t.headerWidth + t.payload (port, edge)) :=
            valueEq ▸ wordFit dart
          wram_exec [computeWidth, aExt, ne, localWidth, lookupTag, internalWidth, aSlot, aNode,
            aSuffix, aD, aOut,
            aZero, aOne, aTable, aH, aHeader, aPayload, aSpan, readPort, readV, rawAt,
            Nat.succ_ne_zero key, region, key, (Nat.two_pow_pos p).ne', copyRead, headerRead,
            payloadRead, valueEq]
          exact ⟨rfl, valueEq.symm⟩
    have keep (k : Fin 28) (hk : k.val ≤ 13 := by decide) : b.regs k = a.regs k :=
      comp.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val ≤ 13) (by decide) k hk)
    obtain ⟨y, run, tick, write⟩ : ∃ y, ExecWithin w store b y 3 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update a.mem (T.width + i.val) (value dart) := by
      wram_exec [store, (keep cursor).trans ix,
        (show b.regs target = T.width from (keep target).trans (arg target)),
        (keep one).trans aOne, rightWidth, addrFit, stepFit]
      wram_simp [bmem]
    exact ⟨y, comp.seq run, tick, write⟩

end NativeWidths

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
