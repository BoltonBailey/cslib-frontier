/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDartScan
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native dense routes for the actual restored level

The scan reads the preceding flat numbered route for external wires and the
fixed port-template row for local wires. It writes one restored route word
per arc, in the ordinary numbered order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeRoute

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep

/-- Addresses of the original route, fixed template and new numbered route. -/
structure Arrays where
  /-- Start of the original route table. -/
  oldRoute : ℕ
  /-- Start of the local port template. -/
  template : ℕ
  /-- Start of the restored route table. -/
  route : ℕ

private abbrev cursor : Fin 17 := 0
private abbrev stop : Fin 17 := 1
private abbrev lanes : Fin 17 := 2
private abbrev portsCount : Fin 17 := 3
private abbrev degree : Fin 17 := 4
private abbrev oldRoute : Fin 17 := 5
private abbrev template : Fin 17 := 6
private abbrev target : Fin 17 := 7
private abbrev external : Fin 17 := 8
private abbrev one : Fin 17 := 9
private abbrev blockSpan : Fin 17 := 10
private abbrev scratch : Fin 17 := 11
private abbrev slotAt : Fin 17 := 12
private abbrev node : Fin 17 := 13
private abbrev suffix : Fin 17 := 14
private abbrev ptr : Fin 17 := 15
private abbrev answer : Fin 17 := 16

private def choose : Code .exact 17 := ram_exact[
  if slotAt = external then [
    ptr ← node * lanes; ptr ← ptr + suffix; ptr ← ptr * portsCount;
    ptr ← oldRoute + ptr; answer ← *ptr; answer ← answer / portsCount;
    suffix ← answer % lanes; answer ← answer / lanes;
    answer ← answer * degree; answer ← answer + external
  ] else [
    scratch ← node % portsCount; ptr ← scratch * degree; ptr ← ptr + slotAt;
    ptr ← template + ptr; answer ← *ptr; scratch ← node / portsCount;
    scratch ← scratch * blockSpan; answer ← scratch + answer
  ]]

private def store : Code .exact 17 := ram_exact[
  answer ← answer * lanes; answer ← answer + suffix;
  ptr ← target + cursor; *ptr ← answer; cursor ← cursor + one]

private def visit : Code .exact 17 :=
  .seq (NativeDartScan.decode cursor lanes degree scratch slotAt node suffix) (.seq choose store)

/-- The same program emits all external, expander and cyclic padding routes. -/
def code : Code .exact 17 := .loop (.lt cursor stop) visit

/-- Public dimensions and the three route-array addresses. -/
@[expose] def initial (T : Arrays) (n p r restored externalSlot : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  ⟨![0, n * 2 ^ p * restored * 2 ^ r, 2 ^ r, 2 ^ p, restored, T.oldRoute,
      T.template, T.route, externalSlot, 1, 2 ^ p * restored, 0, 0, 0, 0, 0, 0], mem⟩

variable {n p r restored pad : ℕ} {D : Type} (L : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)

/-- Read the exact old numbered route and public template and write the exact new numbered route,
preserving all cells outside the output array. -/
theorem exec {w : ℕ} (T : Arrays) (mem : ℕ → ℕ)
    (old : ∀ a g, mem (T.oldRoute + (arcNumber _ _ _ (oldDart a g 0)).val) =
      (arcNumber _ _ _ (L.route (oldDart a g 0))).val)
    (table : ∀ (port : Fin (2 ^ p)) (s : D ⊕ Fin pad),
      mem (T.template + (port.val * restored + (slots (.inr s)).val)) =
        localDestination ports slots port (slots (.inr s)))
    (oldEnd : T.oldRoute + n * 2 ^ p * 2 ^ (p + r) ≤ T.route)
    (templateEnd : T.template + 2 ^ p * restored ≤ T.route)
    (room : Fits w (T.route + n * 2 ^ p * restored * 2 ^ r)) :
    ∃ y, ExecWithin w code (initial T n p r restored (slots (.inl ())).val mem) y
      (23 * (n * 2 ^ p * restored * 2 ^ r) + 2) ∧
      (∀ a, y.mem (T.route + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((L.refresh ports hn nl slots).route a)).val) ∧
      ∀ a, a < T.route ∨ T.route + n * 2 ^ p * restored * 2 ^ r ≤ a → y.mem a = mem a := by
  let d := 2 ^ p
  let h := 2 ^ r
  let ext := (slots (.inl ())).val
  let fresh := L.refresh ports hn nl slots
  let arcs := n * d * restored * h
  let x := initial T n p r restored ext mem
  let ordinal := arcNumber (n * d) restored r
  let value (e : Arc (n * d) restored r) := (ordinal (fresh.route e)).val
  have baseFit := room.of_le (Nat.le_add_right T.route arcs)
  have dPos : 0 < d := Nat.two_pow_pos _
  have hPos : 0 < h := Nat.two_pow_pos _
  have outPos : 0 < restored := Nat.zero_lt_of_lt (slots (.inl ())).isLt
  let stable (k : Fin 17) := 1 ≤ k.val ∧ k.val ≤ 10
  exact NativeDartScan.exec (n := n) (p := p) (r := r) (ticks := 17) slots
    cursor stop lanes degree scratch slotAt node suffix (.seq choose store) value x stable
    ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)
    (Code.preserves_of_preservesAllPred (P := stable) (by decide)) room <| by
    intro v port s g a dart i packed loc ng ix aSlot aNode aSuffix cfg below addrFit stepFit
    have arg (k : Fin 17) (hk : stable k := by decide) := cfg k hk
    have aH : a.regs lanes = h := arg lanes
    have aOut : a.regs degree = restored := arg degree
    have aD : a.regs portsCount = d := arg portsCount
    have aExt : a.regs external = ext := arg external
    have valueLt : value dart < arcs := (ordinal (fresh.route dart)).isLt
    have atValue := room.of_le (valueLt.le.trans (Nat.le_add_left _ T.route))
    have mulFit {u l : ℕ} (eq : u * h + l = value dart) : Fits w u := atValue.of_le
      ((Nat.le_mul_of_pos_right u hPos).trans (eq ▸ Nat.le_add_right ..))
    obtain ⟨b, run, bmem, bNum⟩ : ∃ b, ExecWithin w choose a b 12 ∧ b.mem = a.mem ∧
        b.regs answer * h + b.regs suffix = value dart := by
      cases s with
      | inl u =>
        cases u
        have aSlot' : a.regs slotAt = ext := aSlot
        let firstOld := (packed * h + ng) * d
        let oldDart := RefreshNumbering.oldDart (v, port) g 0
        let raw := (arcNumber _ _ _ (L.route oldDart)).val
        let thin := raw / d
        let result := thin / h * restored + ext
        have firstEq : (arcNumber _ _ _ oldDart).val = firstOld := by
          rw [oldDart_word, Fin.val_zero, Nat.add_zero]
          rfl
        have small :=
          (Nat.add_lt_add_left (arcNumber _ _ _ oldDart).isLt T.oldRoute).trans_le oldEnd
        rw [firstEq] at small
        have addr := baseFit.of_le small.le
        have apart : Fits w (packed * h + ng) :=
          (addr.of_le (Nat.le_add_left ..)).of_le (Nat.le_mul_of_pos_right _ dPos)
        have aOld : a.regs oldRoute = T.oldRoute := arg oldRoute
        have read : a.mem (T.oldRoute + firstOld) = raw := by
          rw [below _ small, ← firstEq]
          exact old _ _
        have exactRoute : result * h + thin % h = value dart :=
          (externalRoute_word L ports hn nl slots (v, port) g 0).symm
        have destLt : raw < n * d * 2 ^ (p + r) := (arcNumber _ _ _ (L.route oldDart)).isLt
        have thinFit : Fits w thin := baseFit.of_le
          ((Nat.div_le_self ..).trans (destLt.le.trans ((Nat.le_add_left ..).trans oldEnd)))
        have numFit := mulFit exactRoute
        wram_exec [choose, aSlot', aExt, aNode, aSuffix, aH, aD, aOut, aOld, firstOld,
          read, addr, apart, thinFit, numFit, hPos, dPos]
        exact ⟨rfl, exactRoute⟩
      | inr s =>
        have different : (slots (.inr s)).val ≠ ext :=
          fun h => Sum.inr_ne_inl (slots.injective (Fin.ext h))
        have small := (Nat.add_lt_add_left
          (Nat.mul_add_lt_mul_of_lt_of_lt port.isLt (slots (.inr s)).isLt) T.template)
        rw [Nat.mul_comm restored port.val] at small
        have read := (below _ (small.trans_le templateEnd)).trans (table port s)
        have addrFit := baseFit.of_le (small.trans_le templateEnd).le
        let off := port.val * restored + loc
        let groupWord := v.val * (d * restored)
        let localDest := localDestination ports slots port (slots (.inr s))
        let result := groupWord + localDest
        change a.mem (T.template + off) = localDest at read
        have portFit : Fits w port.val := addrFit.of_le
          ((Nat.le_mul_of_pos_right _ outPos).trans
            ((Nat.le_add_right ..).trans (Nat.le_add_left ..)))
        have readV := finProdFinEquiv_val_div (v, port)
        have readPort := finProdFinEquiv_val_mod (v, port)
        change packed / d = v.val at readV
        change packed % d = port.val at readPort
        have aTable : a.regs template = T.template := arg template
        have aBlock : a.regs blockSpan = d * restored := arg blockSpan
        have exactRoute : result * h + ng = value dart :=
          (localRoute_word L ports hn nl slots v port g s).symm
        have numFit := mulFit exactRoute
        have vFit : Fits w v.val := numFit.of_le
          ((Nat.le_mul_of_pos_right _ (Nat.mul_pos dPos outPos)).trans (Nat.le_add_right ..))
        wram_exec [choose, aSlot, aExt, aNode, aSuffix, aD, aOut, aTable, aBlock, readV, readPort,
          different, off, groupWord, addrFit, read, numFit, dPos, portFit, vFit]
        exact ⟨rfl, (congrArg (result * h + ·) aSuffix).trans exactRoute⟩
    have keep (k : Fin 17) (hk : k.val ≤ 10 := by decide) : b.regs k = a.regs k :=
      run.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val ≤ 10) (by decide) k hk)
    have curAt : b.regs cursor = i.val := (keep cursor).trans ix
    have hAt : b.regs lanes = h := (keep lanes).trans aH
    have dstAt : b.regs target = T.route := (keep target).trans (arg target)
    have oneAt : b.regs one = 1 := (keep one).trans (arg one)
    obtain ⟨y, writeRun, tick, write⟩ : ∃ y, ExecWithin w store b y 5 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update a.mem (T.route + i.val) (value dart) := by
      wram_exec [store, curAt, hAt, dstAt, oneAt, atValue, bNum, addrFit, stepFit]
      wram_simp [bmem]
    exact ⟨y, run.seq writeRun, tick, write⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeRoute
