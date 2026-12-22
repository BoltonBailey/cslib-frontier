/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRoleOwners
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.Fits

/-!
# Reading a physical motif's role address directly from the graph and descriptor

One program reads the original CD arc number, follows its numbered route and tests its source
color. It selects the old vertex and layout for the requested role and runs the native owner
query on those live words. Neither endpoint's placement is supplied.
The theorem `exec` specifies `code` on a `roleWord` and identifies the `result` register.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeRoleAddress

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

/-- Role encoding used in the endpoint query. -/
@[expose] def roleWord : Site → ℕ
  | .merged => 0
  | .opposite => 1
  | .remote => 2

private abbrev bank : Fin 18 → Fin 33 := Fin.castAdd 15
private abbrev source : Fin 33 := 0
private abbrev span : Fin 33 := 1
private abbrev colors : Fin 33 := 2
private abbrev targets : Fin 33 := 4
private abbrev shifts : Fin 33 := 5
private abbrev first : Fin 33 := 6
private abbrev two : Fin 33 := 11
private abbrev degree : Fin 33 := 13
private abbrev descriptor : Fin 33 := 18
private abbrev role : Fin 33 := 19
private abbrev wire : Fin 33 := 20
private abbrev arc : Fin 33 := 21
private abbrev lane : Fin 33 := 22
private abbrev vertex : Fin 33 := 23
private abbrev target : Fin 33 := 24
private abbrev shift : Fin 33 := 25
private abbrev color : Fin 33 := 26
private abbrev srcPos : Fin 33 := 27
private abbrev dstPos : Fin 33 := 28
private abbrev thick : Fin 33 := 29
private abbrev one : Fin 33 := 31
private abbrev scratch : Fin 33 := 32

private def fetch : Code .exact 33 :=
  ram_exact[one ← #1; wire ← descriptor + two; wire ← *wire; arc ← wire / span;
    lane ← wire % span; vertex ← arc / degree; scratch ← targets + arc; target ← *scratch;
    scratch ← shifts + arc; shift ← *scratch; scratch ← colors + vertex; color ← *scratch;
    thick ← lane >>> color; thick ← thick % two; srcPos ← vertex * span; srcPos ← srcPos + lane;
    dstPos ← target * span; scratch ← lane ^^^ shift; dstPos ← dstPos + scratch]

private def selectRole : Code .exact 33 :=
  ram_exact[if role = two then [thick ← one - thick] else [thick ← thick];
    if role = one then [first ← one - first] else [first ← first];
    if thick = one then [source ← dstPos] else [source ← srcPos]]

/-- Read one of the three physical role owners from the actual demand descriptor. -/
def code : Code .exact 33 := .seq fetch (.seq selectRole (NativeOwner.lookup.rename bank))

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)

private def number (v : Fin n × BitString r) : Fin (n * 2 ^ r) :=
  finProdFinEquiv (v.1, BitString.equivFin _ v.2)

private theorem fetch_exec {w limit p prior : ℕ} (x : Data 33)
    (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r))
    (atDesc : x.regs descriptor = p)
    (idAt : x.mem (p + 2) = (arcNumber n _ _ (a, b)).val)
    (ready : NativeOwner.QueryReady T j r step.layout prior (x.comap (Fin.castAdd 15)))
    (alloc : T.Allocated n (2 ^ j) limit) (graph : T.Holds step x.mem)
    (fits : Fits w limit) (pFit : Fits w (p + 2)) (all : Fits w (n * 2 ^ shrinkBits j r)) :
    ∃ y, ExecWithin w fetch x y 19 ∧ y.mem = x.mem ∧ y.regs one = 1 ∧
      y.regs srcPos = (number (site (a, b))).val ∧
      y.regs dstPos = (number (site (A.route (a, b)))).val ∧
      y.regs thick = (step.geometry.thick (a, readShrinkLane j r b)).toNat := by
  obtain ⟨v, i⟩ := a
  let d := 2 ^ j
  let S := 2 ^ shrinkBits j r
  let g := (BitString.equivFin _ b).val
  let y := (A.base (v, i)).1
  let mask := (BitString.equivFin _ (A.shift (v, i))).val
  let q := v.val * d + i.val
  let old := (arcNumber n _ _ ((v, i), b)).val
  have gLt : g < S := (BitString.equivFin _ b).isLt
  have sLt : mask < S := (BitString.equivFin _ (A.shift (v, i))).isLt
  obtain ⟨quo, rem, vx, _, arcLt⟩ : old / S = q ∧ old % S = g ∧ q / d = v.val ∧
      q % d = i.val ∧ q < n * d := Tables.arcNumber_coordinates (v, i) b
  have Sle : S ≤ n * S := Nat.le_mul_of_pos_left S v.pos
  have vLe : v.val ≤ q := vx ▸ Nat.div_le_self ..
  have yLe : y.val ≤ n * S := y.isLt.le.trans (Nat.le_mul_of_pos_right n (Nat.two_pow_pos _))
  have colorLe : (step.geometry.color v).val ≤ S :=
    (step.geometry.color v).isLt.le.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold shrinkBits; omega)))
  have sourceWord : (number (site ((v, i), b))).val = v.val * S + g := by
    change g + S * v.val = v.val * S + g
    ac_rfl
  have destWord : (number (site (A.route ((v, i), b)))).val =
      y.val * S + (g ^^^ mask) := by
    change (BitString.equivFin _ (b + A.shift (v, i))).val + S * y.val = _
    rw [BitString.val_equivFin_add]
    ac_rfl
  have sB : v.val * S + g ≤ n * S := sourceWord ▸ (number (site ((v, i), b))).isLt.le
  have dBound : y.val * S + (g ^^^ mask) ≤ n * S :=
    destWord ▸ (number (site (A.route ((v, i), b)))).isLt.le
  have shLe : g >>> (step.geometry.color v).val ≤ g := Nat.shiftRight_le ..
  have modLe : (g >>> (step.geometry.color v).val) % 2 ≤ 2 :=
    (Nat.mod_lt _ (by decide : 0 < 2)).le
  have bitVal : (g >>> (step.geometry.color v).val) % 2 =
      (step.geometry.thick ((v, i), readShrinkLane j r b)).toNat := by
    have h := (bundle_coordinates b (step.geometry.color v)).1
    change _ = ((readShrinkLane j r b).1 (step.geometry.color v)).toNat
    change ((readShrinkLane j r b).1 (step.geometry.color v)) = g.testBit _ at h
    rw [h, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  have xLt : g ^^^ mask < S := Nat.xor_lt_two_pow gLt sLt
  have ⟨hcol, _, htar, hsh⟩ := alloc
  have hvLt := v.isLt
  wram_exec [fetch, atDesc, show x.regs two = 2 from ready 11 (by decide),
    show x.regs span = S from ready 1 (by decide),
    show x.regs degree = d from ready 13 (by decide),
    show x.regs targets = T.targets from ready 4 (by decide),
    show x.regs shifts = T.shifts from ready 5 (by decide),
    show x.regs colors = T.colors from ready 2 (by decide), idAt, quo, rem, vx,
    show x.mem (T.targets + q) = y.val from graph.target v i,
    show x.mem (T.shifts + q) = mask from graph.shift v i,
    show x.mem (T.colors + v.val) = (step.geometry.color v).val from graph.color v,
    S, g, q, d, old, y, mask]
  exact ⟨rfl, rfl, sourceWord.symm, destWord.symm, bitVal⟩

private theorem select_exec {w src dst : ℕ} (x : Data 33) (l t : Bool) (siteLabel : Site)
    (rf : x.regs first = l.toNat) (rt : x.regs thick = t.toNat)
    (rr : x.regs role = roleWord siteLabel) (ro : x.regs one = 1) (r2 : x.regs two = 2)
    (rs : x.regs srcPos = src) (rd : x.regs dstPos = dst) (unit : Fits w 1) :
    ∃ y, ExecWithin w selectRole x y 9 ∧ y.mem = x.mem ∧
      y.regs first = (roleLayout l siteLabel).toNat ∧
      y.regs source = if roleAtTarget t siteLabel then dst else src := by
  cases siteLabel <;> cases l <;> cases t <;> apply WP.exists_execWithin <;>
    wram_exec [selectRole, rf, rt, rr, ro, r2, rs, rd, roleWord, unit] <;>
    exact ⟨rfl, rfl, rfl⟩

/-- Result register for the numbered endpoint position. -/
abbrev result : Fin 33 := 17

/-- All three role positions are computed by a single fixed program from the stored CD ordinal,
the original graph and the selected layout. Thin–thin CD arcs use the original source as C. -/
theorem exec {w limit p prior : ℕ} (x : Data 33) (m : step.geometry.Motif) (siteLabel : Site)
    (atDesc : x.regs 18 = p) (atRole : x.regs 19 = roleWord siteLabel)
    (idAt : x.mem (p + 2) = (arcNumber n _ _ (step.motifArc m)).val)
    (ready : NativeOwner.QueryReady T j r step.layout prior (x.comap (Fin.castAdd 15)))
    (alloc : T.Allocated n (2 ^ j) limit) (graph : T.Holds step x.mem) (fits : Fits w limit)
    (pFit : Fits w (p + 2)) (oldFit : Fits w (n * 2 ^ shrinkBits j r)) :
    ∃ y, ExecWithin w code x y 65 ∧ y.mem = x.mem ∧ y.regs result =
      (compactPosition (step.geometry.roleSite step.layout m siteLabel)).val := by
  let a := step.motifArc m
  have eq : (a.1, readShrinkLane j r a.2) = m.val :=
    step.inputNumbering.edges.apply_symm_apply _
  obtain ⟨z, fetchRun, zm, unit, old, dest, thickAt⟩ :=
    fetch_exec T step x a.1 a.2 atDesc idAt ready alloc graph fits pFit oldFit
  rw [eq] at thickAt
  let rLayout := roleLayout step.layout siteLabel
  let numbered := if roleAtTarget (step.geometry.thick m.val) siteLabel then A.route a else a
  let pos := number (site numbered)
  have static (i : Fin 33) (small : i.val < 18 ∨ i = role) : z.regs i = x.regs i :=
    fetchRun.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun i => i.val < 18 ∨ i = role) (by decide) i small)
  obtain ⟨u, choose, um, layoutAt, positionAt⟩ := select_exec (w := w) z step.layout
    (step.geometry.thick m.val) siteLabel
    ((static first (.inl (by decide))).trans (ready 6 (by decide))) thickAt
    ((static role (.inr rfl)).trans atRole) unit
    ((static two (.inl (by decide))).trans (ready 11 (by decide)))
    old dest (by fits)
  have arg0 : u.regs source = pos.val := by
    rw [positionAt]
    dsimp only [pos, numbered]
    split <;> rfl
  have fresh : NativeOwner.QueryReady T j r rLayout pos.val (u.comap bank) :=
    ready.retarget arg0 layoutAt fun h _ is0 is6 =>
      (choose.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val < 18 ∧ k.val ≠ 0 ∧ k.val ≠ 6) (by decide) (bank h)
        ⟨h.isLt, fun eq => is0 (Fin.ext eq), fun eq => is6 (Fin.ext eq)⟩)).trans
        (static _ (.inl h.isLt))
  have argMem : u.mem = x.mem := um.trans zm
  obtain ⟨y, native, ⟨same, owner⟩, _⟩ := ExecWithin.rename_post (Fin.castAdd_injective 18 15)
    (NativeOwner.lookup_layout_exec T step rLayout (u.comap bank) (site numbered) fresh
      alloc (argMem.symm ▸ graph) fits oldFit)
  exact ⟨y, fetchRun.seq (choose.seq native), same.trans argMem,
    owner.trans (step.roleSite_owner m siteLabel).symm⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeRoleAddress
