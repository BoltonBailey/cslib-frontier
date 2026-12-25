/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRegisterBuilder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshDemandOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshWord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RestoredWidths

/-!
# Compact registers of a refresh

A refresh of a numbered binary level `L` (`RefreshNumbering`) regroups the old darts at each
region `y` into bundles, and the selected refresh term (`BundlePlan.PortTerm`) adds expander arcs
whose widths are a number of copies of a header plus an index word. A compact head computes such
widths with a register program (`Recipe.CompactReg`). This module emits the registers for one
region and one restored arc, reading the widths of the old darts and the refresh words from
registers that are already in the program. It also emits the registers of the hidden word of a
restored port.

The widths that a region `y` reads are the widths of its refresh ties, each the width of an old
dart leaving or entering `y` (`RefreshNumbering.planTieArc`). The number of copies of the region
is the largest tie width divided by `power * res`, plus one: a single `gridCopies` register over
the ties, listed by `tieEnum`. A restored arc of the region is an external bundle, whose width is
the sum of the widths of its old darts; an expander arc, whose width is `power` times the number
of copies plus an index word; or a padding arc, of width `0`.

The hidden word of a restored port `v` lists the old outgoing half-fields at `v`, then the old
incoming ones (`RefreshNumbering.halfPiece`). Its registers hold the hidden width, a zero, and the
offset of each half-field: the sum of the widths before it, after all outgoing widths for an
incoming half-field.

Each emitted register holds the exact value once that value is at most the register cap, and
each emitted instruction is `CompactReg.Bounded` once the registers it reads are.

## Main definitions

* `RefreshNumbering.emitRegionCopies`: emit the number of copies of a region.
* `RefreshNumbering.emitRestoredArcWidth`: emit the width of a restored arc.
* `RefreshNumbering.outHalfArc`, `RefreshNumbering.inHalfArc`: the old arcs of the half-fields of
  a restored port.
* `RefreshNumbering.emitRefreshHidRegs`: emit the hidden width, a zero and the half-field offsets
  of a restored port.

## Main results

* `RefreshNumbering.emitRegionCopies_sound`: the emitted register holds the number of copies.
* `RefreshNumbering.emitRestoredArcWidth_sound`: the emitted register holds the restored width.
* `RefreshNumbering.emitRefreshHidRegs_sound`: the hidden-word registers hold the hidden width,
  zero and the half-field offsets.
* `RefreshNumbering.emitRegionCopies_bounded`, `RefreshNumbering.emitRestoredArcWidth_bounded`,
  `RefreshNumbering.emitRefreshHidRegs_bounded`: the emitted instructions are bounded.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap Turing.MultiTapeTM BundlePlan.NativeRegionAdmission

variable {K : Type} {n p r : ℕ} (L : Level n (2 ^ p) (p + r))

/-- Emit the number of copies of region `y` as one `gridCopies` register over its ties, where
`midReg` gives the register holding the width of each old dart. -/
def emitRegionCopies (res power : ℕ) (y : Fin n × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) : ℕ × List CompactReg :=
  emitReg prog
    (.gridCopies ((tieEnum (2 ^ p)).map fun a => midReg (planTieArc L y a)) (power * res))

/-- **The copy-count register holds the number of copies** of the region, when the registers
`midReg` hold the tie widths and the number of copies is at most the cap `bound`. -/
theorem emitRegionCopies_sound (N : L.Network K) (res power : ℕ) (y : Fin n × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) {bound : ℕ} {input : List Bool}
    {prog : List CompactReg}
    (hmid : ∀ a, RegHolds bound input prog (midReg (planTieArc L y a))
      (N.width (planTieArc L y a)))
    (hbd : WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth y)) res power ≤ bound) :
    RegHolds bound input (emitRegionCopies L res power y midReg prog).2
      (emitRegionCopies L res power y midReg prog).1
      (WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth y)) res power) := by
  have hmax : listMax ((plan L N).blockWidth y) (tieEnum (2 ^ p)) =
      Finset.univ.sup ((plan L N).blockWidth y) :=
    le_antisymm (listMax_le fun a _ => Finset.le_sup (Finset.mem_univ a))
      (Finset.sup_le fun a _ => le_listMax (mem_tieEnum a))
  rw [WireEnergyGrid.copies, ← hmax] at hbd ⊢
  exact RegHolds.emitReg_gridCopies_map
    (fun a _ => (blockWidth_eq_planTieArc L N y a).symm ▸ hmid a) hbd

/-- Appending the copy-count instruction to a bounded program keeps it bounded, when the tie
registers and `res * power` are at most `M` and the number of ties is at most `L'`. -/
theorem emitRegionCopies_bounded (res power : ℕ) (y : Fin n × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) {M L' B : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L' B) (hmid : ∀ a, midReg (planTieArc L y a) ≤ M)
    (hL : (tieEnum (2 ^ p)).length ≤ L') (hM : res * power ≤ M) :
    ∀ g ∈ (emitRegionCopies L res power y midReg prog).2, g.Bounded M L' B :=
  emitReg_bounded hp ⟨by simpa using hL, List.forall_mem_map.mpr fun a _ => hmid a,
    Nat.mul_comm res power ▸ hM⟩

/-- Emit the width of the restored arc `arc` of the refreshed level. An external bundle sums the
registers `midReg` of its old darts; an expander arc emits the copy count of its region and adds
`power` times it to its index word, held in register `refWordReg`; a padding arc emits `0`. -/
def emitRestoredArcWidth {D : Type} {d₀ pad : ℕ} (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ) (prog : List CompactReg) :
    ℕ × List CompactReg :=
  match (output L ports hn nl slots).edges.symm arc with
  | ((y, portIdx), .inl ()) =>
    emitReg prog (.sum (List.ofFn fun k : Fin (2 ^ p) =>
      midReg ((input L).edges.symm ((y, portIdx), k))))
  | ((y, portIdx), .inr (.inl dir)) =>
    let (rCop, p1) := emitRegionCopies L res power y midReg prog
    emitReg p1 (.linear rCop power (refWordReg y portIdx dir))
  | (_, .inr (.inr _)) =>
    emitReg prog (.const 0)

/-- **The restored-width register holds the width of the restored arc** in the network of a
selected refresh term `term` with indexed payload `indexed`. The arc is slot `s` of port
`portIdx` of region `(x, g)`. For an external bundle, the registers `midReg` must hold the widths
of its old darts. For an expander slot in direction `dir`, they must hold the widths of the ties
of the region, and the register `refWordReg (x, g) portIdx dir` must hold the index word. The
width must be at most the cap `bound`. -/
theorem emitRestoredArcWidth_sound {D : Type} [CommSemiring K] [Fintype D] {d₀ pad : ℕ}
    (N : L.Network K) (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    {res power : ℕ} {rate : ℚ} {C : ℕ}
    (term : (plan L N).PortTerm (G := ports) (K := K))
    (indexed : term.IndexedPayload d₀ res power rate C)
    (x : Fin n) (portIdx : Fin (2 ^ p)) (g : BitString r) (s : Slot D pad)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ)
    {bound : ℕ} {inp : List Bool} {prog : List CompactReg}
    (hext : s = .inl () → ∀ k,
      RegHolds bound inp prog (midReg ((input L).edges.symm (((x, g), portIdx), k)))
        (N.width ((input L).edges.symm (((x, g), portIdx), k))))
    (hties : ∀ dir, s = .inr (.inl dir) → ∀ a,
      RegHolds bound inp prog (midReg (planTieArc L (x, g) a)) (N.width (planTieArc L (x, g) a)))
    (href : ∀ dir, s = .inr (.inl dir) →
      RegHolds bound inp prog (refWordReg (x, g) portIdx dir)
        ((indexed.indices (x, g)).val (portIdx, dir)).val)
    (hbd : (termNetwork L N hn nl slots term).width (restoredDart slots (x, portIdx) g s) ≤
      bound) :
    RegHolds bound inp
      (emitRestoredArcWidth L ports hn nl slots res power (restoredDart slots (x, portIdx) g s)
        midReg refWordReg prog).2
      (emitRestoredArcWidth L ports hn nl slots res power (restoredDart slots (x, portIdx) g s)
        midReg refWordReg prog).1
      ((termNetwork L N hn nl slots term).width (restoredDart slots (x, portIdx) g s)) := by
  have harc : (output L ports hn nl slots).edges.symm (restoredDart slots (x, portIdx) g s) =
      (((x, g), portIdx), s) :=
    (output L ports hn nl slots).edges.symm_apply_apply (((x, g), portIdx), s)
  unfold emitRestoredArcWidth
  rw [harc]
  rcases s with ⟨⟩ | dir | _
  · rw [restoredWidth_external] at hbd ⊢
    exact RegHolds.emitReg_sum_ofFn (hext rfl) hbd
  · set c := WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (x, g))) res power
    rw [restoredWidth_internal, ← indexed.copies_eq, ← indexed.header_eq, ← indexed.payload_eq]
      at hbd ⊢
    -- If `power = 0`, the copy register is multiplied by `0`, so its capped value does not
    -- matter. Otherwise the copy count is at most the width, hence at most `bound`.
    obtain ⟨v, hv, hvc⟩ : ∃ v,
        RegHolds bound inp (emitRegionCopies L res power (x, g) midReg prog).2
          (emitRegionCopies L res power (x, g) midReg prog).1 v ∧ v * power = c * power := by
      rcases Nat.eq_zero_or_pos power with h0 | hpos
      · exact ⟨_, ⟨emitReg_lt .., rfl⟩, by simp [h0]⟩
      · exact ⟨c, emitRegionCopies_sound L N res power (x, g) midReg (hties dir rfl)
          ((Nat.le_mul_of_pos_right c hpos).trans ((Nat.le_add_right ..).trans hbd)), rfl⟩
    have h := RegHolds.emitReg_linear hv ((href dir rfl).mono (emitReg_prefix ..)) (by rwa [hvc])
    rwa [hvc] at h
  · rw [restoredWidth_padding]
    exact RegHolds.emitReg_const (Nat.zero_le bound)

/-- Appending the restored-width instructions to a bounded program keeps it bounded, when the
registers named by `midReg` and `refWordReg`, `res * power`, `power` and the length of `prog` are
at most `M`, and `2 ^ p` and the number of ties are at most `L'`. -/
theorem emitRestoredArcWidth_bounded {D : Type} {d₀ pad : ℕ} (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ) (prog : List CompactReg)
    {M L' B : ℕ} (hp : ∀ g ∈ prog, g.Bounded M L' B) (hmid : ∀ a, midReg a ≤ M)
    (href : ∀ y k d, refWordReg y k d ≤ M) (hL : max (2 ^ p) (tieEnum (2 ^ p)).length ≤ L')
    (hM : max prog.length (max (res * power) power) ≤ M) :
    ∀ g ∈ (emitRestoredArcWidth L ports hn nl slots res power arc midReg refWordReg prog).2,
      g.Bounded M L' B := by
  unfold emitRestoredArcWidth
  rcases (output L ports hn nl slots).edges.symm arc with ⟨⟨y, portIdx⟩, ⟨⟩ | dir | _⟩
  · exact emitReg_bounded hp (.sum_ofFn (by omega) fun _ => hmid _)
  · exact emitReg_bounded
      (emitRegionCopies_bounded L res power y midReg prog hp (fun _ => hmid _) (by omega)
        (by omega))
      ⟨by omega, by omega, href y portIdx dir⟩
  · exact emitReg_bounded hp (Nat.zero_le _)

/-! ### Registers of the hidden word -/

section HiddenRegs

variable {D : Type} {d₀ pad : ℕ} (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)

/-- The old arc whose width is the outgoing half-field `outHalfWidth` at slot `k` of the restored
port `v`. -/
def outHalfArc (k : Fin (2 ^ p)) : Arc n (2 ^ p) (p + r) :=
  let here := (output L ports hn nl slots).nodes.symm v
  (input L).edges.symm ((here.1, k), here.2)

/-- The old arc whose width is the incoming half-field `inHalfWidth` at slot `k` of the restored
port `v`. -/
def inHalfArc (k : Fin (2 ^ p)) : Arc n (2 ^ p) (p + r) :=
  let here := (output L ports hn nl slots).nodes.symm v
  let e := (base L).symm (here.1, k)
  (input L).edges.symm (e, (arrival L e).symm here.2)

/-- The registers emitted for the hidden word of a restored port with `2 ^ p` slots, and the
extended program. -/
structure RefreshHidRegs (p : ℕ) where
  /-- The width of the hidden word. -/
  hiddenR : ℕ
  /-- A register holding zero. -/
  zeroR : ℕ
  /-- The offset of each outgoing half-field in the hidden word. -/
  outOff : Fin (2 ^ p) → ℕ
  /-- The offset of each incoming half-field in the hidden word. -/
  inOff : Fin (2 ^ p) → ℕ
  /-- The program after the hidden-word registers. -/
  prog : List CompactReg

/-- The number of registers `emitRefreshHidRegs` appends: the outgoing and incoming sums, the
hidden width, the zero, and the outgoing and incoming offsets. -/
def refreshHidRegCount (p : ℕ) : ℕ :=
  4 + 2 ^ p + 2 ^ p

variable (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg)

/-- Emit the hidden width, a zero register and the half-field offsets of the restored port `v`,
where `midReg` gives the register holding the width of each old arc. It first emits the sum of
the outgoing and the sum of the incoming widths, which later registers read; it does not return
them. -/
def emitRefreshHidRegs : RefreshHidRegs p :=
  let outW := fun k => midReg (outHalfArc L ports hn nl slots v k)
  let inW := fun k => midReg (inHalfArc L ports hn nl slots v k)
  let r1 := emitReg prog (.sum (List.ofFn outW))
  let r2 := emitReg r1.2 (.sum (List.ofFn inW))
  let r3 := emitReg r2.2 (.sum [r1.1, r2.1])
  let r0 := emitReg r3.2 (.const 0)
  let r4 := emitFinRegs (fun k : Fin (2 ^ p) =>
    .sum (List.ofFn fun k' : Fin k.val => outW (Fin.castLE k.isLt.le k'))) r0.2
  let r5 := emitFinRegs (fun k : Fin (2 ^ p) =>
    .sum (r1.1 :: List.ofFn fun k' : Fin k.val => inW (Fin.castLE k.isLt.le k'))) r4.2
  ⟨r3.1, r0.1, r4.1, r5.1, r5.2⟩

/-- `emitRefreshHidRegs` only appends to the program. -/
theorem emitRefreshHidRegs_prefix :
    prog <+: (emitRefreshHidRegs L ports hn nl slots v midReg prog).prog :=
  ((((emitReg_prefix ..).trans (emitReg_prefix ..)).trans (emitReg_prefix ..)).trans
    ((emitReg_prefix ..).trans (emitFinRegs_prefix ..))).trans (emitFinRegs_prefix ..)

/-- `emitRefreshHidRegs` appends `refreshHidRegCount p` registers. -/
theorem emitRefreshHidRegs_length :
    (emitRefreshHidRegs L ports hn nl slots v midReg prog).prog.length =
      prog.length + refreshHidRegCount p := by
  unfold emitRefreshHidRegs refreshHidRegCount
  simp only [emitFinRegs_length, emitReg, List.length_append, List.length_singleton]; ring

/-- Appending the hidden-word instructions to a bounded program keeps it bounded, and the returned
hidden-width, zero and offset registers are at most `M`, when the registers of the half-field arcs
are at most `M`, `2 ^ p ≤ L'`, and the emitted registers, which lie below
`prog.length + refreshHidRegCount p`, are at most `M`. -/
theorem emitRefreshHidRegs_bounded {M L' B : ℕ} (hp : ∀ g ∈ prog, g.Bounded M L' B)
    (hout : ∀ k, midReg (outHalfArc L ports hn nl slots v k) ≤ M)
    (hin : ∀ k, midReg (inHalfArc L ports hn nl slots v k) ≤ M)
    (hL : 2 ^ p ≤ L') (hM : prog.length + refreshHidRegCount p ≤ M + 1) :
    let h := emitRefreshHidRegs L ports hn nl slots v midReg prog
    (∀ g ∈ h.prog, g.Bounded M L' B) ∧
    h.hiddenR ≤ M ∧ h.zeroR ≤ M ∧ (∀ k, h.outOff k ≤ M) ∧ ∀ k, h.inOff k ≤ M := by
  unfold emitRefreshHidRegs
  extract_lets outW inW r1 r2 r3 r0 r4 r5
  have hl5 : r5.2.length ≤ M + 1 :=
    (emitRefreshHidRegs_length L ports hn nl slots v midReg prog).trans_le hM
  have hle {q : List CompactReg} {i : ℕ} (hi : i < q.length) (hq : q <+: r5.2) : i ≤ M :=
    Nat.lt_succ_iff.mp (hi.trans_le (hq.length_le.trans hl5))
  have h45 : r4.2 <+: r5.2 := emitFinRegs_prefix ..
  have h05 : r0.2 <+: r5.2 := (emitFinRegs_prefix ..).trans h45
  have h35 : r3.2 <+: r5.2 := (emitReg_prefix ..).trans h05
  have h25 : r2.2 <+: r5.2 := (emitReg_prefix ..).trans h35
  have h1 : r1.1 ≤ M := hle (emitReg_lt ..) ((emitReg_prefix ..).trans h25)
  have h2 : 2 ≤ L' := hn.trans hL
  refine ⟨emitFinRegs_bounded _ _ (emitFinRegs_bounded _ _ (emitReg_bounded (emitReg_bounded
    (emitReg_bounded (emitReg_bounded hp (.sum_ofFn hL hout)) (.sum_ofFn hL hin))
    (.sum_pair h2 h1 (hle (emitReg_lt ..) h25))) (Nat.zero_le _))
    fun k => .sum_ofFn (k.isLt.le.trans hL) fun _ => hout _)
    fun k => .sum_cons_ofFn (k.isLt.trans_le hL) h1 fun _ => hin _,
    hle (emitReg_lt ..) h35, hle (emitReg_lt ..) h05, fun k => hle (emitFinRegs_lt ..) h45,
    fun k => hle (emitFinRegs_lt ..) (List.prefix_refl _)⟩

end HiddenRegs

/-- **The hidden-word registers hold the hidden width, zero and the half-field offsets** of the
restored port `v`, as laid out by `halfPiece`, when the registers `midReg` hold the widths of the
half-field arcs and the hidden width is at most the cap `bound`. -/
theorem emitRefreshHidRegs_sound {D : Type} {d₀ pad : ℕ} (N : L.Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v)
    (slots : Slot D pad ≃ Fin d₀) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) {bound : ℕ} {inp : List Bool} {prog : List CompactReg}
    (hout : ∀ k, RegHolds bound inp prog (midReg (outHalfArc L ports hn nl slots v k))
      (N.width (outHalfArc L ports hn nl slots v k)))
    (hin : ∀ k, RegHolds bound inp prog (midReg (inHalfArc L ports hn nl slots v k))
      (N.width (inHalfArc L ports hn nl slots v k)))
    (hbd : hiddenWidth L N ports hn nl slots v ≤ bound) :
    let h := emitRefreshHidRegs L ports hn nl slots v midReg prog
    RegHolds bound inp h.prog h.hiddenR (hiddenWidth L N ports hn nl slots v) ∧
    RegHolds bound inp h.prog h.zeroR 0 ∧
    (∀ k, RegHolds bound inp h.prog (h.outOff k)
      (Packing.offset (outHalfWidth L N ports hn nl slots v) id k)) ∧
    ∀ k, RegHolds bound inp h.prog (h.inOff k)
      ((∑ k', outHalfWidth L N ports hn nl slots v k') +
        Packing.offset (inHalfWidth L N ports hn nl slots v) id k) := by
  have hout' (k) : RegHolds bound inp prog (midReg (outHalfArc L ports hn nl slots v k))
      (outHalfWidth L N ports hn nl slots v k) := hout k
  have hin' (k) : RegHolds bound inp prog (midReg (inHalfArc L ports hn nl slots v k))
      (inHalfWidth L N ports hn nl slots v k) := hin k
  have hsum : ∑ k, outHalfWidth L N ports hn nl slots v k +
      ∑ k, inHalfWidth L N ports hn nl slots v k ≤ bound := hbd
  unfold emitRefreshHidRegs
  extract_lets outW inW r1 r2 r3 r0 r4 r5
  have hr1 : RegHolds bound inp r1.2 r1.1 (∑ k, outHalfWidth L N ports hn nl slots v k) :=
    .emitReg_sum_ofFn hout' ((Nat.le_add_right ..).trans hsum)
  have hr2 : RegHolds bound inp r2.2 r2.1 (∑ k, inHalfWidth L N ports hn nl slots v k) :=
    .emitReg_sum_ofFn (fun k => (hin' k).mono (emitReg_prefix ..))
      ((Nat.le_add_left ..).trans hsum)
  have hr3 : RegHolds bound inp r3.2 r3.1 (hiddenWidth L N ports hn nl slots v) :=
    .emitReg_sum_pair (hr1.mono (emitReg_prefix ..)) hr2 hsum
  have h10 : r1.2 <+: r0.2 :=
    ((emitReg_prefix ..).trans (emitReg_prefix ..)).trans (emitReg_prefix ..)
  have h00 : prog <+: r0.2 := (emitReg_prefix ..).trans h10
  have h45 : r4.2 <+: r5.2 := emitFinRegs_prefix ..
  have h05 : r0.2 <+: r5.2 := (emitFinRegs_prefix ..).trans h45
  refine ⟨hr3.mono ((emitReg_prefix ..).trans h05),
    (RegHolds.emitReg_const (Nat.zero_le _)).mono h05,
    fun k => RegHolds.mono h45 ⟨emitFinRegs_lt .., getD_runCompactRegs_offsets outW _
      (fun k' => (hout' k').mono h00) ((Nat.le_add_right ..).trans hsum) k⟩,
    fun k => ⟨emitFinRegs_lt .., getD_runCompactRegs_offsetsFrom r1.1 inW _ id
      (h10.trans (emitFinRegs_prefix ..)) (h00.trans (emitFinRegs_prefix ..)) hr1.1 hr1.2
      hin' hsum k⟩⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
