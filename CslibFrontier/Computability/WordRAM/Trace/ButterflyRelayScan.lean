/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySlotDirection
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Native scan of the four physical butterfly ports

Two native side computations locate the selected outgoing and incoming bits.
The other outgoing bit must be zero, and a relay must forward the incoming bit.
The launch cursor checks padding while its local bucket supplies the live data.

## Main definitions

* `Layout` specifies the geometry and base addresses for the four buffers.
* `physical` computes the layout at a given cursor and `initial` loads it into registers.
* `code` scans the buffers and accumulates the verdict in register 19.

## Main results

* `physical_exec` computes the port checks in at most 55 steps per scalar slot plus two
  steps, leaving the four buffers and the rest of memory unchanged.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan

open SlotDirection

/-- Scalar geometry and base addresses of the four bit buffers. -/
structure Layout where
  /-- Payload width in bits. -/
  width : ℕ
  /-- Rows per physical bucket. -/
  size : ℕ
  /-- Depth of the row address. -/
  depth : ℕ
  /-- Number of ordinary words before the carry slots. -/
  ordinary : ℕ
  /-- Current cursor. -/
  cursor : ℕ
  /-- Cyclic predecessor cursor. -/
  previous : ℕ
  /-- Low row-address width. -/
  low : ℕ
  /-- Number of bit slots on one port. -/
  slots : ℕ
  /-- Base address of each outgoing bit buffer. -/
  outBase : Bool → ℕ
  /-- Base address of each incoming bit buffer. -/
  incBase : Bool → ℕ

/-- Common runtime arguments and the initial accepting flag. -/
@[expose] def initial (L : Layout) (mem : ℕ → ℕ) : Data 25 :=
  ⟨![0, L.width, L.size, L.depth, L.ordinary, L.cursor, L.low, 0, 0, 0, 0, 0,
    L.previous, 0, L.slots, L.outBase false, L.outBase true, L.incBase false,
    L.incBase true, 1, 1, 0, 0, 0, 0], mem⟩

private def fixed (j : Fin 25) : Prop :=
  (1 ≤ j.val ∧ j.val ≤ 6) ∨ j.val = 12 ∨ (14 ≤ j.val ∧ j.val ≤ 18) ∨ j.val = 20 ∨ j.val = 24

private instance (j : Fin 25) : Decidable (fixed j) := inferInstanceAs (Decidable (_ ∨ _))

private def Ready (L : Layout) (x : Data 25) := ∀ j, fixed j → x.regs j = (initial L x.mem).regs j

private theorem ready_reg {L : Layout} {x : Data 25} (H : Ready L x) (j : Fin 25)
    (hj : fixed j := by decide) : x.regs j = (initial L x.mem).regs j := H j hj

private theorem ready_of_run {L : Layout} {x y : Data 25} {w ticks : ℕ} {c : Code .exact 25}
    (H : Ready L x) (run : ExecWithin w c x y ticks) (frame : ∀ j, fixed j → c.Preserves j) :
    Ready L y := fun j hj => (run.regs_eq (frame j hj)).trans (H j hj)

/-- Register banks of the side computations share the index and geometry. Each
cursor and its returned bit occupy separate registers. -/
private def bank (prev : Bool) : Fin 12 → Fin 25 :=
  ![0, 1, 2, 3, 4, if prev then 12 else 5, 6, 7, 8, 9, 10, if prev then 13 else 11]

/-- Compute the sides for both cursors. -/
private def sides : Code .exact 25 :=
  .seq (SlotDirection.code.rename (bank false)) (SlotDirection.code.rename (bank true))

/-- Port side computed from a runtime cursor and scalar index. -/
private abbrev selected (L : Layout) (prev : Bool) (i : ℕ) :=
  direction L.depth L.low L.size L.width L.ordinary (if prev then L.previous else L.cursor) i

/-- Word bounds for the port addresses and the arithmetic used by the direction tests. -/
private structure Valid (L : Layout) (w : ℕ) : Prop where
  /-- A live scalar slot requires a nonempty bit word. -/
  width : 0 < L.slots → 0 < L.width
  /-- Nonempty bucket. -/
  size : 0 < L.size
  /-- Nonempty row address. -/
  depth : 0 < L.depth
  /-- The terminal slot index fits. -/
  slots : Fits w L.slots
  /-- Both cursor calculations fit. -/
  offset : ∀ prev : Bool, Fits w (L.depth + ((if prev then L.previous else L.cursor) + L.low))
  /-- Both outgoing spans are addressable. -/
  outAddr : ∀ b, Fits w (L.outBase b + L.slots)
  /-- Both incoming spans are addressable. -/
  incAddr : ∀ b, Fits w (L.incBase b + L.slots)

private theorem side_exec {w : ℕ} {L : Layout} (V : Valid L w) (prev : Bool)
    (x : Data 25) (H : Ready L x) (hi : x.regs 0 < L.slots) :
    ∃ y, ExecWithin w (SlotDirection.code.rename (bank prev)) x y 15 ∧
      y.mem = x.mem ∧ y.regs (if prev then 13 else 11) = (selected L prev (x.regs 0)).toNat := by
  have hp : (x.comap (bank prev)).regs 5 = (if prev then L.previous else L.cursor) := by
    cases prev <;> exact ready_reg H _
  obtain ⟨y, he, hm, hs⟩ := SlotDirection.exec (w := w) (i := x.regs 0) (x.comap (bank prev)) rfl
    (ready_reg H 1) (ready_reg H 2) (ready_reg H 3) (ready_reg H 4) hp (ready_reg H 6)
    (V.width (Nat.zero_le _ |>.trans_lt hi)) V.size V.depth
    ((V.slots.of_le hi.le).of_le (Nat.div_le_self _ _)) (V.offset prev)
  have inj : (bank prev).Injective := by cases prev <;> decide
  exact ⟨y.extend (bank prev) x, he.rename inj, hm,
    (congrArg (·.regs 11) (Data.comap_extend inj y x)).trans hs⟩

private theorem sides_exec {w : ℕ} {L : Layout} (V : Valid L w) (x : Data 25)
    (H : Ready L x) (hi : x.regs 0 < L.slots) :
    ∃ y, ExecWithin w sides x y 30 ∧ y.mem = x.mem ∧
      y.regs 11 = (selected L false (x.regs 0)).toNat ∧
      y.regs 13 = (selected L true (x.regs 0)).toNat := by
  obtain ⟨a, ha, ma, ca⟩ := side_exec V false x H hi
  have ar := ready_of_run H ha (by decide)
  have a0 : a.regs 0 = x.regs 0 := ha.regs_eq (by decide)
  obtain ⟨b, hb, mb, cb⟩ := side_exec V true a ar (a0 ▸ hi)
  have b11 : b.regs 11 = a.regs 11 := hb.regs_eq (by decide)
  exact ⟨b, ha.seq hb, mb.trans ma, b11.trans ca, a0 ▸ cb⟩

/-- Select one buffer, add the common bit index and read the addressed word. -/
private def fetch (choice on off dst : Fin 25) : Code .exact 25 :=
  .seq (.branch (.eq choice 24) (.op (.copy dst off)) (.op (.copy dst on))) <|
    .seq (.op (.exactBin .add dst dst 0)) (.op (.load dst dst))

private theorem fetch_exec {w : ℕ} (choice on off dst : Fin 25) (x : Data 25) (b : Bool)
    (hd : dst ≠ 0) (hz : x.regs 24 = 0) (hb : x.regs choice = b.toNat)
    (fit : Fits w (x.regs (if b then on else off) + x.regs 0))
    (word : Fits w (x.mem (x.regs (if b then on else off) + x.regs 0))) :
    let addr := x.regs (if b then on else off) + x.regs 0
    ExecWithin w (fetch choice on off dst) x (x.set dst (x.mem addr)) 5 := by
  intro addr
  cases b <;> apply WP.execWithin <;>
    wram_exec [fetch, hz, hb, hd, Ne.symm hd, fit, word] <;>
    first | exact fit | simp [addr, Data.set, Function.update_idem]

/-- Fetch the selected outgoing bit, the unused outgoing bit, and the selected incoming bit. -/
private def reads : Code .exact 25 :=
  .seq (fetch 11 16 15 21) (.seq (fetch 11 15 16 22) (fetch 13 18 17 23))

private theorem fetch_bit {w i : ℕ} {L : Layout} (V : Valid L w) (choice on off dst : Fin 25)
    (x : Data 25) (h24 : x.regs 24 = 0) (base : Bool → ℕ) (bits : Bool → Bool) (b : Bool)
    (hd : dst ≠ 0 := by decide) (hb : x.regs choice = b.toNat) (h0 : x.regs 0 = i)
    (hn : x.regs on = base true) (hf : x.regs off = base false)
    (hm : ∀ a, x.mem (base a + i) = (bits a).toNat) (ha : ∀ a, Fits w (base a + i)) :
    ExecWithin w (fetch choice on off dst) x (x.set dst (bits b).toNat) 5 := by
  have addr : x.regs (if b then on else off) + x.regs 0 = base b + i := by
    cases b <;> simp [hn, hf, h0]
  have hbit : Fits w (bits b).toNat :=
    (V.offset false).of_le (by
      have := V.depth
      cases bits b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)
  simpa only [addr, hm] using fetch_exec choice on off dst x b hd h24 hb
    (addr ▸ ha b) ((addr ▸ hm b).symm ▸ hbit)

private theorem reads_exec {w i : ℕ} {L : Layout} (V : Valid L w) (x : Data 25)
    (H : Ready L x) (h0 : x.regs 0 = i) (hi : i < L.slots)
    (out inc : Bool → Bool) (ho : ∀ b, x.mem (L.outBase b + i) = (out b).toNat)
    (hin : ∀ b, x.mem (L.incBase b + i) = (inc b).toNat) (c p : Bool)
    (h11 : x.regs 11 = c.toNat) (h13 : x.regs 13 = p.toNat) :
    let y := ((x.set 21 (out c).toNat).set 22 (out (!c)).toNat).set 23 (inc p).toNat
    ExecWithin w reads x y 15 := by
  have ao (b) := (V.outAddr b).of_le (Nat.add_le_add_left hi.le _)
  have ai (b) := (V.incAddr b).of_le (Nat.add_le_add_left hi.le _)
  have ry (k : Fin 25) (hk : k ≠ 21 := by decide) : (x.set 21 (out c).toNat).regs k = x.regs k :=
    Function.update_of_ne hk ..
  have rz (k : Fin 25) (hk : k ≠ 22 := by decide) (hk' : k ≠ 21 := by decide) :
      ((x.set 21 (out c).toNat).set 22 (out (!c)).toNat).regs k = x.regs k :=
    (Function.update_of_ne hk ..).trans (ry k hk')
  exact (fetch_bit V 11 16 15 21 x (ready_reg H 24) L.outBase out c (by decide) h11 h0
      (ready_reg H 16) (ready_reg H 15) ho ao).seq <|
    (fetch_bit V 11 15 16 22 _ ((ry 24).trans (ready_reg H 24)) (fun b => L.outBase (!b))
      (fun b => out (!b)) c (by decide) ((ry 11).trans h11) ((ry 0).trans h0)
      ((ry 15).trans (ready_reg H 15)) ((ry 16).trans (ready_reg H 16))
      (fun b => ho (!b)) (fun b => ao (!b))).seq
    (fetch_bit V 13 18 17 23 _ ((rz 24).trans (ready_reg H 24)) L.incBase inc p (by decide)
      ((rz 13).trans h13) ((rz 0).trans h0) ((rz 18).trans (ready_reg H 18))
      ((rz 17).trans (ready_reg H 17)) hin ai)

/-- Clear the accumulated verdict for an occupied padding slot or a failed relay equality. -/
private def compare : Code .exact 25 :=
  let keep := Code.op (B := Basis.exact) (.copy 19 19)
  let fail := Code.op (B := Basis.exact) (.const 19 0)
  .branch (.eq 22 24)
    (.branch (.eq 5 24) keep (.branch (.eq 21 23) keep fail)) fail

private theorem compare_exec {w k : ℕ} (x : Data 25) (a pad emitted incoming : Bool)
    (h19 : x.regs 19 = a.toNat) (h22 : x.regs 22 = pad.toNat)
    (h21 : x.regs 21 = emitted.toNat) (h23 : x.regs 23 = incoming.toNat)
    (hk : x.regs 5 = k) (hz : x.regs 24 = 0) :
    let ok := !pad && (decide (k = 0) || (emitted == incoming))
    ∃ y, ExecWithin w compare x y 7 ∧ y.mem = x.mem ∧ y.regs 19 = (a && ok).toNat := by
  intro ok
  apply WP.exists_execWithin
  cases pad <;> by_cases hk' : k = 0 <;> by_cases h : emitted = incoming
  all_goals
    wram_exec [compare, h22, h21, h23, hk, hz, hk', Bool.toNat_inj, h, h19, fits_zero w]
    cases emitted <;> cases incoming <;> simp_all [ok]

/-- A single loop iteration computes both sides, checks the ports and advances the index. -/
private def body : Code .exact 25 :=
  .seq sides <| .seq reads <| .seq compare (.op (.exactBin .add 0 0 20))

/-- The complete native scan from an initialized public geometry and four private bit buffers. -/
def code : Code .exact 25 := .loop (.lt 0 14) body

private def allBefore (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => allBefore f i && f i

private theorem allBefore_iff (f : ℕ → Bool) (n : ℕ) :
    allBefore f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBefore]
  | succ n ih =>
    rw [allBefore, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

/-- Slot predicate for arrays supplied at their physical scalar addresses. -/
private def slot (L : Layout) (out inc : Bool → ℕ → Bool) (i : ℕ) : Bool :=
  acceptsBit (decide (L.cursor = 0)) (selected L false i) (selected L true i)
    (fun b => out b i) (fun b => inc b i)

private theorem step {L : Layout} {w : ℕ} (V : Valid L w) (x : Data 25) (H : Ready L x)
    (i : ℕ) (h0 : x.regs 0 = i) (hi : i < L.slots) (a : Bool) (hv : x.regs 19 = a.toNat)
    (out inc : Bool → ℕ → Bool) (ho : ∀ b, x.mem (L.outBase b + i) = (out b i).toNat)
    (hn : ∀ b, x.mem (L.incBase b + i) = (inc b i).toNat) :
    ∃ y, ExecWithin w body x y 53 ∧ Ready L y ∧ y.mem = x.mem ∧
      y.regs 19 = (a && slot L out inc i).toNat ∧ y.regs 0 = i + 1 := by
  apply WP.exists_execWithin
  unfold body
  wram_call (sides_exec V x H (h0 ▸ hi)) with s ⟨sm, sc, sp⟩
  rw [h0] at sc sp
  let c := selected L false i
  let p := selected L true i
  have sH := ready_of_run H ‹ExecWithin w sides x s 30› (by decide)
  let r := ((s.set 21 (out c i).toNat).set 22 (out (!c) i).toNat).set 23 (inc p i).toNat
  have hr : ExecWithin w reads s r 15 :=
    reads_exec V s sH (by regs_frame) hi (fun b => out b i) (fun b => inc b i)
      (by simpa only [sm] using ho) (by simpa only [sm] using hn) c p sc sp
  wram_call hr
  have hc := compare_exec (w := w) (k := L.cursor) r a (out (!c) i) (out c i) (inc p i)
    (by simp [r, (‹ExecWithin w sides x s 30›.regs_eq (by decide)).trans hv])
    (by simp [r]) (by simp [r]) (by simp [r])
    (by simp [r, show s.regs 5 = L.cursor from ready_reg sH 5])
    (by simp [r, show s.regs 24 = 0 from ready_reg sH 24])
  wram_call hc with z ⟨zm, zv⟩
  wram_exec * [V.slots.of_le hi, show x.regs 20 = 1 from ready_reg H 20]
  refine ⟨fun j hj => by
      have hne : j ≠ 0 := fun e => (by decide : ¬ fixed 0) (e ▸ hj)
      wram_simp [hne, ready_of_run (ready_of_run sH hr (by decide))
        ‹ExecWithin w compare r z 7› (by decide) j hj],
    zm.trans sm, by wram_simp [slot, acceptsBit, c, p, zv], by wram_simp⟩

/-- The native loop returns one exactly when every scalar slot check holds. The bound
includes the loop decisions and all three loads per slot, from arbitrary exterior memory. -/
private theorem exec {w : ℕ} (L : Layout) (V : Valid L w) (mem : ℕ → ℕ) (out inc : Bool → ℕ → Bool)
    (ho : ∀ b i, i < L.slots → mem (L.outBase b + i) = (out b i).toNat)
    (hn : ∀ b i, i < L.slots → mem (L.incBase b + i) = (inc b i).toNat) :
    ∃ y, ExecWithin w code (initial L mem) y (55 * L.slots + 2) ∧ y.mem = mem ∧
      y.regs 19 ≤ 1 ∧ (y.regs 19 = 1 ↔ ∀ i < L.slots, slot L out inc i = true) := by
  let f := slot L out inc
  let P := fun i (y : Data 25) => Ready L y ∧ y.mem = mem ∧ y.regs 19 = (allBefore f i).toNat
  obtain ⟨y, run, ⟨_, ym, yv⟩, _⟩ := ExecWithin.loop_count (N := L.slots) (T := 53)
    (index := 0) (limit := 14) (body := body) (x := initial L mem) P
    (fun _ hy => ready_reg hy.1 14)
    (fun z ⟨zr, zm, zv⟩ hlt => by
      obtain ⟨u, hu, ur, um, uv, ui⟩ := step V z zr (z.regs 0) rfl hlt _ zv out inc
        (fun b => zm ▸ ho b _ hlt) (fun b => zm ▸ hn b _ hlt)
      exact ⟨u, hu, ⟨ur, um.trans zm, uv⟩, ui⟩)
    (Nat.zero_le _) ⟨fun _ _ => rfl, rfl, rfl⟩
  refine ⟨y, run.mono (by change (L.slots - 0) * (53 + 2) + 2 ≤ _; omega), ym,
    yv ▸ Bool.toNat_le _, ?_⟩
  rw [yv, ← allBefore_iff]
  cases allBefore f L.slots <;> decide

open Layers Neighbors

/-- Physical layout with the two outgoing buffers followed by the two incoming buffers. -/
@[expose] def physical {h : ℕ} (k : Fin h) (low width base : ℕ) : Layout :=
  let n := (cells h low + h) * width
  { width, size := 2 ^ low, depth := h + low, ordinary := cells h low, cursor := k.val,
    previous := ((finRotate _).symm k).val, low, slots := n,
    outBase := fun b => base + b.toNat * n, incBase := fun b => base + (2 + b.toNat) * n }

private theorem physical_valid {h low width base w : ℕ} (k : Fin h)
    (room : Fits w (base + 4 * ((cells h low + h) * width) + 2 * (h + low))) :
    Valid (physical k low width base) w := by
  have := k.isLt
  have := ((finRotate _).symm k).isLt
  exact ⟨fun ht => Nat.pos_of_ne_zero (fun e : width = 0 => by simp [physical, e] at ht),
    Nat.two_pow_pos low, by dsimp [physical]; omega,
    room.of_le (by dsimp [physical]; omega),
    fun b => room.of_le (by cases b <;> dsimp [physical] <;> omega),
    fun b => room.of_le (by cases b <;> dsimp [physical] <;> omega),
    fun b => room.of_le (by cases b <;> dsimp [physical] <;> omega)⟩

/-- One native program decides the full padding-and-relay predicate appearing in the physical
butterfly tensor. It reads the four port images in scalar order and preserves all memory. -/
theorem physical_exec {w h low side width base : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (v : Position h) (mem : ℕ → ℕ)
    (out inc : Bool → Neighbors.Slot h low (side + width) ((h + low) * (h + low)) → Bool) :
    let L := physical v.1 low (side + width) base
    let p := Stationary.schedule side (Batcher.schedule key h low)
    Fits w (base + 4 * L.slots + 2 * (h + low)) →
      (∀ b s, mem (L.outBase b + ordinal s) = (out b s).toNat) →
      (∀ b s, mem (L.incBase b + ordinal s) = (inc b s).toNat) →
      ∃ y, ExecWithin w code (initial L mem) y (55 * L.slots + 2) ∧ y.mem = mem ∧ y.regs 19 ≤ 1 ∧
        (y.regs 19 = 1 ↔ Butterfly.checks (mask p) (fun _ _ => true) v out inc) := by
  intro L p room ho hn
  obtain ⟨f, hf, _, onto⟩ := ordinal_bijective h low (side + width)
  have atIndex (i : ℕ) (hi : i < L.slots) :
      ∃ s : Neighbors.Slot h low (side + width) ((h + low) * (h + low)), ordinal s = i := by
    obtain ⟨s, he⟩ := onto ⟨i, hi⟩
    exact ⟨s, (hf s).symm.trans (congrArg Fin.val he)⟩
  let readOut := fun b i => decide (mem (L.outBase b + i) = 1)
  let readIn := fun b i => decide (mem (L.incBase b + i) = 1)
  have eo (b s) : readOut b (ordinal s) = out b s := by
    cases hb : out b s <;> simp [readOut, ho, hb]
  have ei (b s) : readIn b (ordinal s) = inc b s := by
    cases hb : inc b s <;> simp [readIn, hn, hb]
  obtain ⟨y, run, frame, bit, verdict⟩ := exec L (physical_valid v.1 room) mem readOut readIn
    (fun b i hi => by obtain ⟨s, rfl⟩ := atIndex i hi; rw [eo, ho])
    (fun b i hi => by obtain ⟨s, rfl⟩ := atIndex i hi; rw [ei, hn])
  refine ⟨y, run, frame, bit, verdict.trans ((Iff.intro ?_ ?_).trans
    (SlotDirection.checks_iff key v out inc).symm)⟩
  · intro H s
    simpa [slot, selected, physical, L, eo, ei] using H (ordinal s) ((hf s) ▸ (f s).isLt)
  · intro H i hi
    obtain ⟨s, rfl⟩ := atIndex i hi
    simpa [slot, selected, physical, L, eo, ei] using H s

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan
