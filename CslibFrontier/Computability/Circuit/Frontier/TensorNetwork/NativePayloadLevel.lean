/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGridAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGuessTape
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RecordScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Reading a complete shrinking level of guessed payloads

Four-word demand descriptors and eight-word guessed rows are scanned in the same physical order.
The program materializes all announced widths and accumulates the conjunction of the admission
bits. A tape is accepted exactly when it encodes a child of the given guess index.

## Main results

* `exec` bounds the run, characterizes acceptance and identifies every width written.
* `rowFits_of_width_bound` reduces the row budgets to a uniform incoming width bound.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadLevel

open WordRAM SixPartyLayout

private abbrev bank : Fin 37 → Fin 53 := Fin.castAdd 16
private abbrev index : Fin 53 := 37
private abbrev limit : Fin 53 := 38
private abbrev desc : Fin 53 := 39
private abbrev input : Fin 53 := 40
private abbrev output : Fin 53 := 41
private abbrev res : Fin 53 := 42
private abbrev power : Fin 53 := 43
private abbrev table : Fin 53 := 44
private abbrev pos : Fin 53 := 45
private abbrev neg : Fin 53 := 46
private abbrev den : Fin 53 := 47
private abbrev allowance : Fin 53 := 48
private abbrev one : Fin 53 := 49
private abbrev four : Fin 53 := 50
private abbrev eight : Fin 53 := 51
/-- The common acceptance bit of all rows. -/
abbrev result : Fin 53 := 52

private abbrev p : Fin 53 := 0
private abbrev b : Fin 53 := 1
private abbrev n : Fin 53 := 2
private abbrev offset : Fin 53 := 7
private abbrev src : Fin 53 := 13
private abbrev dst : Fin 53 := 14
private abbrev grid : Fin 53 := 22
private abbrev plus : Fin 53 := 27
private abbrev minus : Fin 53 := 28
private abbrev divReg : Fin 53 := 29
private abbrev slack : Fin 53 := 30
private abbrev bit : Fin 53 := 36

private def init : Code .exact 53 :=
  ram_exact[index ← #0; one ← #1; four ← #4; eight ← #8; result ← #1]
private def setup : Code .exact 53 :=
  ram_exact[offset ← index * four; p ← desc + offset; offset ← index * eight; src ← input + offset;
    dst ← output + offset; b ← res; n ← power; grid ← table; plus ← pos; minus ← neg;
    divReg ← den; slack ← allowance]
private def next : Code .exact 53 := ram_exact[result ← result * bit; index ← index + one]
private def visit : Code .exact 53 := .seq setup (.seq (NativeGridAdmission.code.rename bank) next)

/-- One fixed program tests all motif guesses and writes their widths contiguously. -/
def code : Code .exact 53 := .seq init (.loop (.lt index limit) visit)

/-- Word addresses of the three input arrays and the destination tape. -/
structure Tables where
  /-- Four previously computed demand descriptor words per motif. -/
  descriptors : ℕ
  /-- Raw eight-word guesses per motif. -/
  guesses : ℕ
  /-- Public rectangle bounds indexed by the two grid directions. -/
  shapes : ℕ
  /-- Destination for the eight announced widths per motif. -/
  widths : ℕ

/-- The eleven caller arguments of a complete level pass. -/
@[expose] def arguments {K : Type*} (S : ShrinkGrid K) (count : ℕ) (T : Tables) : Fin 11 → ℕ :=
  ![count, T.descriptors, T.guesses, T.widths, S.resolution, S.power, T.shapes,
    S.rate.num.toNat, (-S.rate.num).toNat, S.rate.den, S.allowance]

/-- Position of a caller argument in the shared register file. -/
@[expose] def arg (j : Fin 11) : Fin 53 := ⟨38 + j.val, by omega⟩

/-- Per-row arithmetic budget. It is independent of the guessed words and of acceptance. -/
@[expose] def RowFits {K : Type*} {I : Type} {S : ShrinkGrid K} {count : ℕ}
    (idx : S.GuessIndex count I) (w : ℕ) (i : Fin count) : Prop :=
  let old := idx.demand i
  let u := gridCopies old S.resolution S.power
  let W := u * S.power + u * (S.shape (idx.direction i)).bound
  let D := demandScore old
  Fits w D ∧
    Fits w (31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D) ∧
    Fits w (80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance)

/-- A single incoming width bound covers the arithmetic of every row, including rejections. -/
theorem rowFits_of_width_bound {K : Type*} {I : Type} {S : ShrinkGrid K} {count w R : ℕ}
    (idx : S.GuessIndex count I) (bounded : ∀ i e, idx.demand i e ≤ R) :
    let W := (R + 1) * S.fieldFactor
    let D := 4 * R ^ 2
    Fits w D →
      Fits w (31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D) →
      Fits w (80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance) →
      ∀ i, RowFits idx w i := by
  intro W D score lhs rhs i
  let a := max (idx.demand i .ab) (idx.demand i .cd)
  have ha : a ≤ R := max_le (bounded i .ab) (bounded i .cd)
  let u := gridCopies (idx.demand i) S.resolution S.power
  have hu : u ≤ R + 1 := Nat.add_le_add_right ((Nat.div_le_self a _).trans ha) 1
  have cap : (S.shape (idx.direction i)).bound ≤
      Finset.univ.sup (fun z => (S.shape z).bound) :=
    Finset.le_sup (f := fun z => (S.shape z).bound) (Finset.mem_univ _)
  have full : u * S.power + u * (S.shape (idx.direction i)).bound ≤ W := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul hu (Nat.add_le_add_left cap _)
  have energy : demandScore (idx.demand i) ≤ D := by
    unfold demandScore
    calc
      _ ≤ 3 * R ^ 2 + R ^ 2 := by gcongr <;> apply bounded
      _ = D := by dsimp only [D]; omega
  refine ⟨score.of_le energy, lhs.of_le ?_, rhs.of_le ?_⟩
  · gcongr
  · gcongr

/-- The verdict equals the payload decoder bit and the output tape holds the computed widths. -/
theorem exec {K : Type*} {I : Type} {S : ShrinkGrid K} {count w : ℕ} (idx : S.GuessIndex count I)
    (T : Tables) (x : Data 53) (args : ∀ j, x.regs (arg j) = arguments S count T j)
    (descs : ∀ i : Fin count, let p := T.descriptors + i.val * 4
      x.mem (p + 1) = idx.demand i .ab ∧ x.mem (p + 3) = idx.demand i .cd)
    (gridTable : NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) T.shapes x.mem)
    (powPos : 0 < S.power)
    (descBefore : T.descriptors + count * 4 ≤ T.widths)
    (inBefore : T.guesses + count * 8 ≤ T.widths)
    (gridBefore : T.shapes + (S.resolution + 1) * (S.resolution + 1) ≤ T.widths)
    (room : Fits w (T.widths + count * 8)) (big : Fits w 8)
    (budget : ∀ i, RowFits idx w i) :
    let words (i : Fin count) (j : Fin 8) := x.mem (T.guesses + i.val * 8 + j.val)
    let copies (i : Fin count) := gridCopies (idx.demand i) S.resolution S.power
    ∃ y, ExecWithin w code x y (216 * count + 7) ∧
      y.regs result = ((PayloadCodec.ofIndex idx).read words).isSome.toNat ∧
      (∀ (i : Fin count) (j : Fin 8), let u := copies i
        y.mem (T.widths + i.val * 8 + j.val) = u * S.power +
          if words i j ≤ u * (S.shape (idx.direction i)).bound then words i j else 0) ∧
      ∀ z, z < T.widths ∨ T.widths + count * 8 ≤ z → y.mem z = x.mem z := by
  intro words copies
  let legal (i : Fin count) := LegalPayload S.rate.num.toNat (-S.rate.num).toNat S.rate.den
    S.allowance (copies i) S.power (S.shape (idx.direction i)).bound (idx.demand i) (words i)
  let width (i : Fin count) (j : Fin 8) := copies i * S.power +
    if words i j ≤ copies i * (S.shape (idx.direction i)).bound then words i j else 0
  let cfg (z : Data 53) := (∀ j, z.regs (arg j) = arguments S count T j) ∧
    z.regs one = 1 ∧ z.regs four = 4 ∧ z.regs eight = 8
  have unit := big.of_le (by decide : 1 ≤ 8)
  have argRange : ∀ j, 38 ≤ (arg j).val ∧ (arg j).val < 49 := by decide
  obtain ⟨a, beginRun, r1, r4, r8, zero, yes, am⟩ : ∃ a, ExecWithin w init x a 5 ∧
      a.regs one = 1 ∧ a.regs four = 4 ∧ a.regs eight = 8 ∧ a.regs index = 0 ∧
      a.regs result = 1 ∧ a.mem = x.mem := by
    wram_exec [init, unit, big.of_le (by decide : 4 ≤ 8), big]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ready : cfg a := ⟨fun j => (beginRun.regs_eq (Code.preserves_of_preservesAllPred
    (P := fun r => 38 ≤ r.val ∧ r.val < 49) (by decide) _ (argRange j))).trans (args j),
    r1, r4, r8⟩
  refine (ExecWithin.loop_checkRows (w := w) (ticks := 214) visit index limit result a T.widths
    width legal cfg ready zero yes (fun _ h => h.1 0) ?step).imp ?_
  swap
  · rintro y ⟨loop, _, _, bit, ok, saved, frame⟩
    rw [am] at frame
    refine ⟨(beginRun.seq loop).mono (by omega), ?_, saved, frame⟩
    have decoded := ok.trans (PayloadCodec.ofIndex_read_isSome_iff idx words).symm
    rcases bit with h | h <;> simp [h] at decoded ⊢ <;> simp [decoded]
  rintro i z cur ⟨params, rone, rfour, reight⟩ oldBit frame
  rw [am] at frame
  let start := T.guesses + i.val * 8
  let dst' := T.widths + i.val * 8
  let record := T.descriptors + i.val * 4
  have di : record + 4 ≤ T.widths := by omega
  have si : start + 8 ≤ T.widths := by omega
  have ti : dst' + 8 ≤ T.widths + count * 8 := by omega
  have fit (a : ℕ) (ha : a ≤ T.widths + count * 8) : Fits w a := room.of_le ha
  have install : ∃ s, ExecWithin w setup z s 12 ∧ s.mem = z.mem ∧
      s.regs p = record ∧ s.regs b = S.resolution ∧ s.regs n = S.power ∧
      s.regs src = start ∧ s.regs dst = dst' ∧ s.regs grid = T.shapes ∧
      s.regs plus = S.rate.num.toNat ∧ s.regs minus = (-S.rate.num).toNat ∧
      s.regs divReg = S.rate.den ∧ s.regs slack = S.allowance := by
    have rDesc : z.regs desc = T.descriptors := params 1
    have rIn : z.regs input = T.guesses := params 2
    have rOut : z.regs output = T.widths := params 3
    wram_exec [setup, rfour, reight, rDesc, rIn, rOut, cur, fit]
    exact ⟨rfl, rfl, params 4, params 5, rfl, rfl, params 6, params 7, params 8,
      params 9, params 10⟩
  obtain ⟨s, pre, sm, pc, pb, pn, ps, pd, pt, ppos, pneg, pden, pa⟩ := install
  have kept (k : ℕ) (hk : k < T.widths) : s.mem k = x.mem k :=
    (congrFun sm k).trans (frame k (.inl hk))
  have shape : NativeGridAdmission.Holds S.resolution
      (fun z => (S.shape z).bound) T.shapes s.mem := fun dir =>
    (kept _ ((Nat.add_lt_add_left (List.mul_add_lt_sq (dir .ab).isLt (dir .cd).isLt) _).trans_le
      gridBefore)).trans (gridTable dir)
  have abAt := (kept (record + 1) (by omega)).trans (descs i).1
  have cdAt := (kept (record + 3) (by omega)).trans (descs i).2
  have raw (j : Fin 8) : s.mem (start + j.val) = words i j :=
    kept _ (by omega)
  obtain ⟨df, lf, rf⟩ := budget i
  have row := NativeGridAdmission.exec (idx.demand i) (idx.direction i) (idx.direction_eq i)
    (fun z => (S.shape z).bound) (s.comap bank) pc pb pn abAt cdAt ps pd pt
    ppos pneg pden pa shape
    powPos S.rate.den_pos (fit _ (by omega)) (fit _ (by omega))
    (si.trans (Nat.le_add_right ..)) (room.of_le ti) df lf rf
  obtain ⟨t, run, ⟨pass, thisBit, values, outside⟩, leave⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 37 16) row
  have stable (k : Fin 53) (hk : 37 ≤ k.val) : t.regs k = z.regs k :=
    (leave k fun l eq => (Nat.not_lt_of_ge hk)
      (eq ▸ (show (bank l).val < 37 from l.isLt))).trans
      (pre.regs_eq (Code.preserves_of_writeEnd (by decide) hk))
  have tiReg : t.regs index = i.val := (stable _ (by decide)).trans cur
  have oldResult : t.regs result = z.regs result := stable _ (by decide)
  have unitT := (stable one (by decide)).trans rone
  change t.regs bit = 0 ∨ t.regs bit = 1 at thisBit
  have rowOK : t.regs bit = 1 ↔ legal i := by
    change t.regs bit = 1 ↔ LegalPayload _ _ _ _ _ _ _ _ (fun j => s.mem (start + j.val)) at pass
    simpa only [raw] using pass
  have totalBit : z.regs result * t.regs bit = 0 ∨ z.regs result * t.regs bit = 1 := by
    rcases oldBit with h|h <;> rcases thisBit with hb|hb <;> simp [h, hb]
  have fitsBit : Fits w (z.regs result * t.regs bit) :=
    unit.of_le (by rcases totalBit with h|h <;> omega)
  obtain ⟨y, tail, inc, out, tm⟩ : ∃ y, ExecWithin w next t y 2 ∧
      y.regs index = i.val + 1 ∧ y.regs result = z.regs result * t.regs bit ∧ y.mem = t.mem := by
    wram_exec [next, oldResult, tiReg, unitT, fitsBit, fit]
    exact ⟨rfl, rfl, rfl⟩
  have keep (k : Fin 53) (hk : 38 ≤ k.val ∧ k.val < 52) : y.regs k = z.regs k :=
    (tail.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun r => 38 ≤ r.val ∧ r.val < 52) (by decide) k hk)).trans (stable k (by omega))
  refine ⟨y, pre.seq (run.seq tail), ⟨fun j => (keep (arg j)
    ⟨(argRange j).1, (argRange j).2.trans (by decide)⟩).trans (params j),
    (keep one (by decide)).trans rone, (keep four (by decide)).trans rfour,
    (keep eight (by decide)).trans reight⟩, inc, out.symm ▸ totalBit, ?_, ?_, ?_⟩
  · rw [out, ← rowOK]
    rcases oldBit with h|h <;> simp [h]
  · intro c
    simpa only [tm, Data.comap_mem, raw] using values c
  · intro k hk
    exact (congrFun tm k).trans ((outside k hk).trans (congrFun sm k))

end Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadLevel
