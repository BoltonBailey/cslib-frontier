/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.UpdateSimp

/-!
# A fixed native loop writes the physical checker coordinates of the pairs

The raw input tape contains four endpoint words for the two pairs of each ordered
consumer. For each endpoint the loop computes its packed processor and slot and
stores the two coordinates in a separate consecutive output region.

## Main results

* `code_exec`: the loop takes at most 17 ticks per endpoint plus two ticks to stop.
* `code_records`: the final output keeps the two pairs of each consumer in eight ordered words.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PackedPairOutput

open Jobs.PackedAddress

private abbrev bank : Fin 10 ↪ Fin 15 := Fin.castAddEmb 5

private abbrev source : Fin 15 := 10
private abbrev target : Fin 15 := 11
private abbrev remaining : Fin 15 := 12
private abbrev one : Fin 15 := 13
private abbrev zero : Fin 15 := 14

private def readRaw : Code .exact 15 := .op (.load (bank AddressReg.raw) source)

private def advance (r : Fin 15) : Code .exact 15 := .op (.exactBin .add r r one)

private def writeCoordinates : Code .exact 15 :=
  .seq (.op (.store target (bank AddressReg.processor))) <|
    .seq (advance target) <|
      .seq (.op (.store target (bank AddressReg.slot))) <|
        .seq (advance target) <|
          .seq (advance source) (.op (.exactBin .sub remaining remaining one))

/-- Load one original raw graph endpoint and emit its two physical checker coordinates. -/
private def body : Code .exact 15 :=
  .seq readRaw (.seq (endpointCode.rename bank) writeCoordinates)

/-- A fixed loop outputs the native processor and slot of every endpoint in the raw pair list. -/
def code : Code .exact 15 := .loop (.lt zero remaining) body

private def finish (z : Data 15) : Data 15 :=
  let d := z.regs target
  let u := z.regs source
  let y := ((z.write d (z.regs (bank AddressReg.processor))).set target (d + 1)).write (d + 1)
    (z.regs (bank AddressReg.slot))
  ((y.set target (d + 2)).set source (u + 1)).set remaining (z.regs remaining - 1)

private theorem finish_exec (w : ℕ) (z : Data 15) (hone : z.regs one = 1)
    (ht : Fits w (z.regs target + 2)) (hs : Fits w (z.regs source + 1))
    (hr : Fits w (z.regs remaining)) (hpos : 0 < z.regs remaining) :
    Exec w writeCoordinates z (finish z) 6 := by
  refine WP.Exact.exec ?_
  wram_exec [writeCoordinates, advance, hone, ht, (by fits : Fits w (z.regs target + 1)), hs,
    hr.of_le (Nat.sub_le _ 1), hpos]
  rfl

private theorem outside (r : Fin 15) (hr : 10 ≤ r.val) : ∀ j, bank j ≠ r := by
  intro j h
  have hv : j.val = r.val := congrArg Fin.val h
  omega

private theorem finish_bank (z : Data 15) (r : Fin 10) :
    (finish z).regs (bank r) = z.regs (bank r) := by
  simp only [finish, Data.set_regs, Data.write_regs,
    Function.update_of_ne (outside target (by decide) r),
    Function.update_of_ne (outside source (by decide) r),
    Function.update_of_ne (outside remaining (by decide) r)]

/-- One iteration preserves the packing constants, advances both cursors and writes
the two coordinates in fifteen instructions. -/
private theorem body_exec (w n head : ℕ) (x : Data 15) (hn : 24 ≤ n) (hword : Fits w n)
    (hhead : 2 * (head + 1) ≤ n)
    (hc : x.regs (bank AddressReg.capacity) = n / 24)
    (hh : x.regs (bank AddressReg.header) = head)
    (h₃ : x.regs (bank AddressReg.three) = 3) (h₁₂ : x.regs (bank AddressReg.twelve) = 12)
    (h₉ : x.regs (bank AddressReg.nine) = 9) (hone : x.regs one = 1)
    (ha : Fits w (x.mem (x.regs source))) (hs : Fits w (x.regs source + 1))
    (ht : Fits w (x.regs target + 2)) (hr : Fits w (x.regs remaining))
    (hpos : 0 < x.regs remaining) :
    ∃ y, Exec w body x y 15 ∧
      y.regs source = x.regs source + 1 ∧ y.regs target = x.regs target + 2 ∧
      y.regs remaining = x.regs remaining - 1 ∧
      y.regs (bank AddressReg.capacity) = n / 24 ∧ y.regs (bank AddressReg.header) = head ∧
      y.regs (bank AddressReg.three) = 3 ∧ y.regs (bank AddressReg.twelve) = 12 ∧
      y.regs (bank AddressReg.nine) = 9 ∧ y.regs one = x.regs one ∧
      y.regs zero = x.regs zero ∧
      y.mem = Function.update (Function.update x.mem (x.regs target)
        (endpoint n head (x.mem (x.regs source))).1) (x.regs target + 1)
        (endpoint n head (x.mem (x.regs source))).2 := by
  let a := (x.comap bank).set AddressReg.raw (x.mem (x.regs source))
  let b := x.set (bank AddressReg.raw) (x.mem (x.regs source))
  have hab : b.comap bank = a := Data.comap_set bank.injective _ _ _
  have hh' : a.regs AddressReg.header = head := by wram_simp [a, Data.comap_regs, hh]
  have hraw : a.regs AddressReg.raw = x.mem (x.regs source) := by wram_simp [a]
  obtain ⟨z, hz, hp, hslot, hm⟩ := endpointCode_exec w n a
    (by wram_simp [a, Data.comap_regs, hc]) (by wram_simp [a, Data.comap_regs, h₃])
    (by wram_simp [a, Data.comap_regs, h₁₂]) (by wram_simp [a, Data.comap_regs, h₉])
    hn (hh' ▸ hhead) (hraw ▸ ha) hword
  obtain ⟨pre, he, hbank, hout⟩ :=
    Exec.rename_post bank.injective (Q := fun y => y = z) ⟨z, hab.symm ▸ hz, rfl⟩
  have hframe (r : Fin 15) (hr : 10 ≤ r.val) : pre.regs r = x.regs r :=
    (hout r (outside r hr)).trans (Function.update_of_ne (outside r hr _).symm _ _)
  have hp' (r : Fin 10) : pre.regs (bank r) = z.regs r := congrArg (fun y => y.regs r) hbank
  have hmem : pre.mem = x.mem := (congrArg Data.mem hbank).trans hm
  have keep (r : Fin 10) (hr : 0 < r.val) (hr' : r.val < 6) :
      (finish pre).regs (bank r) = x.regs (bank r) := by
    refine (finish_bank pre r).trans ((hp' r).trans
      ((hz.regs_eq (endpointCode_preserves r hr')).trans ?_))
    rw [Data.set_regs_of_ne (Fin.ne_of_val_ne (Nat.ne_of_gt hr)), Data.comap_regs]
  have ht' := hframe target (by decide)
  have hs' := hframe source (by decide)
  have hr' := hframe remaining (by decide)
  have h₁ := hframe one (by decide)
  have h₀ := hframe zero (by decide)
  refine ⟨finish pre, Exec.load.seq (he.seq (finish_exec w pre (h₁.trans hone)
    (ht' ▸ ht) (hs' ▸ hs) (hr' ▸ hr) (hr' ▸ hpos))),
    by wram_simp [finish, hs'], by wram_simp [finish, ht'], by wram_simp [finish, hr'],
    (keep AddressReg.capacity (by decide) (by decide)).trans hc,
    (keep AddressReg.header (by decide) (by decide)).trans hh,
    (keep AddressReg.three (by decide) (by decide)).trans h₃,
    (keep AddressReg.twelve (by decide) (by decide)).trans h₁₂,
    (keep AddressReg.nine (by decide) (by decide)).trans h₉,
    by wram_simp [finish, h₁], by wram_simp [finish, h₀],
    by wram_simp [finish, hp', ht', hmem, hp, hslot, hraw, hh']⟩

/-- Initialize an ordered endpoint tape and a separate output region for its coordinates. -/
@[expose] def initial (n head src dst count : ℕ) (m : ℕ → ℕ) : Data 15 :=
  ⟨![0, n / 24, head, 3, 12, 9, 0, 0, 0, 0, src, dst, count, 1, 0], m⟩

private structure At (n head src dst count : ℕ) (m : ℕ → ℕ) (k : ℕ)
    (x : Data 15) : Prop where
  length_le : k ≤ count
  source_eq : x.regs source = src + k
  target_eq : x.regs target = dst + 2 * k
  remaining_eq : x.regs remaining = count - k
  capacity_eq : x.regs (bank AddressReg.capacity) = n / 24
  header_eq : x.regs (bank AddressReg.header) = head
  three_eq : x.regs (bank AddressReg.three) = 3
  twelve_eq : x.regs (bank AddressReg.twelve) = 12
  nine_eq : x.regs (bank AddressReg.nine) = 9
  one_eq : x.regs one = 1
  zero_eq : x.regs zero = 0
  frame : ∀ a, a < dst ∨ dst + 2 * k ≤ a → x.mem a = m a
  output : ∀ j < k, x.mem (dst + 2 * j) = (endpoint n head (m (src + j))).1 ∧
    x.mem (dst + 2 * j + 1) = (endpoint n head (m (src + j))).2

private theorem first (n head src dst count : ℕ) (m : ℕ → ℕ) :
    At n head src dst count m 0 (initial n head src dst count m) :=
  ⟨Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
    fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

private theorem next (w n head src dst count k : ℕ) (m : ℕ → ℕ) (x : Data 15)
    (hx : At n head src dst count m k x) (hk : k < count) (hn : 24 ≤ n)
    (hword : Fits w n) (hhead : 2 * (head + 1) ≤ n) (hsep : src + count ≤ dst)
    (hfit : Fits w (dst + 2 * count)) (hraw : Fits w (m (src + k))) :
    ∃ y, Exec w body x y 15 ∧ At n head src dst count m (k + 1) y := by
  have hs := hx.source_eq
  have hd := hx.target_eq
  have hr := hx.remaining_eq
  have hread := hx.frame (src + k) (Or.inl (by omega))
  obtain ⟨y, hy, hs', hd', hr', hc, hh, h3, h12, h9, h1, h0, hm⟩ := body_exec w n head x hn
    hword hhead hx.capacity_eq hx.header_eq hx.three_eq hx.twelve_eq hx.nine_eq hx.one_eq
    (by rwa [hs, hread]) (by fits) (by fits) (by fits) (by omega)
  rw [hs, hread, hd] at hm
  refine ⟨y, hy, ⟨by omega, by omega, by omega, by omega, hc, hh, h3, h12, h9,
    h1.trans hx.one_eq, h0.trans hx.zero_eq, fun a ha => ?_, fun j hj => ?_⟩⟩
  · update_simp [hm] using hx.frame a (by omega)
  · obtain earlier | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · obtain ⟨hleft, hright⟩ := hx.output j earlier
      exact ⟨by update_simp [hm] using hleft, by update_simp [hm] using hright⟩
    · exact ⟨by update_simp [hm], by update_simp [hm]⟩

/-- The fixed native output loop writes the processor and slot for every raw endpoint,
preserving all other memory and taking at most seventeen ticks per endpoint and two to stop. -/
theorem code_exec (w n head src dst count : ℕ) (m : ℕ → ℕ)
    (hn : 24 ≤ n) (hword : Fits w n) (hhead : 2 * (head + 1) ≤ n)
    (hsep : src + count ≤ dst) (hfit : Fits w (dst + 2 * count))
    (hraw : ∀ k < count, Fits w (m (src + k))) :
    ∃ result, ExecWithin w code (initial n head src dst count m) result (17 * count + 2) ∧
      (∀ j < count, result.mem (dst + 2 * j) = (endpoint n head (m (src + j))).1 ∧
        result.mem (dst + 2 * j + 1) = (endpoint n head (m (src + j))).2) ∧
      ∀ a, a < dst ∨ dst + 2 * count ≤ a → result.mem a = m a := by
  let I (x : Data 15) := ∃ k, At n head src dst count m k x
  let μ (x : Data 15) := x.regs remaining
  have hstep : ∀ x, I x → (Cond.lt zero remaining).Holds x →
      ∃ y, ExecWithin w body x y 15 ∧ I y ∧ μ y < μ x := by
    rintro x ⟨k, hx⟩ hcond
    have hr := hx.remaining_eq
    have hpos : 0 < x.regs remaining := by simpa [Cond.Holds, hx.zero_eq] using hcond
    obtain ⟨y, hy, hy'⟩ := next w n head src dst count k m x hx (by omega) hn hword hhead hsep hfit
      (hraw k (by omega))
    refine ⟨y, hy.within, ⟨k + 1, hy'⟩, ?_⟩
    have := hy'.remaining_eq
    change y.regs remaining < x.regs remaining
    omega
  obtain ⟨y, hy, ⟨k, hk⟩, hend⟩ :=
    ExecWithin.loop_invariant I μ hstep ⟨0, first n head src dst count m⟩
  have hfinish : k = count := by
    have := hk.length_le
    simp [Cond.Holds, hk.zero_eq, hk.remaining_eq] at hend
    omega
  subst k
  exact ⟨y, hy.mono (show count * (15 + 2) + 2 ≤ 17 * count + 2 by omega), hk.output, hk.frame⟩

/-- The native coordinate tape keeps the two complete ordered pairs of every consumer together. -/
theorem code_records (w n head src dst count : ℕ) (m : ℕ → ℕ)
    (hn : 24 ≤ n) (hword : Fits w n) (hhead : 2 * (head + 1) ≤ n)
    (hsep : src + 4 * count ≤ dst) (hfit : Fits w (dst + 8 * count))
    (hraw : ∀ (i : Fin count) (j : Fin 4), Fits w (m (src + 4 * i.val + j.val))) :
    ∃ result, ExecWithin w code (initial n head src dst (4 * count) m) result (68 * count + 2) ∧
      (∀ a < dst, result.mem a = m a) ∧
      ∀ (i : Fin count) (j : Fin 4),
        let p := endpoint n head (m (src + 4 * i.val + j.val))
        result.mem (dst + 8 * i.val + 2 * j.val) = p.1 ∧
          result.mem (dst + 8 * i.val + 2 * j.val + 1) = p.2 := by
  have hraw' (k : ℕ) (hk : k < 4 * count) : Fits w (m (src + k)) := by
    have he : src + 4 * (k / 4) + k % 4 = src + k := by omega
    exact he ▸ hraw ⟨k / 4, by omega⟩ ⟨k % 4, by omega⟩
  obtain ⟨result, hr, hout, hframe⟩ := code_exec w n head src dst (4 * count) m hn hword hhead
    hsep (by fits) hraw'
  refine ⟨result, hr.mono (by omega), fun a ha => hframe a (.inl ha), fun i j => ?_⟩
  have h := hout (4 * i.val + j.val) (by omega)
  rwa [show dst + 2 * (4 * i.val + j.val) = dst + 8 * i.val + 2 * j.val by omega,
    show src + (4 * i.val + j.val) = src + 4 * i.val + j.val by omega] at h

end Cslib.WordRAM.RegisterTrace.Compiler.PackedPairOutput
