/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPayloadWords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePayloadAdmission
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeMotifGrid
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Admission directly from a demand descriptor and a guessed row

The grid query reads the old AB and CD widths. Its direction coordinates address the public
shape-bound table. The same program constructs the rectangle and header from the copy count,
tests the eight guesses and writes widths in physical supply order. An oversized guess
contributes only the header to its output word.

## Main result

* `exec` gives the verdict, the eight output words and the memory frame within 200 steps.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativeGridAdmission

open WordRAM SixPartyLayout

private abbrev gridBank : Fin 13 → Fin 37 := Fin.castAdd 24
private abbrev testBank : Fin 24 → Fin 37 := Fin.natAdd 13
private abbrev res : Fin 37 := 1
private abbrev ab : Fin 37 := 5
private abbrev cd : Fin 37 := 6
private abbrev addr : Fin 37 := 7
private abbrev stride : Fin 37 := 8
private abbrev copies : Fin 37 := 9
private abbrev head : Fin 37 := 10
private abbrev za : Fin 37 := 11
private abbrev zc : Fin 37 := 12
private abbrev outHead : Fin 37 := 15
private abbrev cap : Fin 37 := 16
private abbrev table : Fin 37 := 22
private abbrev oldAB : Fin 37 := 23
private abbrev oldCD : Fin 37 := 24
/-- The complete physical admission verdict. -/
abbrev result : Fin 37 := 36

private def prepare : Code .exact 37 :=
  ram_exact[stride ← #1; stride ← res + stride; addr ← za * stride; addr ← addr + zc;
    addr ← table + addr; cap ← *addr; cap ← copies * cap; outHead ← head; oldAB ← ab; oldCD ← cd]

/-- The register arguments consist of table addresses, fixed grid parameters, and the slope. -/
def code : Code .exact 37 :=
  .seq (NativeMotifGrid.code.rename gridBank)
    (.seq prepare (NativePayloadAdmission.code.rename testBank))

/-- The public grid stores one bound per ordered pair of demand directions. -/
@[expose] def Holds (B : ℕ) (bound : (Demand → Fin (B + 1)) → ℕ) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ z, mem (base + ((z .ab).val * (B + 1) + (z .cd).val)) = bound z

private theorem prepare_exec {w B base u N : ℕ} (s : Data 37)
    (old : Demand → ℕ) (z : Demand → Fin (B + 1)) (bound : (Demand → Fin (B + 1)) → ℕ)
    (resAt : s.regs res = B) (az : s.regs za = (z .ab).val) (cz : s.regs zc = (z .cd).val)
    (hTab : s.regs table = base) (stored : Holds B bound base s.mem)
    (count : s.regs copies = u) (header : s.regs head = u * N)
    (oldA : s.regs ab = old .ab) (oldC : s.regs cd = old .cd)
    (tableFit : Fits w (base + (B + 1) * (B + 1))) (up : 0 < u)
    (capFit : Fits w (u * bound z)) :
    ∃ t, ExecWithin w prepare s t 10 ∧ t.mem = s.mem ∧
      t.regs 15 = u * N ∧ t.regs 16 = u * bound z ∧ t.regs 23 = old .ab ∧ t.regs 24 = old .cd := by
  let strideSize := B + 1
  let off := (z .ab).val * strideSize + (z .cd).val
  have offBound : off < strideSize * strideSize := List.mul_add_lt_sq (z .ab).isLt (z .cd).isLt
  have line := tableFit.of_le (show strideSize ≤ _ from
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ B)).trans (Nat.le_add_left ..))
  have ix := tableFit.of_le (offBound.le.trans (Nat.le_add_left _ base))
  have ma := ix.of_le (Nat.le_add_right ((z .ab).val * strideSize) (z .cd).val)
  have ad := tableFit.of_le (Nat.add_le_add_left offBound.le base)
  have selected : s.mem (base + off) = bound z := stored z
  have baseFit := capFit.of_le (Nat.le_mul_of_pos_left _ up)
  have one := line.of_le (Nat.succ_pos B)
  apply WP.exists_execWithin
  wram_exec [prepare, resAt, az, cz, hTab, selected, count, header, oldA, oldC, one,
    line, ma, ix, ad, baseFit, capFit, strideSize, off]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Test one guessed row from the physical descriptor and the public shape table.
The direction in the specification identifies the actual grid choice and is computed by the code. -/
theorem exec {w p B N input output base pos neg den A : ℕ}
    (old : Demand → ℕ) (z : Demand → Fin (B + 1))
    (direction : ∀ e, (z e).val = gridDirection old B N e)
    (bound : (Demand → Fin (B + 1)) → ℕ) (x : Data 37)
    (whereAt : x.regs 0 = p) (resolution : x.regs 1 = B) (power : x.regs 2 = N)
    (abAt : x.mem (p + 1) = old .ab) (cdAt : x.mem (p + 3) = old .cd)
    (inputAt : x.regs 13 = input) (outputAt : x.regs 14 = output) (tableAt : x.regs 22 = base)
    (plus : x.regs 27 = pos) (minus : x.regs 28 = neg) (divisor : x.regs 29 = den)
    (allowance : x.regs 30 = A) (stored : Holds B bound base x.mem)
    (posN : 0 < N) (posD : 0 < den) (ptrFit : Fits w (p + 3))
    (tableFit : Fits w (base + (B + 1) * (B + 1))) (before : input + 8 ≤ output)
    (space : Fits w (output + 8)) :
    let u := gridCopies old B N
    let W := u * N + u * bound z
    let D := demandScore old
    let word (j : Fin 8) := x.mem (input + j.val)
    Fits w D → Fits w (31 * den * (82 * W ^ 2) + 80 * neg * D) →
    Fits w (80 * pos * D + 80 * den * A) →
    ∃ y, ExecWithin w code x y 200 ∧
      (y.regs result = 1 ↔ LegalPayload pos neg den A u N (bound z) old word) ∧
      (y.regs result = 0 ∨ y.regs result = 1) ∧
      (∀ j : Fin 8, y.mem (output + j.val) =
        u * N + if word j ≤ u * bound z then word j else 0) ∧
      ∀ k, k < output ∨ output + 8 ≤ k → y.mem k = x.mem k := by
  intro u W D word df lf rf
  have up : 0 < u := Nat.zero_lt_succ _
  have wp : 0 < W := Nat.add_pos_left (Nat.mul_pos up posN) _
  have score := Nat.le_mul_of_pos_left (82 * W ^ 2) (show 0 < 31 * den by positivity)
  have self := Nat.le_self_pow (by decide : 2 ≠ 0) W
  have wf : Fits w W := lf.of_le (by omega)
  have big : Fits w 80 := lf.of_le (by omega)
  have posB : 0 < B := by
    have h : 0 < (z .ab).val := by rw [direction]; exact Nat.zero_lt_succ _
    exact h.trans_le (Nat.le_of_lt_succ (z .ab).isLt)
  have mulFit : Fits w (N * B) := by
    rcases le_total N B with h | h
    · exact tableFit.of_le ((Nat.mul_le_mul (Nat.le_succ_of_le h) (Nat.le_succ B)).trans
        (Nat.le_add_left ..))
    · have nw : N ≤ W := (Nat.le_mul_of_pos_left N up).trans (Nat.le_add_right ..)
      have hsq : N * B ≤ W ^ 2 := by rw [sq]; exact Nat.mul_le_mul nw (h.trans nw)
      exact lf.of_le (by omega)
  have copyFit := wf.of_le (Nat.le_add_right (u * N) (u * bound z))
  have read := NativeMotifGrid.exec_reads old (x.comap gridBank) whereAt resolution power
    abAt cdAt posB posN ptrFit mulFit copyFit
  obtain ⟨s, grid, ⟨sm, count, header, a, c, oldA, oldC, resolutionAt⟩, keep⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 13 24) read
  have highSame (i : Fin 37) (hi : 13 ≤ i.val := by decide) : s.regs i = x.regs i :=
    keep i (fun j eq => by have := congrArg Fin.val eq; change j.val = i.val at this; omega)
  change s.regs copies = u at count
  change s.regs head = u * N at header
  change s.regs ab = old .ab at oldA
  change s.regs cd = old .cd at oldC
  have resAt : s.regs res = B := resolutionAt
  have az : s.regs za = (z .ab).val := a.trans (direction .ab).symm
  have cz : s.regs zc = (z .cd).val := c.trans (direction .cd).symm
  have hTab := (highSame table).trans tableAt
  obtain ⟨t, transfer, tm', th, tc, ta, tb⟩ := prepare_exec s old z bound resAt az cz hTab
    (sm.symm ▸ stored) count header oldA oldC tableFit up
    (wf.of_le (Nat.le_add_left (u * bound z) (u * N)))
  have tm := tm'.trans sm
  have fixed (i : Fin 37) (hi : i = 13 ∨ i = 14 ∨ (27 ≤ i.val ∧ i.val ≤ 30) := by decide) :
      t.regs i = s.regs i := transfer.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun r => r = 13 ∨ r = 14 ∨ (27 ≤ r.val ∧ r.val ≤ 30)) (by decide) i hi)
  have test := NativePayloadAdmission.exec old (t.comap testBank)
    ((fixed 13).trans ((highSame 13).trans inputAt))
    ((fixed 14).trans ((highSame 14).trans outputAt))
    th tc ta tb ((fixed 27).trans ((highSame 27).trans plus))
    ((fixed 28).trans ((highSame 28).trans minus))
    ((fixed 29).trans ((highSame 29).trans divisor))
    ((fixed 30).trans ((highSame 30).trans allowance))
    posD before space big df lf rf
  obtain ⟨y, run, ⟨accept, bit, vals, frame⟩, _⟩ :=
    ExecWithin.rename_post (Fin.natAdd_injective 24 13) test
  refine ⟨y, grid.seq (transfer.seq run), ?_, bit, fun j => ?_, fun k hk => ?_⟩
  · change y.regs result = 1 ↔ LegalPayload pos neg den A u N (bound z) old (fun j => x.mem _)
    change y.regs result = 1 ↔ LegalPayload pos neg den A u N (bound z) old
      (fun j => t.mem _) at accept
    rwa [tm] at accept
  · have v := vals j
    change y.mem (output + j.val) = u * N +
      (if t.mem (input + j.val) ≤ u * bound z then t.mem (input + j.val) else 0) at v
    rwa [tm] at v
  · exact (frame k hk).trans (congrFun tm k)

end Cslib.Circuits.Frontier.ShrinkPacking.NativeGridAdmission
