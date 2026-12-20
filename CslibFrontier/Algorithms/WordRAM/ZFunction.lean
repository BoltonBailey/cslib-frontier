/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.ZFunction.Basic
public import CslibFrontier.Algorithms.Lean.ZFunction.Search
public import CslibFrontier.Algorithms.WordRAM.PatternTextInput
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp

/-!
# The Z-Algorithm and Exact Pattern Matching on the Word RAM

This module implements Gusfield's Z-algorithm (`[Gusfield1997]`, Sections 1.4–1.5) as uniform
16-register `Basis.standard` Word-RAM programs over word arrays, proving exact output agreement
with `Cslib.Algorithms.Lean.ZFunction.zFunction` and `Cslib.Algorithms.Lean.ZFunction.zMatches`
(`= KMP.kmpMatchesList`) together with linear `O(|s|)` and `O(|pat| + |txt|)` instruction bounds
that charge every comparison, Z-box copy, arithmetic operation, memory access, and output write.

## Memory layouts and cost bounds

1. **Z-array construction (`zCode`, `zProgram`):**
   * **Input (`State.init s`):** `mem[0] = |s|` and `s` occupies `[1, 1 + |s|)`.
   * **Output:** `zFunction s` written as a length-prefixed array at `y.regs Reg.out = |s| + 1`
     (`mem[|s| + 1] = |s|` and `z[j]` at `|s| + 2 + j`), preserving `s` at `[1, 1 + |s|)`.
   * **Word width and time:** for every word width `w` with `Fits w (2 * |s| + 1)`, `zCode`
     executes within `39 * |s| + 9` instructions (`39 * |s| + 10` for `zProgram`).

2. **Exact pattern matching via the Z-array of `pat ++ txt` (`matchCode`, `matchProgram`):**
   * **Input (`State.init I.encode`):** `PatternTextInput.encode I = |pat| :: |txt| :: (pat ++ txt)`
     places `|pat|` at `mem[1]`, `|txt|` at `mem[2]`, and `pat ++ txt` contiguously at
     `[3, 3 + |pat| + |txt|)` (`pat` at `[3, 3 + |pat|)` and `txt` at
     `[3 + |pat|, 3 + |pat| + |txt|)`).
   * **Workspace and output:** for `|pat| > 0`, the Z-array of `pat ++ txt` is computed in
     `[3 + |pat| + |txt|, 3 + 2 * (|pat| + |txt|))`, and the matching shifts `zMatches pat txt`
     are written as a length-prefixed array at `y.regs Reg.out = 3 + 2 * (|pat| + |txt|)` (which
     also serves as the output base when `pat = []`). Both input blocks `pat` and `txt` are
     preserved.
   * **Word width and time:** for every word width `w` with
     `Fits w (2 * |pat| + 3 * |txt| + 4)`, `matchCode` executes within
     `39 * |pat| + 50 * |txt| + 22` instructions (`39 * |pat| + 50 * |txt| + 23` for
     `matchProgram`).

## Amortized analysis

During the Z-box scan over `s` (`|s| ≥ 1`), the rightmost Z-box right endpoint `r` never decreases
(`r ≤ r' ≤ |s|`), and each matched character comparison in `extCode` (`10` instructions per match)
advances the new right endpoint `r' = i + k` past `max r i ≥ r` by `1`. Thus the potential
$$\Phi(i, r) = 10 \cdot (|s| - r) + 29 \cdot (|s| - i)$$
pays `10` instructions per matched character comparison from `10 * (|s| - r)` and `29` instructions
per position `i` from `29 * (|s| - i)` to cover the Z-box test, at most one mismatch check, memory
writes, and loop overhead.

## Main definitions

* `Cslib.Algorithms.WordRAM.ZFunction.Reg.out`: output base register (`15`).
* `Cslib.Algorithms.WordRAM.ZFunction.zCode`, `zProgram`: Word-RAM Z-array code and program.
* `Cslib.Algorithms.WordRAM.ZFunction.matchCode`, `matchProgram`: Word-RAM Z-algorithm pattern
  matcher code and program.

## Main results

* `Cslib.Algorithms.WordRAM.ZFunction.zCode_exec` and `zProgram_computesListInTime`: linear-time
  Word-RAM Z-array construction (`39 * |s| + 9` / `39 * |s| + 10` instructions).
* `Cslib.Algorithms.WordRAM.ZFunction.matchCode_exec`, `matchProgram_computesListInTime`, and
  `matchProgram_computesKmpMatchesInTime`: linear-time Word-RAM exact pattern matching
  (`39 * |pat| + 50 * |txt| + 22` / `39 * |pat| + 50 * |txt| + 23` instructions).

## References

* [D. Gusfield, *Algorithms on Strings, Trees, and Sequences*, Sections 1.4–1.5][Gusfield1997]
-/

public section

namespace Cslib.Algorithms.WordRAM.ZFunction

open Cslib.ForMathlib.List
open Cslib.WordRAM
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.ZFunction

/-! ## Registers -/

namespace Reg

private abbrev zero : Fin 16 := 0
private abbrev one : Fin 16 := 1
private abbrev patLen : Fin 16 := 2
private abbrev txtLen : Fin 16 := 3
private abbrev sBase : Fin 16 := 4
private abbrev sLen : Fin 16 := 5
private abbrev zBase : Fin 16 := 6
private abbrev regi : Fin 16 := 7
private abbrev regl : Fin 16 := 8
private abbrev regr : Fin 16 := 9
private abbrev regk : Fin 16 := 10
private abbrev outCnt : Fin 16 := 11
private abbrev go : Fin 16 := 12
private abbrev t0 : Fin 16 := 13
private abbrev t1 : Fin 16 := 14
/-- Address register `out` of the length-prefixed output array. -/
abbrev out : Fin 16 := 15

end Reg

open Reg

/-! ## Programs -/

/-- One step of common-prefix extension between `s` (at `sBase`) and `s.drop regi`: if
`regi + regk < sLen` and `s[regk] = s[regi + regk]`, increments `regk`; otherwise clears `go`. -/
private def extBody : Code .standard 16 := ram[
  t0 ← regi + regk;
  if t0 < sLen then [
    t1 ← sBase + regk;
    t1 ← *t1;
    t0 ← sBase + t0;
    t0 ← *t0;
    if t1 = t0 then [
      regk ← regk + one
    ] else [
      go ← #0
    ]
  ] else [
    go ← #0
  ] ]

/-- Extend `regk` until `regi + regk = sLen` or `s[regk] ≠ s[regi + regk]`. -/
private def extCode : Code .standard 16 :=
  .seq (ram[ go ← #1 ]) (.loop (.lt zero go) extBody)

/-- Run `extCode`, store `z[regi] = regk`, update Z-box `[regi, regi + regk)`, and increment
`regi`. -/
private def zExtendTail : Code .standard 16 :=
  .seq extCode (ram[
    t0 ← zBase + regi;
    *t0 ← regk;
    regl ← regi;
    regr ← regi + regk;
    regi ← regi + one ])

/-- One position `regi` (`1 ≤ regi < sLen`) of the Z-algorithm loop. -/
private def zBody : Code .standard 16 :=
  .branch (.lt regi regr)
    (.seq (ram[
        t0 ← regi - regl;
        t0 ← zBase + t0;
        t0 ← *t0;
        t1 ← regr - regi ])
      (.branch (.lt t0 t1)
        (ram[
          t1 ← zBase + regi;
          *t1 ← t0;
          regi ← regi + one ])
        (.seq (ram[ regk ← t1 ]) zExtendTail)))
    (.seq (ram[ regk ← zero ]) zExtendTail)

/-- Compute `zFunction s` (`|s| = sLen ≥ 1`) at `[zBase, zBase + sLen)` for `s` at
`[sBase, sBase + sLen)`. -/
private def buildZNonempty : Code .standard 16 :=
  .seq (ram[
      *zBase ← sLen;
      regi ← one;
      regl ← zero;
      regr ← zero ])
    (.loop (.lt regi sLen) zBody)

/-- Standalone Z-array code: reads `s` from `State.init s` and writes `zFunction s` as a
length-prefixed array at `out = |s| + 1`. -/
def zCode : Code .standard 16 :=
  .seq (ram[
      zero ← #0;
      one ← #1;
      sLen ← *zero;
      sBase ← one;
      out ← sLen + one;
      *out ← sLen ])
    (.branch (.lt zero sLen)
      (.seq (ram[ zBase ← out + one ]) buildZNonempty)
      (ram[ regk ← zero ]))

/-- Uniform `Basis.standard` Word-RAM program for Z-array construction. -/
def zProgram : Program .standard 16 := zCode.program out

private def emptyMatchBody : Code .standard 16 := ram[
  t0 ← out + one;
  t0 ← t0 + regi;
  *t0 ← regi;
  regi ← regi + one ]

private def emptyMatchCode : Code .standard 16 :=
  .seq (ram[ t1 ← txtLen + one; *out ← t1; regi ← zero ])
    (.loop (.lt regi t1) emptyMatchBody)

private def filterBody : Code .standard 16 := ram[
  t0 ← patLen + regi;
  t0 ← zBase + t0;
  t0 ← *t0;
  if t0 < patLen then [
    regi ← regi + one
  ] else [
    outCnt ← outCnt + one;
    t1 ← out + outCnt;
    *t1 ← regi;
    regi ← regi + one
  ] ]

private def nonemptyMatchCode : Code .standard 16 :=
  .seq buildZNonempty
    (.seq (ram[ outCnt ← zero; regi ← zero ])
      (.seq (.loop (.lt regi txtLen) filterBody)
        (ram[ *out ← outCnt ])))

private def matchSetup : Code .standard 16 := ram[
  zero ← #0;
  one ← #1;
  t0 ← #2;
  sBase ← #3;
  patLen ← *one;
  txtLen ← *t0;
  sLen ← patLen + txtLen;
  zBase ← sBase + sLen;
  out ← zBase + sLen ]

/-- Word-RAM exact pattern-matching code via the Z-array of `pat ++ txt`. -/
def matchCode : Code .standard 16 :=
  .seq matchSetup (.branch (.lt zero patLen) nonemptyMatchCode emptyMatchCode)

/-- Uniform `Basis.standard` Word-RAM program for Z-algorithm exact pattern matching. -/
def matchProgram : Program .standard 16 := matchCode.program out

/-! ## Bundled register invariants -/

private structure ZBuildRegs (sb zb len : ℕ) (x : Data 16) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  sb_eq : x.regs sBase = sb
  zb_eq : x.regs zBase = zb
  len_eq : x.regs sLen = len

/-! ## Execution of `extCode` -/

private theorem extCode_spec {w : ℕ} (s : List ℕ) (sb zb : ℕ) (x : Data 16)
    (hr : ZBuildRegs sb zb s.length x)
    (hi_pos : 0 < x.regs regi)
    (hi_le : x.regs regi ≤ s.length)
    (hk_lcp : x.regs regk ≤ lcpLen s (s.drop (x.regs regi)))
    (hf_sb : Fits w (sb + s.length))
    (hs : Block.HoldsList sb s x.mem) :
    ∃ y, ExecWithin w extCode x y
        (10 * (lcpLen s (s.drop (x.regs regi)) - x.regs regk) + 14) ∧
      y.regs regk = lcpLen s (s.drop (x.regs regi)) ∧
      y.mem = x.mem := by
  let L := lcpLen s (s.drop (x.regs regi))
  have hL_le : x.regs regi + L ≤ s.length := by
    have h := lcpLen_le_length_right s (s.drop (x.regs regi))
    simp only [List.length_drop] at h
    omega
  let I (st : Data 16) : Prop :=
    st.regs regk ≤ L ∧ (st.regs go = 0 → st.regs regk = L) ∧ st.regs go ≤ 1 ∧ st.mem = x.mem
  let Φ (st : Data 16) : ℕ := 10 * (L - st.regs regk) + 11 * st.regs go
  wram_exec * [extCode]
  wram_loop_potential I potential Φ [hr.zero_eq]
  · intro v m ⟨hk_le, _, hgo_le, hmem⟩ hc_go
    have hgo_eq : v go = 1 := by omega
    have hsplit : L = v regk + lcpLen (s.drop (v regk)) (s.drop (x.regs regi + v regk)) := by
      dsimp only [L]
      rw [lcpLen_eq_add_lcpLen_drop hk_le, List.drop_drop, Nat.add_comm (x.regs regi) (v regk)]
    by_cases hik_lt : x.regs regi + v regk < s.length
    · have hk_lt : v regk < s.length := by omega
      wram_exec * [extBody, hmem, hgo_eq, hik_lt, hs.get _ hk_lt, hs.get _ hik_lt]
      · rw [List.drop_eq_getElem_cons hk_lt, List.drop_eq_getElem_cons hik_lt, hc,
          lcpLen_cons_cons_self] at hsplit
        refine ⟨⟨?_, ?_, by wram_simp [hgo_eq], by wram_simp [hmem]⟩, ?_⟩
        · wram_simp
          omega
        · wram_simp [hgo_eq]
          exact False.elim
        · dsimp only [Φ]
          wram_simp [hgo_eq]
          omega
      · rw [List.drop_eq_getElem_cons hk_lt, List.drop_eq_getElem_cons hik_lt,
          lcpLen_cons_cons] at hsplit
        simp only [hc, ↓reduceIte, Nat.add_zero] at hsplit
        refine ⟨⟨by wram_simp [hk_le], fun _ => by wram_simp [hsplit], by wram_simp,
          by wram_simp [hmem]⟩, ?_⟩
        dsimp only [Φ]
        wram_simp [hgo_eq, hsplit]
    · have hik_eq : x.regs regi + v regk = s.length := by omega
      rw [hik_eq, List.drop_length, lcpLen_nil_right, Nat.add_zero] at hsplit
      wram_exec * [extBody, hmem, hgo_eq, hik_lt]
      refine ⟨⟨by wram_simp [hk_le], fun _ => by wram_simp [hsplit], by wram_simp,
        by wram_simp [hmem]⟩, ?_⟩
      dsimp only [Φ]
      wram_simp [hgo_eq, hsplit]
  · intro v m ⟨_, hdone, _, hmem⟩ hstop
    refine ⟨?_, hdone (by omega), hmem⟩
    dsimp only [Φ, L]
    wram_simp
    omega

/-! ## Execution of `buildZNonempty` and `zCode` -/

private def zPotential (len : ℕ) (x : Data 16) : ℕ :=
  10 * (len - x.regs regr) + 29 * (len - x.regs regi)

private structure ZInv (s : List ℕ) (zb : ℕ) (m₀ : ℕ → ℕ) (x : Data 16) : Prop where
  i_ge_one : 1 ≤ x.regs regi
  i_le : x.regs regi ≤ s.length
  l_lt_i : x.regs regl < x.regs regi
  r_le : x.regs regr ≤ s.length
  r_zero_or_l_pos : x.regs regr = 0 ∨ 0 < x.regs regl
  box_lcp : x.regs regr ≤ x.regs regl + lcpLen s (s.drop (x.regs regl))
  z_holds : ∀ j < x.regs regi, x.mem (zb + j) = lcpLen s (s.drop j)
  mem_frame : ∀ a, (a < zb ∨ zb + s.length ≤ a) → x.mem a = m₀ a

private theorem zExtendTail_spec {w : ℕ} (s : List ℕ) (sb zb : ℕ) (m₀ : ℕ → ℕ) (s₁ : Data 16)
    (hr₁ : ZBuildRegs sb zb s.length s₁)
    (hi_ge : 1 ≤ s₁.regs regi) (hi_lt : s₁.regs regi < s.length)
    (hk_lcp : s₁.regs regk ≤ lcpLen s (s.drop (s₁.regs regi)))
    (hf_sb : Fits w (sb + s.length))
    (hf_zb : Fits w (zb + (s.length - 1)))
    (hs_holds : Block.HoldsList sb s s₁.mem)
    (hz_prev : ∀ j < s₁.regs regi, s₁.mem (zb + j) = lcpLen s (s.drop j))
    (hm_fr : ∀ a, (a < zb ∨ zb + s.length ≤ a) → s₁.mem a = m₀ a) :
    ∃ z, ExecWithin w zExtendTail s₁ z
        (10 * (lcpLen s (s.drop (s₁.regs regi)) - s₁.regs regk) + 19) ∧
      ZInv s zb m₀ z ∧
      z.regs regi = s₁.regs regi + 1 ∧
      z.regs regr = s₁.regs regi + lcpLen s (s.drop (s₁.regs regi)) := by
  have hL_le : s₁.regs regi + lcpLen s (s.drop (s₁.regs regi)) ≤ s.length := by
    have h := lcpLen_le_length_right s (s.drop (s₁.regs regi))
    simp only [List.length_drop] at h
    omega
  refine WP.exists_execWithin ?_
  unfold zExtendTail
  wram_call (extCode_spec s sb zb s₁ hr₁ hi_ge (Nat.le_of_lt hi_lt) hk_lcp hf_sb hs_holds)
    framed with v m ⟨hk_eq, hm_eq⟩
  subst hm_eq
  wram_exec * [hk_eq]
  refine ⟨?_, by wram_simp, by wram_simp [hk_eq]⟩
  refine ⟨by wram_simp, ?_, ?_, ?_, Or.inr ?_, ?_, ?_, ?_⟩
  · wram_simp
    omega
  · wram_simp
    exact Nat.lt_succ_self _
  · wram_simp [hk_eq]
    omega
  · wram_simp
    omega
  · wram_simp [hk_eq]
    exact le_rfl
  · intro j hj
    wram_simp at hj
    by_cases hji : j = s₁.regs regi
    · subst hji
      update_simp
    · update_simp using hz_prev j (by omega)
  · intro a ha
    update_simp using hm_fr a ha

private theorem zBody_spec {w : ℕ} (s : List ℕ) (sb zb : ℕ) (m₀ : ℕ → ℕ)
    (hf_sb : Fits w (sb + s.length))
    (hf_zb : Fits w (zb + (s.length - 1)))
    (hs_init : Block.HoldsList sb s m₀)
    (hdisj : sb + s.length ≤ zb)
    (x : Data 16) (hrx : ZBuildRegs sb zb s.length x)
    (hx : ZInv s zb m₀ x) (hi_lt : x.regs regi < s.length) :
    WP w zBody x fun z t =>
      ZInv s zb m₀ z ∧ t + 2 + zPotential s.length z ≤ zPotential s.length x := by
  obtain ⟨hi_ge, _, hl_lt, hr_le, hr0_l, hbox_lcp, hz_prev, hm_fr⟩ := hx
  have hs_x : Block.HoldsList sb s x.mem := by ram_keep hs_init using hm_fr
  by_cases hir : x.regs regi < x.regs regr
  · have hl_pos : 0 < x.regs regl := hr0_l.resolve_left (by omega)
    have hil_lt : x.regs regi - x.regs regl < x.regs regi := Nat.sub_lt hi_ge hl_pos
    have hread_zil : x.mem (zb + (x.regs regi - x.regs regl)) =
        lcpLen s (s.drop (x.regs regi - x.regs regl)) :=
      hz_prev (x.regs regi - x.regs regl) hil_lt
    have hbox_min := min_lcpLen_zBox s (Nat.le_of_lt hl_lt) (Nat.le_of_lt hir) hbox_lcp
    wram_exec * [zBody, hir, hread_zil]
    · have hzil_eq : lcpLen s (s.drop (x.regs regi - x.regs regl)) =
          lcpLen s (s.drop (x.regs regi)) := by
        clear hbox_lcp hz_prev hread_zil
        omega
      refine ⟨⟨by wram_simp, ?_, ?_,
        by wram_simp [hr_le], by wram_simp [hr0_l], by wram_simp [hbox_lcp], ?_, ?_⟩, ?_⟩
      · wram_simp
        omega
      · wram_simp
        omega
      · intro j hj
        wram_simp at hj
        by_cases hji : j = x.regs regi
        · subst hji
          update_simp using hzil_eq
        · update_simp using hz_prev j (by omega)
      · intro a ha
        update_simp using hm_fr a ha
      · unfold zPotential
        wram_simp
        clear hbox_lcp hz_prev hread_zil hbox_min hzil_eq
        omega
    · have hrem_le_lcp : x.regs regr - x.regs regi ≤ lcpLen s (s.drop (x.regs regi)) := by
        clear hbox_lcp hz_prev hread_zil
        omega
      wram_call (zExtendTail_spec s sb zb m₀) [hrem_le_lcp] with z ⟨hz_inv, hz_i, hz_r⟩
      · wram_simp at hz_i hz_r ⊢
        refine ⟨hz_inv, ?_⟩
        unfold zPotential
        have hz_r_le := hz_inv.r_le
        clear hbox_lcp hz_prev hread_zil hbox_min
        omega
      · wram_simp [Data.set_mem]
        exact hz_prev
  · wram_exec * [zBody, hir]
    wram_call (zExtendTail_spec s sb zb m₀) with z ⟨hz_inv, hz_i, hz_r⟩
    · wram_simp at hz_i hz_r ⊢
      refine ⟨hz_inv, ?_⟩
      unfold zPotential
      have hz_r_le := hz_inv.r_le
      clear hbox_lcp hz_prev
      omega
    · wram_simp [Data.set_mem]
      exact hz_prev

private theorem buildZNonempty_spec {w : ℕ} (s : List ℕ) (hs_pos : 0 < s.length)
    (x : Data 16)
    (hrx : ZBuildRegs (x.regs sBase) (x.regs zBase) s.length x)
    (hf_sb : Fits w (x.regs sBase + s.length))
    (hf_zb : Fits w (x.regs zBase + (s.length - 1)))
    (hs_holds : Block.HoldsList (x.regs sBase) s x.mem)
    (hdisj : x.regs sBase + s.length ≤ x.regs zBase) :
    ∃ y, ExecWithin w buildZNonempty x y (39 * s.length) ∧
      Block.HoldsList (x.regs zBase) (zFunction s) y.mem ∧
      (∀ a, (a < x.regs zBase ∨ x.regs zBase + s.length ≤ a) → y.mem a = x.mem a) := by
  let sb := x.regs sBase
  let zb := x.regs zBase
  wram_exec * [buildZNonempty]
  wram_loop_potential (ZInv s zb x.mem) potential (zPotential s.length) [hrx.len_eq]
  · refine ⟨by wram_simp, ?_, by wram_simp, by wram_simp [Nat.zero_le],
      Or.inl (by wram_simp), by wram_simp [Nat.zero_le], ?_, ?_⟩
    · wram_simp
      omega
    · intro j hj
      wram_simp at hj
      obtain rfl : j = 0 := by omega
      update_simp [zb] using (lcpLen_self s).symm
    · intro a ha
      update_simp
  · intro v m hinv hc
    exact zBody_spec s sb zb x.mem hf_sb hf_zb hs_holds hdisj _ (by regs_frame) hinv
      (by wram_simp [hc])
  · intro v m hy_inv hstop
    have hy_i_le := hy_inv.i_le
    have hy_z := hy_inv.z_holds
    have hy_mfr := hy_inv.mem_frame
    wram_simp at hy_i_le hy_z hy_mfr
    have hy_i : v regi = s.length := Nat.le_antisymm hy_i_le (Nat.not_lt.mp hstop)
    refine ⟨?_, ?_, hy_mfr⟩
    · unfold zPotential
      wram_simp
      omega
    · intro ⟨j, hj⟩
      have hj_len : j < s.length := by simpa only [length_zFunction] using hj
      change m (zb + j) = (zFunction s)[j]'hj
      rw [hy_z j (hy_i ▸ hj_len), getElem_zFunction]

/-- **Z-array construction on the word RAM.** Starting from `Data.init s` at any word width `w`
with `Fits w (2 * s.length + 1)`, `zCode` executes within `39 * s.length + 9` instructions and
writes `zFunction s` as the length-prefixed array at `y.regs Reg.out = s.length + 1`, preserving
the input block `[1, 1 + s.length)`. -/
theorem zCode_exec {w : ℕ} (s : List ℕ) (hw : Fits w (2 * s.length + 1)) :
    ∃ y, ExecWithin w zCode (Data.init s) y (39 * s.length + 9) ∧
      outputList y.mem (y.regs out) = zFunction s ∧
      y.regs out = s.length + 1 ∧
      Fits w (y.regs out + (zFunction s).length) ∧
      Block.HoldsList 1 s y.mem := by
  have hs_init : Block.HoldsList 1 s (Data.init s : Data 16).mem :=
    (outputList_eq_iff.mp (outputList_init s)).2
  wram_exec * [zCode, Data.init_regs, Data.init_mem_zero]
  · have hs₁ : Block.HoldsList 1 s
        (Function.update (Data.init s : Data 16).mem (s.length + 1) s.length) := by
      ram_keep hs_init
    wram_call (buildZNonempty_spec s hc _ (by regs_frame) ..) framed
      [Data.set_mem, Data.write_mem, hs₁] with v m ⟨hy_z, hy_mfr⟩
    refine ⟨by omega, ?_, ?_, by ram_keep hs₁ using hy_mfr⟩
    · rw [outputList_eq_iff]
      refine ⟨?_, hy_z⟩
      rw [hy_mfr (s.length + 1) (Or.inl (by omega)), Function.update_self, length_zFunction]
    · rw [length_zFunction]
      fits
  · have hnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    wram_simp [Data.set_mem, Data.write_mem, outputList_eq_iff, length_zFunction]
    exact ⟨⟨Function.update_self _ _ _, Block.holdsList_nil _ _⟩, by fits, by ram_keep hs_init⟩

/-- `zProgram` computes `zFunction s` in `39 * |s| + 10` instructions on every fitting word array at
every word width fitting `2 * |s| + 1`. -/
theorem zProgram_computesListInTime :
    zProgram.ComputesListInTime (fun _ s => s) (fun s _ => 39 * s.length + 10)
      (fun s w => Fits w (2 * s.length + 1)) zFunction :=
  zCode.computesListInTime_program out fun s _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _⟩ := zCode_exec s hw
    exact ⟨y, hexec, hout, hfit⟩

/-! ## Execution of `matchCode` -/

private structure MatchRegs (I : PatternTextInput) (x : Data 16) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  pl_eq : x.regs patLen = I.pat.length
  tl_eq : x.regs txtLen = I.txt.length
  sb_eq : x.regs sBase = 3
  sl_eq : x.regs sLen = I.pat.length + I.txt.length
  zb_eq : x.regs zBase = 3 + I.pat.length + I.txt.length
  out_eq : x.regs out = 3 + 2 * (I.pat.length + I.txt.length)

private theorem emptyMatchCode_spec {w : ℕ} (txt : List ℕ)
    (hw : Fits w (3 * txt.length + 4))
    (x : Data 16)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hn : x.regs txtLen = txt.length)
    (hout : x.regs out = 3 + 2 * txt.length)
    (htxt : Block.HoldsList 3 txt x.mem) :
    ∃ y, ExecWithin w emptyMatchCode x y (6 * txt.length + 11) ∧
      outputList y.mem (y.regs out) = zMatches [] txt ∧
      (zMatches ([] : List ℕ) txt).length = txt.length + 1 ∧
      y.regs out = 3 + 2 * txt.length ∧
      Block.HoldsList 3 txt y.mem := by
  let outAddr := 3 + 2 * txt.length
  let P (j : ℕ) (s : Data 16) : Prop :=
    s.mem outAddr = txt.length + 1 ∧
      (∀ i < j, s.mem (outAddr + 1 + i) = i) ∧
      Block.HoldsList 3 txt s.mem
  wram_exec * [emptyMatchCode]
  wram_loop_count P limit (txt.length + 1) cost 4 [hout]
  · ram_keep htxt
  · intro j hj v m hidx ⟨shdr, svals, stxt⟩
    wram_exec * [emptyMatchBody, hidx]
    refine ⟨by wram_simp, by update_simp [outAddr] using shdr, fun i hi => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        update_simp [outAddr]
      · update_simp [outAddr] using svals i (by omega)
    · update_simp [outAddr]
      ram_keep stxt
  · intro v m _ ⟨hy_hdr, hy_vals, hy_txt⟩
    have hzmatches_nil : zMatches ([] : List ℕ) txt = List.range (txt.length + 1) := by
      rw [zMatches_eq_filter_range]
      simp only [List.nil_prefix, decide_true, List.filter_true]
    refine ⟨by omega, ?_, by rw [hzmatches_nil, List.length_range], hy_txt⟩
    rw [hzmatches_nil, outputList_eq_iff]
    refine ⟨by rw [hy_hdr, List.length_range], fun ⟨i, hi⟩ => ?_⟩
    have hi' : i < txt.length + 1 := by simpa only [List.length_range] using hi
    change m (3 + 2 * txt.length + 1 + i) = (List.range (txt.length + 1))[i]'hi
    rw [hy_vals i hi', List.getElem_range]

private structure FilterInv (I : PatternTextInput) (k : ℕ) (s : Data 16) : Prop where
  oc_le : s.regs outCnt ≤ k
  pat_holds : Block.HoldsList 3 I.pat s.mem
  txt_holds : Block.HoldsList (3 + I.pat.length) I.txt s.mem
  z_holds : Block.HoldsList (3 + I.pat.length + I.txt.length) (zFunction (I.pat ++ I.txt)) s.mem
  matches_ex : ∃ ms : List ℕ, s.regs outCnt = ms.length ∧
    Block.HoldsList (3 + 2 * (I.pat.length + I.txt.length) + 1) ms s.mem ∧
    ms.Pairwise (· < ·) ∧
    (∀ sh, sh ∈ ms ↔ sh < k ∧ I.pat <+: I.txt.drop sh)

private theorem filterBody_spec {w : ℕ} (I : PatternTextInput)
    (hw : Fits w (2 * I.pat.length + 3 * I.txt.length + 4))
    (k : ℕ) (hlt : k < I.txt.length)
    (s : Data 16) (hrs : MatchRegs I s) (hidx : s.regs regi = k) (hs : FilterInv I k s) :
    WP w filterBody s fun z t => t ≤ 9 ∧ z.regs regi = k + 1 ∧ FilterInv I (k + 1) z := by
  obtain ⟨hoc_le, spat, stxt, sz, ⟨ms, soc_ms, sms_holds, sms_pw, sms_mem⟩⟩ := hs
  have hread_z : s.mem (3 + I.pat.length + I.txt.length + (I.pat.length + k)) =
      lcpLen (I.pat ++ I.txt) (I.txt.drop k) := by
    have h1 := sz.get (I.pat.length + k) (by
      rw [length_zFunction, List.length_append]
      omega)
    rw [getElem_zFunction, List.drop_append,
      List.drop_eq_nil_of_le (Nat.le_add_right I.pat.length k), List.nil_append,
      Nat.add_sub_cancel_left] at h1
    exact h1
  wram_exec * [filterBody, hidx, hread_z]
  · have hnot_pref : ¬(I.pat <+: I.txt.drop k) := fun hp =>
      Nat.not_le.mpr hc (length_le_lcpLen_append_iff.mpr hp)
    refine ⟨by wram_simp, ?_, spat, stxt, sz,
      ms, by wram_simp [soc_ms], sms_holds, sms_pw, fun sh => ?_⟩
    · wram_simp
      omega
    · rw [sms_mem]
      refine ⟨fun ⟨h1, h2⟩ => ⟨Nat.lt_succ_of_lt h1, h2⟩, fun ⟨h1, h2⟩ => ?_⟩
      exact ⟨(Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1)).resolve_right
        (fun he => hnot_pref (he ▸ h2)), h2⟩
  · have hpref_here : I.pat <+: I.txt.drop k :=
      length_le_lcpLen_append_iff.mp (Nat.not_lt.mp hc)
    have haddr : 3 + 2 * (I.pat.length + I.txt.length) + (ms.length + 1) =
        3 + 2 * (I.pat.length + I.txt.length) + 1 + ms.length := by
      clear sms_mem hpref_here hread_z hc
      omega
    refine ⟨by wram_simp, ?_, ?_, ?_, ?_, ms ++ [k], ?_, ?_, ?_, fun sh => ?_⟩
    · wram_simp
      omega
    · wram_simp [Data.set_mem, Data.write_mem, haddr]
      ram_keep spat
    · wram_simp [Data.set_mem, Data.write_mem, haddr]
      ram_keep stxt
    · refine sz.frame fun a _ ha2 => ?_
      rw [length_zFunction, List.length_append] at ha2
      update_simp [haddr]
    · wram_simp [List.length_append, List.length_singleton]
    · wram_simp [Data.set_mem, Data.write_mem, haddr]
      exact sms_holds.append_one k
    · rw [List.pairwise_append]
      refine ⟨sms_pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      exact ((sms_mem a).mp ha).1
    · rw [List.mem_append, List.mem_singleton, sms_mem]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        · exact ⟨Nat.lt_succ_self _, hpref_here⟩
      · rintro ⟨h1, h2⟩
        exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1)).imp (⟨·, h2⟩) id

private theorem nonemptyMatchCode_spec {w : ℕ} (I : PatternTextInput) (hp : 0 < I.pat.length)
    (hw : Fits w (2 * I.pat.length + 3 * I.txt.length + 4))
    (x : Data 16) (hrx : MatchRegs I x)
    (hall : Block.HoldsList 3 (I.pat ++ I.txt) x.mem)
    (hpat : Block.HoldsList 3 I.pat x.mem)
    (htxt : Block.HoldsList (3 + I.pat.length) I.txt x.mem) :
    ∃ y, ExecWithin w nonemptyMatchCode x y (39 * I.pat.length + 50 * I.txt.length + 5) ∧
      outputList y.mem (y.regs out) = zMatches I.pat I.txt ∧
      (zMatches I.pat I.txt).length ≤ I.txt.length ∧
      y.regs out = 3 + 2 * (I.pat.length + I.txt.length) ∧
      Block.HoldsList 3 I.pat y.mem ∧
      Block.HoldsList (3 + I.pat.length) I.txt y.mem := by
  have hs_pos : 0 < (I.pat ++ I.txt).length := by
    rw [List.length_append]
    omega
  refine WP.exists_execWithin ?_
  unfold nonemptyMatchCode
  wram_call (buildZNonempty_spec (I.pat ++ I.txt) hs_pos x
    ⟨hrx.zero_eq, hrx.one_eq, rfl, rfl, by rw [hrx.sl_eq, List.length_append]⟩ ..) framed
    [hrx.sb_eq, hrx.zb_eq, List.length_append, hall] with v₁ m₁ ⟨hy₁_z, hy₁_mfr⟩
  have hpat₁ : Block.HoldsList 3 I.pat m₁ := by ram_keep hpat using hy₁_mfr
  have htxt₁ : Block.HoldsList (3 + I.pat.length) I.txt m₁ := by ram_keep htxt using hy₁_mfr
  wram_exec *
  wram_loop_count (FilterInv I) limit I.txt.length cost 9 [hrx.tl_eq]
  · refine ⟨by wram_simp, by update_simp using hpat₁, by update_simp using htxt₁,
      by update_simp using hy₁_z, [], by wram_simp [List.length_nil], Block.holdsList_nil _ _,
      List.Pairwise.nil, fun sh => by simp⟩
  · intro k hk v m hidx hinv
    exact filterBody_spec I hw k hk _ (by regs_frame) (by wram_simp [hidx]) hinv
  · intro v m _ ⟨hy₃_oc_le, hy₃_pat, hy₃_txt, _, ms, hy₃_oc, hy₃_ms_holds, hy₃_ms_pw, hy₃_ms_mem⟩
    have hms_eq : ms = zMatches I.pat I.txt := by
      refine hy₃_ms_pw.eq_of_mem_iff (pairwise_lt_zMatches I.pat I.txt) fun sh => ?_
      rw [hy₃_ms_mem, mem_zMatches_iff]
      refine ⟨fun ⟨hlt, hpr⟩ => ⟨Nat.le_of_lt hlt, hpr⟩, fun ⟨hle, hpr⟩ => ⟨?_, hpr⟩⟩
      refine (Nat.lt_or_eq_of_le hle).resolve_right fun he => ?_
      subst he
      rw [List.drop_length, List.prefix_nil] at hpr
      rw [hpr, List.length_nil] at hp
      exact Nat.lt_irrefl 0 hp
    wram_exec *
    wram_simp [Data.havoc_mem, Data.write_mem, hrx.out_eq]
      at hy₃_oc_le hy₃_pat hy₃_txt hy₃_oc hy₃_ms_holds ⊢
    refine ⟨?_, ?_, by ram_keep hy₃_pat, by ram_keep hy₃_txt⟩
    · rw [← hms_eq, outputList_eq_iff]
      exact ⟨by simp [hy₃_oc], by ram_keep hy₃_ms_holds⟩
    · rw [← hms_eq, ← hy₃_oc]
      exact hy₃_oc_le

/-- **End-to-end Z-algorithm exact pattern matching on the word RAM.** Starting from
`Data.init I.encode` at any word width `w` with `Fits w (2 * I.pat.length + 3 * I.txt.length + 4)`,
`matchCode` executes within `39 * I.pat.length + 50 * I.txt.length + 22` instructions and writes
`zMatches I.pat I.txt` as the length-prefixed array at
`y.regs Reg.out = 3 + 2 * (I.pat.length + I.txt.length)`, preserving the pattern and text blocks at
`[3, 3 + I.pat.length)` and `[3 + I.pat.length, 3 + I.pat.length + I.txt.length)`. -/
theorem matchCode_exec {w : ℕ} (I : PatternTextInput)
    (hw : Fits w (2 * I.pat.length + 3 * I.txt.length + 4)) :
    ∃ y, ExecWithin w matchCode (Data.init I.encode) y
        (39 * I.pat.length + 50 * I.txt.length + 22) ∧
      outputList y.mem (y.regs out) = zMatches I.pat I.txt ∧
      y.regs out = 3 + 2 * (I.pat.length + I.txt.length) ∧
      Fits w (y.regs out + (zMatches I.pat I.txt).length) ∧
      Block.HoldsList 3 I.pat y.mem ∧
      Block.HoldsList (3 + I.pat.length) I.txt y.mem := by
  obtain ⟨hm1, hm2, hall, hpat, htxt⟩ := I.init_blocks (r := 16)
  wram_exec * [matchCode, matchSetup, Data.init_regs, hm1, hm2]
  · wram_call (nonemptyMatchCode_spec I hc hw _
      ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [Nat.add_assoc], by wram_simp [Nat.two_mul, Nat.add_assoc]⟩
      hall hpat htxt) with y ⟨hy_out_list, hlen_le, hy_out, hy_pat, hy_txt⟩
    refine ⟨by omega, hy_out_list, hy_out, ?_, hy_pat, hy_txt⟩
    rw [hy_out]
    fits
  · have hp0 : I.pat.length = 0 := Nat.eq_zero_of_not_pos hc
    have hpnil : I.pat = [] := List.eq_nil_of_length_eq_zero hp0
    have htxt0 : Block.HoldsList 3 I.txt (Data.init I.encode : Data 16).mem := by
      simpa only [hp0, Nat.add_zero] using htxt
    wram_call (emptyMatchCode_spec I.txt (hw.of_le (by omega)) _ (by wram_simp) (by wram_simp)
      (by wram_simp) (by wram_simp [hp0, Nat.two_mul, Nat.add_assoc]) htxt0)
      with y ⟨hy_out_list, hlen_eq, hy_out, hy_txt⟩
    rw [← hpnil] at hy_out_list hlen_eq
    have hy_out' : y.regs out = 3 + 2 * (I.pat.length + I.txt.length) := by
      rw [hy_out, hp0, Nat.zero_add]
    refine ⟨by omega, hy_out_list, hy_out', ?_, ?_, by simpa only [hp0, Nat.add_zero] using hy_txt⟩
    · rw [hy_out', hlen_eq]
      fits
    · rw [hpnil]
      exact Block.holdsList_nil _ _

/-- `matchProgram` computes `zMatches I.pat I.txt` in `39 * |I.pat| + 50 * |I.txt| + 23`
instructions on every fitting `PatternTextInput` at every word width fitting
`2 * |I.pat| + 3 * |I.txt| + 4`. -/
theorem matchProgram_computesListInTime :
    matchProgram.ComputesListInTime (fun _ (I : PatternTextInput) => I.encode)
      (fun I _ => 39 * I.pat.length + 50 * I.txt.length + 23)
      (fun I w => Fits w (2 * I.pat.length + 3 * I.txt.length + 4))
      (fun I => zMatches I.pat I.txt) :=
  matchCode.computesListInTime_program out fun I _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _, _⟩ := matchCode_exec I hw
    exact ⟨y, hexec, hout, hfit⟩

/-- `matchProgram` computes `KMP.kmpMatchesList I.pat I.txt` in `39 * |I.pat| + 50 * |I.txt| + 23`
instructions on every fitting `PatternTextInput` at every word width fitting
`2 * |I.pat| + 3 * |I.txt| + 4`. -/
theorem matchProgram_computesKmpMatchesInTime :
    matchProgram.ComputesListInTime (fun _ (I : PatternTextInput) => I.encode)
      (fun I _ => 39 * I.pat.length + 50 * I.txt.length + 23)
      (fun I w => Fits w (2 * I.pat.length + 3 * I.txt.length + 4))
      (fun I => KMP.kmpMatchesList I.pat I.txt) := by
  simpa only [funext fun I : PatternTextInput => zMatches_eq_kmpMatchesList I.pat I.txt] using
    matchProgram_computesListInTime

end Cslib.Algorithms.WordRAM.ZFunction
