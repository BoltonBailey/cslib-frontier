/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordStream
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Native verification of all processor preorders

Each processor receives the same number of literal six-word records. A fixed loop checks
the processors in physical order, reusing the private pending-node stack. A rejected row
ends the loop. On success every processor contributes one complete ordered parse.

## Main definitions

* `Controller` keeps the scan state, input pointer and remaining processor count.
* `check` runs the loop from the state supplied by `initial`.

## Main results

* `exec` relates the final verdict to parsing each processor stream and bounds the clock.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal.Forest

open Cslib.WordRAM

/-- Registers shared by successive processor calls. -/
structure Controller where
  /-- Local registers and shared memory of the single-tree scanner. -/
  inner : State
  /-- Start of the next processor's six-word record array. -/
  ptr : ℕ
  /-- Number of processors still to be checked. -/
  count : ℕ

/-- Extend the traversal bank with the current input pointer, processor count, row count,
processor stride, and the base of the common stack scratch region. -/
@[expose] def Controller.data (x : Controller) (m s n k stack : ℕ) : Data 25 :=
  ⟨fun i => Fin.addCases (x.inner.data m s n).regs ![x.ptr, x.count, k, 6 * k, stack] i,
    x.inner.mem⟩

private def bank (i : Fin 20) : Fin 25 := Fin.castAdd 5 i

private def prep : Code .exact 25 := .seq (.op (.copy 16 20)) <|
  .seq (.op (.copy 17 22)) (.op (.copy 14 24))

private def prepared (x : Controller) (k stack : ℕ) : State :=
  { x.inner with cursor := x.ptr, remaining := k, base := stack}

private theorem prep_exec {w m s n k stack : ℕ} (x : Controller) :
    Exec w prep (x.data m s n k stack)
      (({ x with inner := prepared x k stack }).data m s n k stack) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [prep, Controller.data]
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

private theorem call_exec {w m s n k stack T : ℕ} (x : Controller) (y : State)
    (he : ExecWithin w rootTraversal (x.inner.data m s n) (y.data m s n) T) :
    ExecWithin w (rootTraversal.rename bank) (x.data m s n k stack)
      (({ x with inner := y }).data m s n k stack) T := by
  have hl : (x.data m s n k stack).comap bank = x.inner.data m s n := by
    refine Data.ext (funext fun i => ?_) rfl
    simp only [Data.comap_regs, Controller.data, bank, Fin.addCases_left]
  have hb : Function.Injective bank := Fin.castAdd_injective 20 5
  rw [← hl] at he
  convert he.rename hb using 2
  refine Data.ext (funext (Fin.addCases (m := 20) (n := 5) ?_ ?_)) rfl
  · intro j
    erw [Data.extend_regs_of_eq hb _ _ j _ rfl]
    simp [Controller.data]
  · intro j
    erw [Data.extend_regs_of_forall_ne (f := bank) _ _ (Fin.natAdd 20 j)
      (fun u => Fin.castAdd_ne_natAdd u j)]
    simp [Controller.data]

private def advance : Code .exact 25 := .seq (.op (.exactBin .add 20 20 23))
  (.op (.exactBin .sub 21 21 10))

private theorem advance_exec {w m s n k stack : ℕ} (x : Controller) (hp : Fits w (x.ptr + 6 * k))
    (hn : 0 < x.count) (hf : Fits w x.count) :
    Exec w advance (x.data m s n k stack)
      (({ x with ptr := x.ptr + 6 * k, count := x.count - 1 }).data m s n k stack) 2 := by
  have hs := hf.of_le (Nat.sub_le x.count 1)
  refine WP.Exact.exec ?_
  wram_exec [advance, Controller.data, State.data, hp, hn, hs]
  · refine Data.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl
  all_goals assumption

private def abort : Code .exact 25 := .op (.copy 21 9)

private theorem abort_exec {w m s n k stack : ℕ} (x : Controller) :
    Exec w abort (x.data m s n k stack) (({ x with count := 0 }).data m s n k stack) 1 := by
  refine WP.Exact.exec ?_
  wram_exec [abort, Controller.data]
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

private def body : Code .exact 25 := .seq (.seq prep (rootTraversal.rename bank))
  (.branch (.eq 13 9) abort advance)

/-- Check the processors' consecutive parse arrays using a single reusable root stack. -/
def check : Code .exact 25 := .loop (.lt 9 21) body

/-- Whether the actual words of a processor decode to a complete root parse. -/
private def accepted (m s n : ℕ) (xs : List (Fin 6 → ℕ)) : Bool :=
  decide ((xs.mapM (decode m s n)).bind (scan [⟨n, Fin.last s⟩]) = some [])

/-- Sequential verification of a rectangular array of processor certificates. The same
scratch stack is reused for all processors, and every address outside it is preserved. -/
private theorem check_exec {m s n w k stack : ℕ} (rows : List (List (Fin 6 → ℕ))) (x : Controller)
    (hn : Fits w n) (hs : Fits w s) (hc' : x.count = rows.length)
    (hv : x.inner.verdict = 1) (hw : ∀ xs ∈ rows, xs.length = k)
    (hsrc : ∀ i (hi : i < rows.length),
      Realization.HoldsRecords 6 (x.ptr + 6 * k * i) rows[i] x.inner.mem)
    (hsep : x.ptr + 6 * k * rows.length ≤ stack) (hcap : Fits w (stack + 2 * (1 + k))) :
    ∃ y : Controller, ExecWithin w check (x.data m s n k stack) (y.data m s n k stack)
        ((54 * k + 21) * rows.length + 2) ∧
      y.inner.verdict = (rows.all (accepted m s n)).toNat ∧
      ∀ a, a < stack ∨ stack + 2 * (1 + k) ≤ a → y.inner.mem a = x.inner.mem a := by
  induction rows generalizing x with
  | nil =>
    have stop : ¬(Cond.lt 9 21).Holds (x.data m s n k stack) := by
      change ¬0 < x.count
      simp [hc']
    exact ⟨x, ExecWithin.loop_exit stop, hv, fun _ _ => rfl⟩
  | cons xs rows ih =>
    simp only [List.forall_mem_cons] at hw
    simp only [List.length_cons, Nat.mul_succ] at hsep hc' ⊢
    have pos : 0 < x.count := hc' ▸ Nat.succ_pos _
    have hgo : (Cond.lt 9 21).Holds (x.data m s n k stack) := pos
    let q := prepared x k stack
    have src : Realization.HoldsRecords 6 q.cursor xs q.mem := by
      have first := hsrc 0 (by simp)
      rw [Nat.mul_zero, Nat.add_zero] at first
      exact first
    have room : x.ptr + 6 * k ≤ stack := by omega
    obtain ⟨inner, e, v, frame⟩ := rootTraversal_exec (m := m) xs q hw.1.symm hs hn src
      (by simpa [q, prepared, hw.1] using room) (by simpa [q, prepared, hw.1] using hcap)
    rw [hw.1] at e frame
    have verdict : inner.verdict = (accepted m s n xs).toNat := v
    let z := { x with inner }
    have start : ExecWithin w (.seq prep (rootTraversal.rename bank))
        (x.data m s n k stack) (z.data m s n k stack) (3 + (54 * k + 12)) :=
      (prep_exec x).within.seq (call_exec _ _ e)
    cases ok : accepted m s n xs with
    | false =>
      have hv' : inner.verdict = 0 := by simpa [ok] using verdict
      let u := { z with count := 0 }
      have he := start.seq (ExecWithin.branch_pos (cond := .eq 13 9)
        (x := z.data m s n k stack) (neg := advance) hv' (abort_exec z).within)
      have hx : ExecWithin w check (u.data m s n k stack) (u.data m s n k stack) 2 :=
        ExecWithin.loop_exit (show ¬(0 < (0 : ℕ)) by decide)
      exact ⟨u, (ExecWithin.loop_iter hgo he hx).mono (by omega),
        by simpa [ok] using hv', frame⟩
    | true =>
      have hv' : inner.verdict = 1 := by simpa [ok] using verdict
      have hk : 0 < k := by
        cases xs with
        | nil => simp [accepted, scan] at ok
        | cons => simp [← hw.1]
      have fit : Fits w x.count := by
        have := Nat.mul_le_mul_right rows.length (by omega : 1 ≤ 6 * k)
        fits
      let u := { z with ptr := x.ptr + 6 * k, count := x.count - 1 }
      have hfit : Fits w (x.ptr + 6 * k) := by fits
      have he := start.seq (ExecWithin.branch_neg (cond := .eq 13 9)
        (x := z.data m s n k stack) (pos := abort) (show inner.verdict ≠ 0 by omega)
        (advance_exec z hfit pos fit).within)
      have sep : u.ptr + 6 * k * rows.length ≤ stack := by
        change x.ptr + 6 * k + _ ≤ stack
        omega
      have src' (i : ℕ) (hi : i < rows.length) :
          Realization.HoldsRecords 6 (u.ptr + 6 * k * i) rows[i] u.inner.mem := by
        have r := hsrc (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ, Nat.mul_succ, ← Nat.add_assoc] at r
        refine Realization.HoldsRecords.congr (fun a _ ha => frame a (Or.inl ?_)) ?_
        · have ht := Nat.mul_le_mul_left (6 * k) (Nat.succ_le_of_lt hi)
          rw [Nat.mul_succ] at ht
          change a < stack
          rw [hw.2 _ (List.getElem_mem hi)] at ha
          omega
        · simpa only [q, prepared, u, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using r
      obtain ⟨y, ey, hy, hm⟩ := ih u (by simp [u, hc']) hv' hw.2 src' sep
      exact ⟨y, (ExecWithin.loop_iter hgo he ey).mono (by omega),
        by simpa [ok] using hy, fun a ha => (hm a ha).trans (frame a ha)⟩

/-- The initial state of the batched verifier. The controller starts at the input pointer
with `p` processors remaining. Each iteration initializes the next root. -/
@[expose] def initial (src p : ℕ) (mem : ℕ → ℕ) : Controller :=
  ⟨⟨fun _ => 0, 0, 0, 1, 0, 0, 0, 0, 0, mem⟩, src, p⟩

/-- A flat rectangular memory image is checked by one native program. Its verdict is one
exactly when every physical processor stream encodes a complete root parse. -/
theorem exec {m s n w p k src stack : ℕ} (rows : Fin p → Fin k → Fin 6 → ℕ)
    (mem : ℕ → ℕ)
    (hn : Fits w n) (hs : Fits w s)
    (hsrc : ∀ i j f, mem (src + i.val * (6 * k) + 6 * j.val + f.val) = rows i j f)
    (hsep : src + 6 * k * p ≤ stack) (hcap : Fits w (stack + 2 * (1 + k))) :
    ∃ y : Controller, ExecWithin w check ((initial src p mem).data m s n k stack)
        (y.data m s n k stack) ((54 * k + 21) * p + 2) ∧ y.inner.verdict ≤ 1 ∧
      (y.inner.verdict = 1 ↔
        ∀ i, scanWords m s n [⟨n, Fin.last s⟩] (List.ofFn (rows i)) = some []) ∧
      ∀ a, a < stack ∨ stack + 2 * (1 + k) ≤ a → y.inner.mem a = mem a := by
  let rs := List.ofFn (fun i => List.ofFn (rows i))
  have hl : rs.length = p := List.length_ofFn
  have hw (xs : List (Fin 6 → ℕ)) (hx : xs ∈ rs) : xs.length = k := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact List.length_ofFn
  have src' (i : ℕ) (hi : i < rs.length) :
      Realization.HoldsRecords 6 (src + 6 * k * i) rs[i] mem := by
    have hi' : i < p := hl ▸ hi
    intro j hj f
    have hrow : rs[i] = List.ofFn (rows ⟨i, hi'⟩) := by simp [rs]
    have hj' : j < k := by simpa only [hrow, List.length_ofFn] using hj
    rw [getElem_congr_coll (i := j) hrow, List.getElem_ofFn, Nat.mul_comm (6 * k) i]
    exact hsrc ⟨i, hi'⟩ ⟨j, hj'⟩ f
  obtain ⟨y, e, v, frame⟩ := check_exec (m := m) rs (initial src p mem) hn hs hl.symm
    rfl hw src' (hl.symm ▸ hsep) hcap
  rw [hl] at e
  refine ⟨y, e, v ▸ Bool.toNat_le _, ?_, frame⟩
  rw [v]
  simp [rs, accepted, scanWords_eq, List.all_eq_true]

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal.Forest
