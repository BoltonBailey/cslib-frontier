/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
public import CslibFrontier.Algorithms.WordRAM.LRAT.Steps
import Mathlib.Data.List.MinMax

/-!
# An LRUP (RUP-only LRAT) checker on the word RAM: correctness and running time

This file proves the main theorem about the word-RAM **LRUP (RUP-only LRAT)** checker
(`Cslib.Algorithms.WordRAM.LRAT.program`): on the input `encode φ cert` it halts with output `1`
exactly when `Cslib.Logic.PL.CNF.checkLRUP φ cert = true`, and otherwise with `0`, within
`60 L + 20 W + 21` instructions, where `L` is the length of the input and `W` is the total length
of the clauses that the hints of the certificate name (`Cslib.Algorithms.WordRAM.LRAT.certWork`).
It checks the RUP-only fragment of LRAT and rejects RAT steps (full LRAT with RAT steps
`CNF.checkLRATRat` is not checked here). Since each hint names a clause of the database, `W` is at
most the number of hints times the length of the longest clause of the database, so the run also
takes at most `80 (F + C · max 1 w) + 81` instructions, where `F` and `C` are the numbers of words
encoding the formula and the certificate, and `w` is that width. The certificate is measured in
encoded words: a RAT step, which the checker rejects, is encoded by its tag alone, however large
its contents.

## Main definitions

* `Cslib.Algorithms.WordRAM.LRAT.certWork`: the total length of the hinted clauses.
* `Cslib.Algorithms.WordRAM.LRAT.dbWidth`: the length of the longest clause of the formula or of a
  RUP step, which bounds every clause of the database.

## Main results

* `Cslib.Algorithms.WordRAM.LRAT.program_spec`: correctness against `CNF.checkLRUP` and the
  instruction bound.
* `Cslib.Algorithms.WordRAM.LRAT.program_spec_dbWidth`: correctness and the coarser bound
  `80 (F + C · max 1 w) + 81`.
* `Cslib.Algorithms.WordRAM.LRAT.certWork_le`,
  `Cslib.Algorithms.WordRAM.LRAT.lrupHintCount_le_length_stepWords`: the hinted clauses have total
  length at most `lrupHintCount · dbWidth`, and there are at most as many hints as words encoding
  the certificate.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.LRAT

open Cslib.WordRAM Cslib.WordRAM.Block Cslib.Logic.PL Cslib.Algorithms.WordRAM.ClauseCode Reg
open Std.Tactic.BVDecide (LRAT.IntAction)

/-! ### The database of the formula -/

/-- The numbered clauses of `ψ`, numbered from `j`. -/
def numbered (ψ : CNF ℕ) (j : ℕ) : List (ℕ × Clause ℕ) := (ψ.zipIdx j).map fun e => (e.2, e.1)

theorem numbered_append (ψ ψ' : CNF ℕ) (j : ℕ) :
    numbered (ψ ++ ψ') j = numbered ψ j ++ numbered ψ' (j + ψ.length) := by
  simp [numbered, List.zipIdx_append]

theorem numbered_singleton (c : Clause ℕ) (j : ℕ) : numbered [c] j = [(j, c)] := rfl

theorem fst_lt_of_mem_numbered {ψ : CNF ℕ} {j : ℕ} {e : ℕ × Clause ℕ} (he : e ∈ numbered ψ j) :
    e.1 < j + ψ.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  simp only [numbered, List.length_map, List.length_zipIdx] at hi
  simpa [numbered] using Nat.add_lt_add_left hi j

/-- The database `checkLRUP` starts from. -/
theorem zipIdx_map_eq_numbered (φ : CNF ℕ) :
    φ.zipIdx.map (fun e => (e.2 + 1, e.1)) = numbered φ 1 := by
  refine List.ext_getElem (by simp [numbered]) fun i _ _ => ?_
  simp [numbered, Nat.add_comm]

theorem map_snd_numbered (ψ : CNF ℕ) (j : ℕ) : (numbered ψ j).map Prod.snd = ψ :=
  List.ext_getElem (by simp [numbered]) fun _ _ _ => by simp [numbered]

theorem snd_mem_of_mem_numbered {ψ : CNF ℕ} {j : ℕ} {e : ℕ × Clause ℕ} (he : e ∈ numbered ψ j) :
    e.2 ∈ ψ := by
  rw [← map_snd_numbered ψ j]; exact List.mem_map_of_mem he

/-- Recording the address `a` of the encoding of `c` under a new number `i` appends `(i, c)` to
the database. -/
theorem TableAt.snoc {mem : ℕ → ℕ} {T : ℕ} {db : List (ℕ × Clause ℕ)} (h : TableAt mem T db)
    (i : ℕ) (c : Clause ℕ) (hi : db.find? (·.1 == i) = none) (a : ℕ) (ha : 0 < a)
    (haT : a + c.length + 1 ≤ T) (hc : HoldsList a (encodeClause c) mem) :
    TableAt (Function.update mem (tcell T i) a) T (db ++ [(i, c)]) := by
  have hfr {x : ℕ} {cl : Clause ℕ} (hlt : x + cl.length + 1 ≤ T)
      (hl : HoldsList x (encodeClause cl) mem) :
      HoldsList x (encodeClause cl) (Function.update mem (tcell T i) a) :=
    hl.frame fun b _ hb => Function.update_of_ne (by
      simp only [tcell, encodeClause, encodeClauseBy, List.length_cons, List.length_map] at hb ⊢
      omega) _ _
  intro j
  rcases eq_or_ne i j with rfl | hj
  · refine ⟨fun hn => by simp [List.find?_append, hi] at hn, fun e he => ?_⟩
    obtain rfl : (i, c) = e := by simpa [List.find?_append, hi] using he
    simpa only [Function.update_self] using ⟨ha, haT, hfr haT hc⟩
  · have hfind : (db ++ [(i, c)]).find? (·.1 == j) = db.find? (·.1 == j) := by
      simp [List.find?_append, hj]
    rw [hfind, Function.update_of_ne (by simp only [tcell]; omega)]
    exact ⟨(h j).1, fun e he => ((h j).2 e he).imp_right fun ⟨hlt, hl⟩ => ⟨hlt, hfr hlt hl⟩⟩

/-! ### Loading the formula -/

section Specs

variable {w : ℕ}

/-- **The loading loop** records the clauses `ψ` at `ptr` under the numbers that follow the
clauses `done` already recorded. -/
theorem loadLoop_spec (done ψ : CNF ℕ) (x : Data 28) (M T : ℕ)
    (hone : x.regs one = 1) (hT : x.regs tbase = T) (hn : x.regs nCl = done.length + ψ.length)
    (hcnt : x.regs cnt = done.length) (hid : x.regs Reg.id = done.length + 1)
    (hl : HoldsList (x.regs ptr) (ψ.flatMap encodeClause) x.mem)
    (hpT : x.regs ptr + (ψ.flatMap encodeClause).length ≤ T) (hp1 : 1 ≤ x.regs ptr)
    (htab : TableAt x.mem T (numbered done 1)) (hfr : Fresh x.mem T 1)
    (hnM : done.length + ψ.length + 1 ≤ M) (hw : Fits w (T + 2 * M + 2)) :
    ∃ y, ExecWithin w loadLoop x y (10 * ψ.length + 2) ∧
      y.regs ptr = x.regs ptr + (ψ.flatMap encodeClause).length ∧
      TableAt y.mem T (numbered (done ++ ψ) 1) ∧ Fresh y.mem T 1 ∧
      ∀ a < T, y.mem a = x.mem a := by
  induction ψ generalizing done x with
  | nil =>
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by omega), by simp, by simpa using htab, hfr,
      fun _ _ => rfl⟩
    simp [Cond.holds_lt, hn, hcnt]
  | cons c ψ ih =>
    simp only [List.length_cons] at hn hnM
    simp only [List.flatMap_cons, List.length_append, encodeClause, encodeClauseBy,
      List.length_cons, List.length_map] at hpT
    have hc : (Cond.lt cnt nCl).Holds x := by simp only [Cond.holds_lt, hn, hcnt]; omega
    rw [List.flatMap_cons] at hl
    obtain ⟨hcl, hrest⟩ := holdsList_append_iff.mp hl
    obtain ⟨hlen, -⟩ := holdsList_cons_iff.mp hcl
    simp only [encodeClause, encodeClauseBy, List.length_cons, List.length_map] at hrest
    have hnone : (numbered done 1).find? (·.1 == done.length + 1) = none :=
      List.find?_eq_none.mpr fun _ he => by
        simpa [Nat.add_comm] using (fst_lt_of_mem_numbered he).ne
    have htab' := htab.snoc (done.length + 1) c hnone (x.regs ptr) (by omega) (by omega) hcl
    have hdone : (done ++ [c]).length = done.length + 1 := by simp
    refine WP.exists_execWithin (WP.loop_iter hc ?_)
    wram_exec [loadBody, hid, hT, hone, hlen, hcnt]
    wram_call (ih (done ++ [c]) _) [hone, hT, hn, hdone, hfr.of_tcell _ _, hw]
      with z ⟨hzp, hztab, hzfr, hzm⟩
    · wram_simp at hzp hzm
      exact ⟨by simp only [List.length_cons]; omega,
        by rw [hzp]; simp [encodeClause, encodeClauseBy]; omega,
        by simpa using hztab, hzfr, by mem_frame⟩
    · wram_simp
      simpa [Nat.add_assoc, Nat.add_comm] using
        (hrest.frame fun a _ _ => Function.update_of_ne (by omega) _ _)
    · wram_simp
      rw [numbered_append, numbered_singleton]
      simpa [Nat.add_comm] using htab'

end Specs

/-! ### The checker -/

/-- The total length of the clauses that the hints of `cert` name, in the database of each
step. -/
def certWork (φ : CNF ℕ) (cert : Array LRAT.IntAction) : ℕ :=
  stepsWork (φ.zipIdx.map fun e => (e.2 + 1, e.1)) cert.toList

/-- The word size the checker needs on the input `encode φ cert`: the input's addresses, and
twice its largest word, fit. -/
def wordBound (φ : CNF ℕ) (cert : Array LRAT.IntAction) : ℕ :=
  (encode φ cert).length + 2 * (encode φ cert).foldr max 0 + 5

theorem length_le_length_flatMap_encodeClause (ψ : CNF ℕ) :
    ψ.length ≤ (ψ.flatMap encodeClause).length := by
  induction ψ with
  | nil => simp
  | cons c ψ ih => simp [encodeClause, encodeClauseBy]; omega

section Specs

variable {w : ℕ}

/-- **The LRUP (RUP-only LRAT) checker** leaves `checkLRUP φ cert` in `out`, within
`60 L + 20 W + 20` instructions on an input of length `L` whose hinted clauses have total length
`W`. -/
theorem checker_spec (φ : CNF ℕ) (cert : Array LRAT.IntAction)
    (hw : Fits w (wordBound φ cert)) :
    ∃ y, ExecWithin w checker (Data.init (encode φ cert)) y
        (60 * (encode φ cert).length + 20 * certWork φ cert + 20) ∧
      y.regs out = (CNF.checkLRUP φ cert).toNat := by
  set input := encode φ cert with hinput
  set L := input.length
  set T := L + 1
  set M := input.foldr max 0 + 1
  have hM : ∀ v ∈ input, v + 1 ≤ M := fun v hv => by have := List.le_max_of_le' 0 hv le_rfl; omega
  have hw' : Fits w (T + 2 * M + 2) := hw.of_le (by simp only [wordBound, T, M, L, hinput]; omega)
  set F := φ.flatMap encodeClause
  set C := cert.toList.flatMap encodeAction
  have hinputeq : input = φ.length :: (F ++ C) := rfl
  have hL : L = 1 + F.length + C.length := by simp [L, hinputeq]; omega
  have hzeroT (a : ℕ) (ha : T ≤ a) : (Data.init input : Data 28).mem a = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      Option.getD_none]
  have hFC : HoldsList 2 (F ++ C) (Data.init input : Data 28).mem := fun i => by
    change (Data.init input : Data 28).mem (2 + i.val) = (F ++ C)[i.val]
    rw [Nat.add_comm 2 i.val, Data.init_mem_succ]
    simp [hinputeq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
  obtain ⟨hF, hC⟩ := holdsList_append_iff.mp hFC
  have hm1 : (Data.init input : Data 28).mem 1 = φ.length := by
    simp [Data.init_mem_succ, hinputeq]
  have hφM : φ.length + 1 ≤ M := hM _ (by simp [hinputeq])
  have hFl : (List.flatMap encodeClause φ).length = F.length := rfl
  have hLl : input.length = L := rfl
  have hSW : (stepWords cert.toList).length = C.length := rfl
  refine WP.exists_execWithin ?_
  wram_exec [checker, setup, Data.init_regs, Data.init_mem_zero, hm1]
  wram_call (loadLoop_spec (w := w) [] φ _ M T)
    [List.length_nil, hFl, hLl, hF, hφM, hw']
    with y ⟨hyp, hytab, hyfr, hym⟩
  · wram_simp at hyp hym
    simp only [List.nil_append] at hytab
    rw [hFl] at hyp
    have hinv : StepInv w M T 1 (numbered φ 1) y :=
      ⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame,
        by regs_frame, by regs_frame, by regs_frame, hytab, hyfr,
        fun e he l hl => hM _ (hinputeq ▸ List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨e.2, snd_mem_of_mem_numbered he,
            List.mem_cons_of_mem _ (List.mem_map_of_mem hl)⟩))),
        hw', by rw [hyp]; omega⟩
    wram_call (stepLoop_spec (w := w) cert.toList (numbered φ 1) y M T 1) [hinv, hyp, hSW]
      with z hzo
    · refine ⟨?_, by rw [hzo, CNF.checkLRUP, CNF.lratDB, zipIdx_map_eq_numbered]⟩
      have := length_le_length_flatMap_encodeClause φ
      simp only [certWork, zipIdx_map_eq_numbered]; omega
    · rw [hyp]; exact hC.frame fun a _ _ => hym a (by omega)
    · exact fun v hv => hM v (hinputeq ▸ List.mem_cons_of_mem _ (List.mem_append_right _ hv))
  · wram_simp
    exact fun i => ⟨fun _ => hzeroT _ (by simp only [tcell]; omega),
      fun e he => by simp [numbered] at he⟩
  · wram_simp; exact fun c => by rw [hzeroT _ (by simp only [acell]; omega)]; omega

end Specs

/-- **The LRUP (RUP-only LRAT) checker on the word RAM.** At any word size `w` that fits
`wordBound φ cert`, the program run on the input `encode φ cert` of length `L` halts with output
`1` when `checkLRUP φ cert = true` and `0` otherwise, after at most `60 L + 20 W + 21`
instructions, where `W = certWork φ cert` is the total length of the clauses that the hints of
`cert` name. RAT steps are rejected. -/
theorem program_spec (φ : CNF ℕ) (cert : Array LRAT.IntAction) {w : ℕ}
    (hw : Fits w (wordBound φ cert)) :
    ∃ n ≤ 60 * (encode φ cert).length + 20 * certWork φ cert + 21,
      Executes w program (State.init (encode φ cert)) (CNF.checkLRUP φ cert).toNat n := by
  obtain ⟨y, ⟨n, hn, he⟩, hy⟩ := checker_spec φ cert hw
  exact ⟨n + 1, by omega, hy ▸ he.executes out⟩

/-! ### The bound in terms of the certificate size and the clause width -/

/-- The length of the longest clause of `φ` or of a RUP step of `cert`: every clause of every
database that `checkLRUP φ cert` reads has at most this length. -/
def dbWidth (φ : CNF ℕ) (cert : Array LRAT.IntAction) : ℕ :=
  ((φ ++ cert.toList.filterMap fun
    | .addRup _ c _ => some (Clause.ofDIMACS c.toList)
    | _ => none).map List.length).foldr max 0

/-- **Each hint costs at most the width**: hints naming clauses of length at most `W` name
clauses of total length at most `W` per hint. -/
private theorem hintsWork_le {db : List (ℕ × Clause ℕ)} {W : ℕ} (hdb : ∀ e ∈ db, e.2.length ≤ W)
    (hs : List ℕ) : hintsWork db hs ≤ hs.length * W := by
  simpa [hintsWork] using List.sum_le_length_nsmul (hs.map (hintLen db)) W
    (List.forall_mem_map.2 fun h _ => by
      unfold hintLen
      cases he : db.find? (·.1 == h) with
      | none => simp
      | some e => simpa using hdb e (List.mem_of_find?_eq_some he))

/-- **The hinted clauses are bounded by the hints and the width**: they have total length at most
the number of RUP/empty hints (`Cslib.Logic.PL.CNF.lrupHintCount`) times `dbWidth φ cert`. -/
theorem certWork_le (φ : CNF ℕ) (cert : Array LRAT.IntAction) :
    certWork φ cert ≤ CNF.lrupHintCount cert.toList * dbWidth φ cert := by
  let W := dbWidth φ cert
  have hφ : ∀ c ∈ φ, c.length ≤ W := fun c hc =>
    List.le_max_of_le' 0 (List.mem_map_of_mem (List.mem_append_left _ hc)) le_rfl
  have hadd : ∀ i c hints, (.addRup i c hints : LRAT.IntAction) ∈ cert.toList →
      (Clause.ofDIMACS c.toList).length ≤ W := fun i c hints h =>
    List.le_max_of_le' 0 (List.mem_map_of_mem (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨_, h, rfl⟩))) le_rfl
  rcases cert with ⟨l⟩
  suffices ∀ (db : List (ℕ × Clause ℕ)) (l' : List LRAT.IntAction), (∀ e ∈ db, e.2.length ≤ W) →
      (∀ i c hints, (.addRup i c hints : LRAT.IntAction) ∈ l' →
        (Clause.ofDIMACS c.toList).length ≤ W) →
      stepsWork db l' ≤ CNF.lrupHintCount l' * W from
    this _ l (fun e he => hφ _ (snd_mem_of_mem_numbered (zipIdx_map_eq_numbered φ ▸ he))) hadd
  intro db l' hdb hl'
  induction l' generalizing db with
  | nil => simp [stepsWork, CNF.lrupHintCount]
  | cons a rest ih =>
    have ih' := fun db hdb => ih db hdb fun i c hints h => hl' i c hints (List.mem_cons_of_mem _ h)
    cases a with
    | addEmpty _ hints =>
      simpa only [stepsWork, CNF.lrupHintCount, Array.length_toList] using
        (hintsWork_le hdb hints.toList).trans (Nat.mul_le_mul_right W (Nat.le_add_right _ _))
    | addRup i c hints =>
      simpa only [stepsWork, CNF.lrupHintCount, Array.length_toList, Nat.add_mul] using
        Nat.add_le_add (hintsWork_le hdb hints.toList)
          (ih' _ (List.forall_mem_cons.mpr ⟨hl' i c hints List.mem_cons_self, hdb⟩))
    | addRat => simp [stepsWork]
    | del ids =>
      simpa [stepsWork, CNF.lrupHintCount] using
        ih' (db.filter fun e => !ids.toList.contains e.1) fun e he =>
          hdb e (List.mem_filter.mp he).1

/-- **The hints are part of the certificate**: there are at most as many as the words encoding
`cert`. -/
theorem lrupHintCount_le_length_stepWords (cert : List LRAT.IntAction) :
    CNF.lrupHintCount cert ≤ (stepWords cert).length := by
  induction cert with
  | nil => simp [CNF.lrupHintCount]
  | cons a rest ih =>
    simp only [stepWords, List.flatMap_cons, List.length_append] at ih ⊢
    cases a <;>
      simp only [CNF.lrupHintCount, encodeAction, encodeNums, List.length_cons, List.length_append,
        Array.length_toList] <;> omega

/-- **The LRUP (RUP-only LRAT) checker on the word RAM, in terms of the formula, the certificate
and the clause width.** At any word size `w` that fits `wordBound φ cert`, the program run on the
input `encode φ cert` halts with output `1` when `checkLRUP φ cert = true` and `0` otherwise,
after at most `80 (F + C · max 1 W) + 81` instructions, where `F` and `C` are the numbers of words
encoding `φ` and `cert`, and `W = dbWidth φ cert` bounds the length of every clause in the
database. The `max 1` keeps the certificate term when `W = 0`: every step is read even when no
clause is. RAT steps are rejected. -/
theorem program_spec_dbWidth (φ : CNF ℕ) (cert : Array LRAT.IntAction) {w : ℕ}
    (hw : Fits w (wordBound φ cert)) :
    ∃ n ≤ 80 * ((φ.flatMap encodeClause).length +
        (stepWords cert.toList).length * max 1 (dbWidth φ cert)) + 81,
      Executes w program (State.init (encode φ cert)) (CNF.checkLRUP φ cert).toNat n := by
  obtain ⟨n, hn, he⟩ := program_spec φ cert hw
  refine ⟨n, ?_, he⟩
  rw [encode, ← stepWords, List.length_cons, List.length_append] at hn
  have hW := (certWork_le φ cert).trans <| Nat.mul_le_mul
    (lrupHintCount_le_length_stepWords cert.toList) (le_max_right 1 (dbWidth φ cert))
  have hC := Nat.le_mul_of_pos_right (stepWords cert.toList).length
    (lt_of_lt_of_le Nat.one_pos (le_max_left 1 (dbWidth φ cert)))
  generalize (stepWords cert.toList).length * max 1 (dbWidth φ cert) = k at hW hC ⊢
  omega

end Cslib.Algorithms.WordRAM.LRAT

end
