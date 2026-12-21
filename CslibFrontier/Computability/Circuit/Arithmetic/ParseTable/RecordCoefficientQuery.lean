/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddressStream
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordLeafBatch
import CslibFrontier.Computability.WordRAM.ArrayCompare
import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Tactic.Fits
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordRectangle

/-!
# Native coefficient query on validated processor records

The leaf pass checks the signed wiring before touching the shared parameter counters. A successful
leaf pass triggers the reset, the global tally, and a read-only comparison with the query vector.
The resulting shared counters remain available for evaluating the compressor monomial.

## Main results

* `initial_fits` bounds the initial registers of all four stages.
* `exec` gives the verdict, the retained counts and the memory outside the workspaces.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.CoefficientQuery

open Cslib.WordRAM

/-- Physical bases of the read-only inputs and the three workspaces. -/
structure Layout where
  /-- Rectangular six-word record array. -/
  records : ℕ
  /-- Contiguous `n`-cell word for each processor. -/
  wires : ℕ
  /-- Dense exponent query in mixed-radix parameter order. -/
  query : ℕ
  /-- Private leaf counters, reused for each processor. -/
  leaves : ℕ
  /-- Address stream written by the global parameter tally. -/
  addresses : ℕ
  /-- Shared parameter counters in mixed-radix order. -/
  parameters : ℕ

/-- Every input is below the three disjoint write intervals, and the final endpoint fits. -/
structure Layout.Valid (L : Layout) (w s n rows p : ℕ) : Prop where
  /-- The raw records precede the leaf scratch. -/
  records_le : L.records + p * (6 * rows) ≤ L.leaves
  /-- The signed wiring precedes the leaf scratch. -/
  wires_le : L.wires + p * n ≤ L.leaves
  /-- The complete dense query precedes the leaf scratch. -/
  query_le : L.query + counterSpan (n * 2) s n ≤ L.leaves
  /-- The leaf scratch ends before the address stream. -/
  leaves_le : L.leaves + n * 2 ≤ L.addresses
  /-- The complete address stream ends before the parameter bank. -/
  addresses_le : L.addresses + p * rows ≤ L.parameters
  /-- The entire parameter interval fits the word width. -/
  end_fits : Fits w (L.parameters + counterSpan (n * 2) s n)
  /-- The loop counter can store the number of processors. -/
  processors_fits : Fits w p

-- One six-word record, one wire and six query cells precede the three workspaces.
example : Layout.Valid ⟨0, 6, 7, 13, 15, 16⟩ 5 0 1 1 1 := by
  constructor <;> decide

private abbrev low (r s : ℕ) (i : Fin r) : Fin (r + s) := Fin.castAdd s i
private abbrev high (r s : ℕ) (i : Fin s) : Fin (r + s) := Fin.natAdd r i

private def withMem {r : ℕ} (a : Data r) (mem : ℕ → ℕ) : Data r := ⟨a.regs, mem⟩

private theorem join_low {r s : ℕ} (a : Data r) (b : Data s) :
    (a.banks b.regs).comap (low r s) = a :=
  Data.ext (funext fun _ => by simp only [Data.comap_regs, Data.banks, Fin.addCases_left]) rfl

private theorem join_high {r s : ℕ} (a : Data r) (b : Data s) :
    (a.banks b.regs).comap (high r s) = withMem b a.mem :=
  Data.ext (funext fun _ => by
    simp only [Data.comap_regs, Data.banks, withMem, Fin.addCases_right]) rfl

private theorem join_extend_low {r s : ℕ} (a a' : Data r) (b : Data s) :
    a'.extend (low r s) (a.banks b.regs) = a'.banks b.regs := by
  refine Data.ext (funext (Fin.addCases (m := r) (n := s) (fun j => ?_) (fun j => ?_))) rfl
  · rw [Data.extend_regs_of_eq (Fin.castAdd_injective r s) _ _ j _ rfl]
    simp only [Data.banks, Fin.addCases_left]
  · rw [Data.extend_regs_of_forall_ne a' _ _]
    · simp only [Data.banks, Fin.addCases_right]
    · intro k
      exact Fin.castAdd_ne_natAdd k j

private theorem join_fits {r s w : ℕ} (a : Data r) (b : Data s)
    (ha : ∀ i, Fits w (a.regs i)) (hb : ∀ i, Fits w (b.regs i)) (i : Fin (r + s)) :
    Fits w ((a.banks b.regs).regs i) :=
  Fin.addCases (m := r) (n := s) (motive := fun j => Fits w ((a.banks b.regs).regs j))
    (by simpa only [Data.banks, Fin.addCases_left] using ha)
    (by simpa only [Data.banks, Fin.addCases_right] using hb) i

private theorem exec_low {w r s t : ℕ} {c : Code .exact r} {a a' : Data r} (b : Data s)
    (h : ExecWithin w c a a' t) :
    ExecWithin w (c.rename (low r s)) (a.banks b.regs) (a'.banks b.regs) t := by
  rw [← join_low a b] at h
  simpa only [join_extend_low] using h.rename (Fin.castAdd_injective r s)

private theorem exec_high {w r s t : ℕ} {c : Code .exact s} {a : Data r} {b b' : Data s}
    (h : ExecWithin w c (withMem b a.mem) b' t) :
    ExecWithin w (c.rename (high r s)) (a.banks b.regs)
      (b'.extend (high r s) (a.banks b.regs)) t := by
  rw [← join_high a b] at h
  exact h.rename (Fin.natAdd_injective s r)

private def tallyCompare : Code .exact 31 :=
  addressTallyCode.followedBy ArrayCompare.code

private def tailCode : Code .exact 35 :=
  ClearExact.code.followedBy tallyCompare

private abbrev tailReg (i : Fin 8) : Fin 35 := high 4 31 (high 23 8 i)
private abbrev resultReg (i : Fin 8) : Fin 72 := high 37 35 (tailReg i)

/-- The final one-bit query verdict, including the initial wiring check. -/
abbrev verdict : Fin 72 := 67

private def wireTest : Cond 72 := .eq (low 37 35 LeafBatch.verdict) (resultReg 4)
private def reject : Code .exact 72 := .op (.copy verdict (resultReg 5))

/-- One fixed native coefficient query. A failed wiring verdict skips the shared counter banks. -/
def code : Code .exact 72 :=
  .seq (LeafBatch.code.rename (low 37 35)) (.branch wireTest (tailCode.rename (high 37 35)) reject)

private def tallyInput (L : Layout) (s n count : ℕ) (mem : ℕ → ℕ) : Data 31 :=
  (addressTallyInput (n * 2) s n L.records L.addresses L.parameters count mem).banks
    (ArrayCompare.initial L.parameters L.query (counterSpan (n * 2) s n) mem).regs

private def tailInput (L : Layout) (s n count : ℕ) (mem : ℕ → ℕ) : Data 35 :=
  (ClearExact.input L.parameters (counterSpan (n * 2) s n) mem).banks
    (tallyInput L s n count mem).regs

/-- Initialize the independent register banks for the chosen layout and dimensions. -/
def initial (L : Layout) (s n rows p : ℕ) (mem : ℕ → ℕ) : Data 72 :=
  (LeafBatch.initial L.records L.wires L.leaves rows n p mem).banks
    (tailInput L s n (p * rows) mem).regs

/-- The common clock covers the wiring pass, reset, tally and dense comparison. -/
@[expose] def ticks (s n rows p : ℕ) : ℕ :=
  LeafBatch.ticks rows n p + 38 * (p * rows) + 14 * counterSpan (n * 2) s n + 9

private theorem tallyInput_withMem (L : Layout) (s n count : ℕ) (mem mem' : ℕ → ℕ) :
    withMem (tallyInput L s n count mem) mem' = tallyInput L s n count mem' :=
  Data.ext (by
    simp only [tallyInput, withMem, Data.banks,
      addressTallyInput_regs_eq (n * 2) s n L.records L.addresses L.parameters count mem mem']
    rfl)
    (by simp only [withMem, tallyInput, Data.banks, addressTallyInput_mem])

private theorem tailInput_withMem (L : Layout) (s n count : ℕ) (mem mem' : ℕ → ℕ) :
    withMem (tailInput L s n count mem) mem' = tailInput L s n count mem' :=
  Data.ext (by simp only [tailInput, withMem, Data.banks, ClearExact.input,
    ← congrArg Data.regs (tallyInput_withMem L s n count mem mem')]) rfl

/-- The coefficient verifier starts on the caller's current memory. -/
@[simp] theorem initial_mem (L : Layout) (s n rows p : ℕ) (mem : ℕ → ℕ) :
    (initial L s n rows p mem).mem = mem := by rfl

/-- Initial verifier registers can be installed before a preceding memory-only stage. -/
theorem initial_replace_mem (L : Layout) (s n rows p : ℕ) (mem mem' : ℕ → ℕ) :
    (⟨(initial L s n rows p mem).regs, mem'⟩ : Data 72) = initial L s n rows p mem' :=
  Data.ext (by
    simp only [initial, Data.banks, ← congrArg Data.regs
      (tailInput_withMem L s n (p * rows) mem mem'), withMem]
    rfl) (initial_mem ..).symm

private theorem tail_exec {s n w : ℕ} (L : Layout) (xs : List (Param (n * 2) s n))
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ)
    (hrow : L.records + 6 * xs.length ≤ L.addresses)
    (haddr : L.addresses + xs.length ≤ L.parameters)
    (hq : L.query + counterSpan (n * 2) s n ≤ L.addresses)
    (hfit : Fits w (L.parameters + counterSpan (n * 2) s n))
    (hin : ∀ i (hi : i < xs.length) (f : Fin 6), mem (L.records + 6 * i + f.val) = encode xs[i] f)
    (hquery : ∀ a, mem (L.query + (counterIndex (n * 2) s n a).val) = ν a) :
    ∃ y, ExecWithin w tailCode (tailInput L s n xs.length mem) y
        (38 * xs.length + 14 * counterSpan (n * 2) s n + 8) ∧
      (y.regs (tailReg ArrayCompare.verdict) = 1 ↔
        Multiset.toFinsupp (xs : Multiset _) = ν) ∧
      y.regs (tailReg ArrayCompare.verdict) ≤ 1 ∧
      (∀ a, y.mem (L.parameters + (counterIndex (n * 2) s n a).val) =
        Multiset.toFinsupp (xs : Multiset _) a) ∧
      ∀ j, (j < L.addresses ∨ L.addresses + xs.length ≤ j) →
        (j < L.parameters ∨ L.parameters + counterSpan (n * 2) s n ≤ j) →
        y.mem j = mem j := by
  let span := counterSpan (n * 2) s n
  obtain ⟨a, ha, hclear⟩ := ClearExact.exec L.parameters span mem hfit
  have hframe (j : ℕ) (hj : j < L.parameters ∨ L.parameters + span ≤ j) : a.mem j = mem j :=
    hclear ▸ clear_of_not_owns (show ¬(L.parameters ≤ j ∧ j < L.parameters + span) by omega)
  have hinit (j : ℕ) (hj : j < span) : a.mem (L.parameters + j) = 0 :=
    hclear ▸ clear_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  obtain ⟨b, hb, hist, _, frame⟩ := addressTally_exec xs L.records L.addresses L.parameters
    a.mem hrow haddr hfit (fun i hi f => (hframe _ (Or.inl (by omega))).trans (hin i hi f)) hinit
  obtain ⟨c, hc, hm, hbit, hv⟩ := ArrayCompare.exec L.parameters L.query span b.mem hfit (by fits)
  obtain ⟨bc, hbc, ebc⟩ := hb.followedBy hc rfl
  change ExecWithin w tallyCompare (tallyInput L s n xs.length a.mem) bc _ at hbc
  rw [← tallyInput_withMem L s n xs.length mem a.mem] at hbc
  obtain ⟨y, run, hy⟩ := ha.within.followedBy hbc rfl
  have he := (congrArg (fun z => z.comap (high 23 8)) hy).trans ebc
  have hout : y.regs (tailReg ArrayCompare.verdict) = c.regs ArrayCompare.verdict :=
    congrArg (fun z => z.regs ArrayCompare.verdict) he
  have hmem : y.mem = b.mem := (congrArg Data.mem he).trans hm
  have keep (j) hj hk := (frame j hj hk).trans (hframe j hk)
  refine ⟨y, run.mono (by omega), ?_, hout.trans_le hbit, hmem.symm ▸ hist, hmem.symm ▸ keep⟩
  rw [hout, hv]
  let e := counterIndex (n * 2) s n
  have query (i) : b.mem (L.query + (e i).val) = ν i :=
    (keep _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hquery i)
  refine ⟨fun h => Finsupp.ext fun i => ?_, fun h k hk => ?_⟩
  · exact (hist i).symm.trans ((h _ (e i).isLt).trans (query i))
  · obtain ⟨i, hi⟩ := e.surjective ⟨k, hk⟩
    rw [← show (e i).val = k from congrArg Fin.val hi, query, hist, h]

/-- Every canonical processor record stream has exactly the leaves of its supplied word. -/
@[expose] def WiringMatches {s n rows p : ℕ} (records : Fin p → Fin rows → Param (n * 2) s n)
    (words : Fin p → Fin n → Bool) : Prop :=
  ∀ i, inputHistogram (List.ofFn (records i)) = parseExponent (words i)

/-- All initial registers fit at the supplied width, including the fixed six-word stride. -/
theorem initial_fits {w s n rows p : ℕ} (L : Layout) (h : L.Valid w s n rows p)
    (mem : ℕ → ℕ)
    (hstride : Fits w (6 * rows)) (h₆ : Fits w 6) (i : Fin 72) :
    Fits w ((initial L s n rows p mem).regs i) := by
  obtain ⟨hr, hw, hq, hl, ha, hfit, hp⟩ := h
  have hflat : L.records + 6 * (p * rows) ≤ L.addresses := by
    rw [Nat.mul_left_comm 6 p rows]
    omega
  have hbase : Fits w L.parameters := by fits
  have hquery : Fits w L.query := by fits
  have hspan : Fits w (counterSpan (n * 2) s n) := by fits
  have h₀ := fits_zero w
  have h₁ : Fits w 1 := h₆.of_le (by decide)
  refine join_fits (r := 37) (s := 35) _ _ (LeafBatch.initial_fits L.records L.wires L.leaves
    rows n p mem (by omega) (by omega) (by fits)
    hp hstride h₆) (fun j => join_fits (r := 4) (s := 31) _ _ (fun k => by
      fin_cases k <;> first | exact hbase | exact hfit | exact h₀ | exact h₁)
    (fun k => join_fits (r := 23) (s := 8) _ _
      (addressTallyInput_fits _ _ _ _ _ _ _ mem hflat ha hfit)
      (fun k => by
        fin_cases k <;> first | exact hbase | exact hquery | exact hspan | exact h₀ | exact h₁)
      k) j) i

/-- Run the whole coefficient query on the canonical raw rectangle. The computed parameter
counters remain available whenever the wiring passes, including when the exponent query fails.
A failed wiring verdict skips the reset and tally and leaves the parameter bank untouched. -/
theorem exec {w s n rows p : ℕ} (L : Layout) (h : L.Valid w s n rows p)
    (records : Fin p → Fin rows → Param (n * 2) s n) (words : Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ)
    (hin : ∀ (i : Fin p) (j : Fin rows) (f : Fin 6),
      mem (L.records + i.val * (6 * rows) + 6 * j.val + f.val) = encode (records i j) f)
    (hbits : ∀ (i : Fin p) (j : Fin n), mem (L.wires + i.val * n + j.val) = (words i j).toNat)
    (hquery : ∀ a, mem (L.query + (counterIndex (n * 2) s n a).val) = ν a) :
    ∃ y, ExecWithin w code (initial L s n rows p mem) y (ticks s n rows p) ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        WiringMatches records words ∧
          ∑ i, Multiset.toFinsupp (List.ofFn (records i) : Multiset _) = ν) ∧
      (WiringMatches records words → ∀ a,
        y.mem (L.parameters + (counterIndex (n * 2) s n a).val) =
          (∑ i, Multiset.toFinsupp (List.ofFn (records i) : Multiset _)) a) ∧
      (¬WiringMatches records words →
        ∀ j, j < L.leaves ∨ L.leaves + n * 2 ≤ j → y.mem j = mem j) ∧
      ∀ j, (j < L.leaves ∨ L.leaves + n * 2 ≤ j) →
        (j < L.addresses ∨ L.addresses + p * rows ≤ j) →
        (j < L.parameters ∨ L.parameters + counterSpan (n * 2) s n ≤ j) →
        y.mem j = mem j := by
  let d := tailInput L s n (p * rows) mem
  obtain ⟨hr, hw, hq, hl, haddr, hfit, hp⟩ := h
  obtain ⟨a, ha, hv, _, hframe⟩ := LeafBatch.exec records words L.records L.wires L.leaves mem
    hp hr hw (by fits) hin hbits
  have hTest : wireTest.Holds (a.banks d.regs) ↔ WiringMatches records words := hv
  unfold ticks
  by_cases hgood : WiringMatches records words
  · let xs := flattenRecords records
    have hlen : xs.length = p * rows := flattenRecords_length records
    rw [← Nat.mul_left_comm 6 p rows, ← hlen] at hr
    obtain ⟨b, hb, hbv, hbit, hhist, hframe'⟩ := tail_exec L xs ν a.mem
      (by omega) (hlen ▸ haddr) (by omega) hfit
      (fun i hi f => (hframe _ (Or.inl (by omega))).trans
        (flattenRecords_memory records L.records mem hin i hi f))
      (fun i => (hframe _ (Or.inl (by omega))).trans (hquery i))
    let y := b.extend (high 37 35) (a.banks d.regs)
    have hout : y.regs verdict = b.regs (tailReg ArrayCompare.verdict) :=
      Data.extend_regs_of_eq (Fin.natAdd_injective 35 37) _ _ _ _ rfl
    have ht := (exec_high (a := a) (b := d) (by rwa [tailInput_withMem, ← hlen])).branch_pos
      (neg := reject) (hTest.mpr hgood)
    have hsum := toFinsupp_flattenRecords records
    refine ⟨y, ((exec_low d ha).seq ht).mono (by omega), hout ▸ hbit,
      by rw [hout, hbv, hsum, and_iff_right hgood],
      fun _ i => (hhist i).trans (DFunLike.congr_fun hsum i), fun hb => (hb hgood).elim,
      fun j hj₁ hj₂ hj₃ => (hframe' j (hlen ▸ hj₂) hj₃).trans (hframe j hj₁)⟩
  · let y := (a.banks d.regs).set verdict 0
    have hneg := (ExecWithin.copy : ExecWithin w reject (a.banks d.regs) y 1).branch_neg
      (pos := tailCode.rename (high 37 35)) (fun hg => hgood (hTest.mp hg))
    have hy : y.regs verdict = 0 := by simp only [y, Data.set_regs, Function.update_self]
    refine ⟨y, ((exec_low d ha).seq hneg).mono (by omega), by omega,
      by simp [hy, hgood], fun hg => (hgood hg).elim, fun _ => hframe, fun j hj _ _ => hframe j hj⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.CoefficientQuery

end
