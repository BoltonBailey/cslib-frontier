/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordCounterTally
import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native counter address stream for validated parse-table records

A fixed loop reads each six-word record, computes its mixed-radix counter
address and writes that single address into a disjoint output interval.
The packed histogram then counts each decoded parameter, including repeated records.

## Main results

* `addressTally_exec` computes both the address stream and the multiplicities in at most
  38 steps per record plus four steps, preserving memory outside the two output regions.
* `addressTallyInput_fits` bounds the initial registers using the same layout assumptions.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords

open Cslib.WordRAM

variable {m s n w base : ℕ}

private structure StreamState where
  row : Fin 6 → ℕ
  address : ℕ
  src : ℕ
  dst : ℕ
  remaining : ℕ
  mem : ℕ → ℕ

private def StreamState.data (q : StreamState) (m s n base : ℕ) : Data 17 :=
  ⟨![q.row 0, q.row 1, q.row 2, q.row 3, q.row 4, q.row 5,
     m, s + 1, n + 1, (s + 1) * m, base, 0, q.address, q.src, q.dst, q.remaining, 1], q.mem⟩

private def fetchOne (j : Fin 17) : Code .exact 17 :=
  .seq (.op (.load j 13)) (.op (.exactBin .add 13 13 16))

private def fetch : Code .exact 17 :=
  .seq (fetchOne 0) <| .seq (fetchOne 1) <| .seq (fetchOne 2) <|
    .seq (fetchOne 3) <| .seq (fetchOne 4) <| .seq (fetchOne 5) (.op (.copy 12 11))

private def fetched (q : StreamState) : StreamState :=
  { q with row := fun j => q.mem (q.src + j.val), src := q.src + 6, address := 0 }

private theorem fetch_exec (q : StreamState) (hf : Fits w (q.src + 6)) :
    Exec w fetch (q.data m s n base) ((fetched q).data m s n base) 13 := by
  have h1 : Fits w (q.src + 1) := hf.of_le (by omega)
  have h2 : Fits w (q.src + 2) := hf.of_le (by omega)
  have h3 : Fits w (q.src + 3) := hf.of_le (by omega)
  have h4 : Fits w (q.src + 4) := hf.of_le (by omega)
  have h5 : Fits w (q.src + 5) := hf.of_le (by omega)
  refine WP.Exact.exec ?_
  wram_exec [fetch, fetchOne, StreamState.data, h1, h2, h3, h4, h5, hf]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private def bank (j : Fin 13) : Fin 17 := Fin.castAdd 4 j

private def calculate := counterAddressCode.rename bank

private theorem calculate_exec (q : StreamState) (a : Param m s n)
    (h : decode m s n q.row = some a) (hz : q.address = 0)
    (hfit : Fits w (base + counterSpan m s n)) :
    ExecWithin w calculate (q.data m s n base)
      (({ q with address := base + (counterIndex m s n a).val }).data m s n base) 12 := by
  have hbank : Function.Injective bank := Fin.castAdd_injective 13 4
  have hi : (q.data m s n base).comap bank = counterAddressInput m s n base q.row q.mem := by
    apply Data.ext
    · funext i
      fin_cases i <;> simp [StreamState.data, WordRAM.Data.comap, bank, counterAddressInput, hz]
    · rfl
  have he := counterAddressCode_exec h hfit q.mem
  dsimp only at he
  rw [← hi] at he
  have hr := he.rename hbank
  rw [Data.extend_set hbank, Data.extend_comap hbank] at hr
  unfold calculate
  convert hr using 2
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private def finish : Code .exact 17 :=
  .seq (.op (.store 14 12)) (.seq (.op (.exactBin .add 14 14 16)) (.op (.exactBin .sub 15 15 16)))

private def finished (q : StreamState) : StreamState :=
  { q with
    dst := q.dst + 1
    remaining := q.remaining - 1
    mem := Function.update q.mem q.dst q.address }

private theorem finish_exec (q : StreamState) (hp : 0 < q.remaining)
    (hd : Fits w (q.dst + 1)) (hr : Fits w q.remaining) :
    Exec w finish (q.data m s n base) ((finished q).data m s n base) 3 := by
  have hsub := hr.of_le (Nat.sub_le q.remaining 1)
  refine WP.Exact.exec ?_
  wram_exec [finish, StreamState.data, (by omega : 1 ≤ q.remaining), hd, hsub]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private def body : Code .exact 17 := .seq fetch (.seq calculate finish)

private def next (q : StreamState) (m s n base : ℕ) (a : Param m s n) : StreamState :=
  finished { fetched q with address := base + (counterIndex m s n a).val }

private theorem body_exec (q : StreamState) (a : Param m s n)
    (hr : (fetched q).row = encode a) (hp : 0 < q.remaining)
    (hs : Fits w (q.src + 6)) (hd : Fits w (q.dst + 1)) (hc : Fits w q.remaining)
    (hfit : Fits w (base + counterSpan m s n)) :
    ExecWithin w body (q.data m s n base) ((next q m s n base a).data m s n base) 28 := by
  have hdecode : decode m s n (fetched q).row = some a := hr ▸ decode_encode a
  have haddr := calculate_exec (fetched q) a hdecode rfl hfit
  have hfinish := finish_exec (m := m) (s := s) (n := n) (base := base)
    { fetched q with address := base + (counterIndex m s n a).val } hp hd hc
  exact (fetch_exec (m := m) (s := s) (base := base) q hs).within.seq (haddr.seq hfinish.within)

/-- Read one validated row at a time and write its counter address.
Registers 13–15 hold the source, destination and remaining count. -/
private def addressStreamCode : Code .exact 17 := .loop (.lt 11 15) body

/-- Initialize the fixed address loop with the source and destination intervals. -/
private def addressStreamInput (m s n src dst base count : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  (⟨fun _ => 0, 0, src, dst, count, mem⟩ : StreamState).data m s n base

private theorem stream_exec (xs : List (Param m s n)) (q : StreamState)
    (hlen : q.remaining = xs.length) (hsep : q.src + 6 * xs.length ≤ q.dst)
    (hdst : q.dst + xs.length ≤ base) (hfit : Fits w (base + counterSpan m s n))
    (hin : ∀ i (hi : i < xs.length) (j : Fin 6),
      q.mem (q.src + 6 * i + j.val) = encode xs[i] j) :
    ∃ y, ExecWithin w addressStreamCode (q.data m s n base) y (30 * xs.length + 2) ∧
      y.mem = ScratchInput.installPrefix q.mem
        ((xs.map fun a => base + (counterIndex m s n a).val).getD · 0) q.dst xs.length := by
  induction xs generalizing q with
  | nil =>
    have hstop : ¬(Cond.lt 11 15).Holds (q.data m s n base) := by
      change ¬0 < q.remaining
      simp [hlen]
    exact ⟨q.data m s n base, .loop_exit hstop, (ScratchInput.installPrefix_zero ..).symm⟩
  | cons a xs ih =>
    let q' := next q m s n base a
    have hr : (fetched q).row = encode a := by
      funext j
      change q.mem (q.src + j.val) = encode a j
      have hj := hin 0 (by simp) j
      change q.mem (q.src + j.val) = encode a j at hj
      exact hj
    have hp : 0 < q.remaining := by simp [hlen]
    have hsrc : Fits w (q.src + 6) := hfit.of_le (by simp only [List.length_cons] at hsep; omega)
    have hdst' : Fits w (q.dst + 1) := hfit.of_le (by simp only [List.length_cons] at hdst; omega)
    have hcount : Fits w q.remaining := hfit.of_le (by omega)
    have hbody := body_exec q a hr hp hsrc hdst' hcount hfit
    have hlen' : q'.remaining = xs.length := by
      change q.remaining - 1 = xs.length
      simp [hlen]
    have hsep' : q'.src + 6 * xs.length ≤ q'.dst := by
      change q.src + 6 + 6 * xs.length ≤ q.dst + 1
      simp only [List.length_cons] at hsep
      omega
    have htail : q'.dst + xs.length ≤ base := by
      change q.dst + 1 + xs.length ≤ base
      simp only [List.length_cons] at hdst
      omega
    have hin' (i : ℕ) (hi : i < xs.length) (j : Fin 6) :
        q'.mem (q'.src + 6 * i + j.val) = encode xs[i] j := by
      change Function.update q.mem q.dst (base + (counterIndex m s n a).val)
        (q.src + 6 + 6 * i + j.val) = encode xs[i] j
      rw [Function.update_of_ne (by
        have hj := j.isLt
        simp only [List.length_cons] at hsep
        omega), show q.src + 6 + 6 * i + j.val = q.src + 6 * (i + 1) + j.val by omega]
      exact hin (i + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi) j
    obtain ⟨y, hy, hm⟩ := ih q' hlen' hsep' htail hin'
    refine ⟨y, ?_, ?_⟩
    · have hgo : (Cond.lt 11 15).Holds (q.data m s n base) := hp
      exact (ExecWithin.loop_iter hgo hbody hy).mono (by simp only [List.length_cons]; omega)
    · rw [hm]
      have hadd := ScratchInput.installPrefix_cons q.mem q.dst
        (base + (counterIndex m s n a).val) (xs.map fun a => base + (counterIndex m s n a).val)
      simpa only [q', next, fetched, finished, List.length_map, List.map_cons, List.length_cons]
        using hadd

/-- The address stream takes at most thirty ticks per row and two to exit. It writes
all addresses in record order and preserves every cell outside its destination. -/
private theorem addressStream_exec (xs : List (Param m s n)) (src dst base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 6 * xs.length ≤ dst) (hdst : dst + xs.length ≤ base)
    (hfit : Fits w (base + counterSpan m s n))
    (hin : ∀ i (hi : i < xs.length) (j : Fin 6),
      mem (src + 6 * i + j.val) = encode xs[i] j) :
    ∃ y, ExecWithin w addressStreamCode (addressStreamInput m s n src dst base xs.length mem)
      y (30 * xs.length + 2) ∧
      (∀ i (hi : i < xs.length), y.mem (dst + i) = base + (counterIndex m s n xs[i]).val) ∧
      ∀ j, j < dst ∨ dst + xs.length ≤ j → y.mem j = mem j := by
  obtain ⟨y, hy, hm⟩ := stream_exec xs ⟨fun _ => 0, 0, src, dst, xs.length, mem⟩
    rfl hsep hdst hfit hin
  refine ⟨y, hy, fun i hi => ?_, fun j hj => hm ▸ ScratchInput.installPrefix_outside hj⟩
  rw [hm, ScratchInput.installPrefix_read hi]
  rw [← List.getElem_eq_getD (h := by simpa only [List.length_map] using hi) 0,
    List.getElem_map]

/-- The fixed record-to-counter program runs the address and tally loops in disjoint registers. -/
def addressTallyCode : Code .exact 23 :=
  addressStreamCode.followedBy RecordTally.code

/-- Initialize the record-to-counter program from the three memory intervals. -/
def addressTallyInput (m s n src dst base count : ℕ) (mem : ℕ → ℕ) : Data 23 :=
  (addressStreamInput m s n src dst base count mem).banks (RecordTally.initial dst count mem).regs

/-- The initialized native tally uses the supplied physical memory. -/
@[simp] theorem addressTallyInput_mem (m s n src dst base count : ℕ) (mem : ℕ → ℕ) :
    (addressTallyInput m s n src dst base count mem).mem = mem := by
  unfold addressTallyInput
  rfl

/-- Initial tally registers are determined by the dimensions and addresses. -/
theorem addressTallyInput_regs_eq (m s n src dst base count : ℕ) (mem mem' : ℕ → ℕ) :
    (addressTallyInput m s n src dst base count mem).regs =
      (addressTallyInput m s n src dst base count mem').regs := by
  unfold addressTallyInput addressStreamInput
  rfl

/-- The disjoint memory layout bounds every initial register of the fixed tally program. -/
theorem addressTallyInput_fits (m s n src dst base count : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 6 * count ≤ dst) (hdst : dst + count ≤ base)
    (hfit : Fits w (base + counterSpan m s n)) (i : Fin 23) :
    Fits w ((addressTallyInput m s n src dst base count mem).regs i) := by
  have hbase := hfit.of_le (Nat.le_add_right base (counterSpan m s n))
  have hsrc := hbase.of_le (show src ≤ base by omega)
  have hout := hbase.of_le (show dst ≤ base by omega)
  have hcount := hbase.of_le (show count ≤ base by omega)
  have hspan := hfit.of_le (Nat.le_add_left (counterSpan m s n) base)
  have hleaf := hspan.of_le (Nat.le_add_right ((s + 1) * m) _)
  have hm := hleaf.of_le (Nat.le_mul_of_pos_left m (Nat.succ_pos s))
  have htail := hspan.of_le (Nat.le_add_left
    ((s + 1) * ((n + 1) * ((n + 1) * ((s + 1) * (s + 1))))) ((s + 1) * m))
  have hs := htail.of_le (Nat.le_mul_of_pos_right (s + 1) (by positivity))
  have hn : Fits w (n + 1) := htail.of_le <|
    (Nat.le_mul_of_pos_right (n + 1) (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
  have h₀ := hfit.of_le (Nat.zero_le _)
  have h₁ := hs.of_le (Nat.succ_pos s)
  refine Fin.addCases (m := 17) (n := 6)
    (motive := fun i => Fits w ((addressTallyInput m s n src dst base count mem).regs i)) ?_ ?_ i
  · intro j
    simp only [addressTallyInput, Data.banks, Fin.addCases_left]
    fin_cases j <;>
      first
      | exact h₀
      | exact h₁
      | exact hm
      | exact hs
      | exact hn
      | exact hleaf
      | exact hbase
      | exact hsrc
      | exact hout
      | exact hcount
  · intro j
    simp only [addressTallyInput, Data.banks, Fin.addCases_right]
    fin_cases j <;> first | exact hout | exact hcount | exact h₁ | exact h₀

/-- The fixed record-to-counter program takes at most 38 ticks per validated row,
plus four to exit its two loops. It only writes the address stream and counters. -/
theorem addressTally_exec (xs : List (Param m s n)) (src dst base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 6 * xs.length ≤ dst) (hdst : dst + xs.length ≤ base)
    (hfit : Fits w (base + counterSpan m s n))
    (hin : ∀ i (hi : i < xs.length) (j : Fin 6), mem (src + 6 * i + j.val) = encode xs[i] j)
    (hzero : ∀ j < counterSpan m s n, mem (base + j) = 0) :
    ∃ y, ExecWithin w addressTallyCode (addressTallyInput m s n src dst base xs.length mem)
      y (38 * xs.length + 4) ∧
      (∀ a, y.mem (base + (counterIndex m s n a).val) =
        Multiset.toFinsupp (xs : Multiset (Param m s n)) a) ∧
      (∀ i (hi : i < xs.length), y.mem (dst + i) = base + (counterIndex m s n xs[i]).val) ∧
      ∀ j, (j < dst ∨ dst + xs.length ≤ j) →
        (j < base ∨ base + counterSpan m s n ≤ j) → y.mem j = mem j := by
  obtain ⟨a, ha, haddr, hstream⟩ := addressStream_exec xs src dst base mem hsep hdst hfit hin
  have hstart (j : ℕ) (hj : j < counterSpan m s n) : a.mem (base + j) = 0 :=
    (hstream _ (Or.inr (by omega))).trans (hzero j hj)
  obtain ⟨c, hc, hhist, hcountframe⟩ :=
    packed_histogram_exec xs dst base a.mem hdst haddr hstart hfit
  obtain ⟨y, hy, hhigh⟩ := ha.followedBy hc.within rfl
  have hmem : y.mem = c.mem := congrArg Data.mem hhigh
  refine ⟨y, hy.mono (by omega), ?_⟩
  rw [hmem]
  refine ⟨hhist, fun i hi => ?_, fun j hj₁ hj₂ => ?_⟩
  · exact (hcountframe _ (Or.inl (by omega))).trans (haddr i hi)
  · exact (hcountframe j hj₂).trans (hstream j hj₁)

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords

end
