/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamRecord

/-!
# Native writer memory agrees with the public job stream

Iterating `recordData` writes the padded chunks of the public job stream. The largest
allowed record controls when a new chunk starts. Zero initial memory in the output
region supplies the skipped padding and the reserved chunks.

## Main results

* `streamData_mem` identifies the memory image of the public job stream.
* `streamData_reserved`: the exact memory image of the written and reserved chunks.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

open Reg

/-- The resulting physical state after all the native handlers. -/
@[expose] def streamData : List (List Bool) → Data 12 → Data 12
  | [], x => x
  | j :: js, x => streamData js (recordData j x)

private theorem putBits_after (base a : ℕ) (bits : List Bool) (m : ℕ → ℕ)
    (h : base + bits.length ≤ a) : putBits base bits m a = m a := by
  have hn : ¬ a < base := by omega
  have hl : bits.length ≤ a - base := by omega
  simp [putBits_apply, hn, List.getElem?_eq_none hl]

private theorem putBits_zero_after {base : ℕ} {m : ℕ → ℕ} (bits : List Bool)
    (hzero : ∀ a, base ≤ a → m a = 0) :
    ∀ a, base + bits.length ≤ a → putBits base bits m a = 0 :=
  fun a ha => (putBits_after _ _ _ _ ha).trans (hzero a (by omega))

private theorem putBits_zeros (base count : ℕ) (m : ℕ → ℕ) (h : ∀ a, base ≤ a → m a = 0) :
    putBits base (List.replicate count false) m = m := by
  funext a
  by_cases ha : a < base
  · simp [putBits_apply, ha]
  · by_cases hi : a - base < count
    · have hlen : a - base < (List.replicate count false).length := by simpa using hi
      simp [putBits_apply, ha, h a (by omega), List.getElem?_eq_getElem hlen]
    · exact putBits_after base a _ m (by simp only [List.length_replicate]; omega)

private theorem putBits_pad (w J base : ℕ) (cur : List (List Bool)) (m : ℕ → ℕ)
    (hzero : ∀ a, base ≤ a → m a = 0) :
    putBits base (chunkBits w J cur) m = putBits base (records w cur) m := by
  rw [chunkBits, putBits_append]
  exact putBits_zeros _ _ _ (putBits_zero_after _ hzero)

private theorem streamData_mem_from (w J A : ℕ) (hchunk : A ≤ J)
    (js cur : List (List Bool)) (base : ℕ) (x : Data 12) (m : ℕ → ℕ)
    (hw : x.regs width = w) (hc : x.regs chunk = J) (ha : x.regs largest = A)
    (hzero : ∀ a, base ≤ a → m a = 0)
    (hstart : x.regs cursor = base + (records w cur).length)
    (hend : x.regs limit = base + J) (hcur : (records w cur).length ≤ J)
    (hj : ∀ j ∈ js, 1 + w + j.length ≤ A)
    (hmem : x.mem = putBits base (records w cur) m) :
    (streamData js x).mem = putBits base ((group w J A cur js).flatMap (chunkBits w J)) m := by
  induction js generalizing base x cur m with
  | nil =>
    simpa only [streamData, group, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      putBits_pad _ _ _ _ _ hzero] using hmem
  | cons j js ih =>
    obtain ⟨hhead, htail⟩ := List.forall_mem_cons.mp hj
    obtain ⟨hycur, hylim⟩ := recordData_cursors j x
    have hym := recordData_mem j x
    rw [hw] at hycur hym
    rw [hc] at hylim
    have hyw := (recordData_reg j x (r := width) (by simp)).trans hw
    have hyc := (recordData_reg j x (r := chunk) (by simp)).trans hc
    have hya := (recordData_reg j x (r := largest) (by simp)).trans ha
    rw [streamData, group]
    split
    · have hstay : ¬ x.regs limit < x.regs cursor + x.regs largest := by omega
      have haddr : beginAddress x = base + (records w cur).length := by
        rw [beginAddress, ite_eq_right hstay, hstart]
      have hlen : (records w (cur ++ [j])).length = (records w cur).length + (1 + w + j.length) :=
        by rw [records_append, List.length_append, length_records_singleton]
      refine ih _ _ _ m hyw hyc hya hzero (by omega) (by rw [hylim, ite_eq_right hstay, hend])
        (by omega) htail ?_
      rw [hym, haddr, hmem, records_append, putBits_append]
    · have hnew : x.regs limit < x.regs cursor + x.regs largest := by omega
      have haddr : beginAddress x = base + J := by rw [beginAddress, ite_eq_left hnew, hend]
      have hlen := chunkBits_length w J cur hcur
      rw [List.flatMap_cons, putBits_append, hlen]
      have hdone := putBits_zero_after (chunkBits w J cur) hzero
      rw [hlen] at hdone
      refine ih _ _ _ _ hyw hyc hya hdone ?_ ?_ ?_ htail ?_
      · rw [length_records_singleton]; omega
      · rw [hylim, ite_eq_left hnew, hend]
      · rw [length_records_singleton]; omega
      · rw [hym, haddr, hmem, putBits_pad _ _ _ _ _ hzero]

/-- Supply the public chunk dimensions and first output address to the writer bank. -/
@[expose] def initialWriter (n base : ℕ) (m : ℕ → ℕ) : Data 12 :=
  ⟨![base, base + n / 8, n / 8, 1 + headerWidth n + n.sqrt, headerWidth n, 0,
    0, 0, 0, 1, 0, 0], m⟩

/-- The native online allocation produces the same consecutive padded chunks as the
public job stream, using previously zero memory for each skipped cell. -/
theorem streamData_mem (n base : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) (m : ℕ → ℕ) (hzero : ∀ a, base ≤ a → m a = 0) :
    (streamData js (initialWriter n base m)).mem = putBits base (stream n js).flatten m := by
  have hh := maxRecord_half n hn
  simpa only [stream, chunks, List.flatMap_def] using
    streamData_mem_from (headerWidth n) (n / 8) (1 + headerWidth n + n.sqrt) (by omega)
      js [] base (initialWriter n base m) m rfl rfl rfl hzero
      (by simp [initialWriter, cursor, records]) rfl (by simp [records])
      (fun j h => Nat.add_le_add_left (hj j h) _) (by simp [initialWriter, records])

/-- Zero-filled spare processors require no writes, so the same native memory image gives
the entire reserved stream. -/
theorem streamData_reserved (w n t base : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) (m : ℕ → ℕ) (hzero : ∀ a, base ≤ a → m a = 0) :
    (streamData js (initialWriter n base m)).mem =
      putBits base (reservedStream w n t js).flatten m := by
  rw [streamData_mem n base hn js hj m hzero, reservedStream, List.flatten_append,
    List.flatten_replicate_replicate, putBits_append]
  symm
  exact putBits_zeros _ _ _ (putBits_zero_after _ hzero)

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
