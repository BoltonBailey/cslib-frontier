/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobIssuance
public import CslibFrontier.Algorithms.Lean.Huffman.Kraft
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateBatch

/-!
# Fixed-size bit chunks for private jobs

The private jobs issued by a public run are serialized for the private processors. Each job
becomes a record: a start bit, its length in a fixed-width binary header, and its payload. The
public writer fills fixed-size chunks with whole records and starts a new chunk whenever the
largest permitted record might no longer fit. When that record takes at most half a chunk, the
chunks hold at most twice the record bits plus one chunk. Each chunk is zero-padded to its full
size, and the stream is padded with all-zero chunks up to a processor count fixed by the public
bounds alone.

Each private processor parses its chunk and runs the private machine on the parsed jobs. A
malformed chunk counts zero and an all-zero chunk counts one, so the product over the reserved
processors is the private completion count of the issued jobs.

## Main definitions

* `records`: the unpadded start, length and payload records of a job list.
* `group`: the greedy split of a job list into chunks.
* `chunkBits`: the records of one chunk, zero-padded to the chunk size.
* `readChunk`: the private parser of one chunk.
* `headerWidth`, `chunks`, `stream`: the header width, chunking and padded stream for chunks of
  `n / 8` bits and payloads of at most `√n` bits.
* `chunkCount`: the signed count of one private processor on its chunk.
* `processorCount`, `reservedStream`: the public number of processors, and the stream padded
  with all-zero chunks to that number.

## Main results

* `readChunk_bounds`: a successfully parsed chunk has at most `fuel` jobs, each of at most
  `cap` bits.
* `headerWidth_le_iff`: the header fits `w` bits exactly when `√n < 2 ^ w`.
* `maxRecord_half`: for `4096 ≤ n` the largest record fills at most half a chunk.
* `chunkCount_eq_privateWeight`: a processor counts the private completions of the jobs
  it parses, with count zero for invalid records.
* `reserved_shape_of_cost`: jobs within the length cap and the public clock fill exactly the
  reserved processors, each with a chunk of `n / 8` bits.
* `reserved_count_of_lengths`: the product of the processor counts over the reserved stream is
  the private completion count of the jobs.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Algorithms.Lean.Huffman

/-- Unpadded start, length and payload records, in public order. -/
@[expose] def records (w : ℕ) : List (List Bool) → List Bool
  | [] => []
  | j :: js => true :: bitsOfNat w j.length ++ j ++ records w js

/-- The records of a concatenation are the concatenated records. -/
@[simp] theorem records_append (w : ℕ) (xs ys : List (List Bool)) :
    records w (xs ++ ys) = records w xs ++ records w ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [records, ih]

private theorem records_cons_length (w : ℕ) (j : List Bool) (js : List (List Bool)) :
    (records w (j :: js)).length = (1 + w + j.length) + (records w js).length := by
  simp [records]; omega

/-- One record has a start bit, a `w`-bit header and its payload. -/
theorem length_records_singleton (w : ℕ) (j : List Bool) :
    (records w [j]).length = 1 + w + j.length := by
  rw [records_cons_length]; rfl

private theorem records_length (w : ℕ) (js : List (List Bool)) :
    (records w js).length = w * js.length + issueCost js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [records_cons_length, ih]
    simp only [issueCost, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem jobs_le_records (w : ℕ) (js : List (List Bool)) :
    js.length ≤ (records w js).length := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [records_cons_length, List.length_cons]; omega

private theorem length_le_issueCost (js : List (List Bool)) : js.length ≤ issueCost js := by
  simp [issueCost]

/-- Add jobs to the current chunk while the largest permitted record fits. The last
chunk is emitted even for an empty stream. -/
@[expose] def group (w chunk maxRec : ℕ) (cur : List (List Bool)) :
    List (List Bool) → List (List (List Bool))
  | [] => [cur]
  | j :: js =>
    if (records w cur).length + maxRec ≤ chunk then
      group w chunk maxRec (cur ++ [j]) js
    else cur :: group w chunk maxRec [j] js

private theorem flatten_group (w chunk maxRec : ℕ) (cur js : List (List Bool)) :
    (group w chunk maxRec cur js).flatten = cur ++ js := by
  induction js generalizing cur with
  | nil => simp [group]
  | cons j js ih => rw [group]; split <;> simp [ih]

private theorem group_fits (w chunk maxRec : ℕ) (cur js : List (List Bool))
    (hm : maxRec ≤ chunk) (hc : (records w cur).length ≤ chunk)
    (hj : ∀ j ∈ js, 1 + w + j.length ≤ maxRec) :
    ∀ b ∈ group w chunk maxRec cur js, (records w b).length ≤ chunk := by
  induction js generalizing cur with
  | nil => simpa [group] using hc
  | cons j js ih =>
    have hhead := hj j (by simp)
    have htail := fun x hx => hj x (List.mem_cons_of_mem j hx)
    rw [group]
    split
    · apply ih _ _ htail
      simp only [records_append, List.length_append, length_records_singleton]
      omega
    · intro b hb
      rcases List.mem_cons.mp hb with h | h
      · simpa only [h] using hc
      · apply ih _ _ htail b h
        simpa only [length_records_singleton] using hhead.trans hm

/- Every chunk but the last is more than half full, so the chunks take at most twice the
record bits plus one chunk. -/
private theorem group_volume (w chunk maxRec : ℕ) (cur js : List (List Bool))
    (hm : 2 * maxRec ≤ chunk) :
    (group w chunk maxRec cur js).length * chunk ≤
      2 * ((records w cur).length + (records w js).length) + chunk := by
  induction js generalizing cur with
  | nil => simp [group, records]
  | cons j js ih =>
    rw [group]
    split
    · have hi := ih (cur ++ [j])
      rw [records_cons_length]
      simp only [records_append, List.length_append, length_records_singleton] at hi
      omega
    · have hi := ih [j]
      rw [length_records_singleton] at hi
      rw [records_cons_length, List.length_cons, Nat.succ_mul]
      omega

/-- Fill the entire fixed public chunk with records followed by zero bits. -/
@[expose] def chunkBits (w chunk : ℕ) (js : List (List Bool)) : List Bool :=
  records w js ++ List.replicate (chunk - (records w js).length) false

/-- Each padded chunk occupies exactly the assigned number of bits. -/
theorem chunkBits_length (w chunk : ℕ) (js : List (List Bool))
    (h : (records w js).length ≤ chunk) : (chunkBits w chunk js).length = chunk := by
  simp [chunkBits]; omega

/-- Read a fixed-size chunk. A zero after the last record signals all-zero padding.
A truncated length, an overlong payload or a nonzero padding suffix rejects. -/
@[expose] def readChunk (w cap : ℕ) : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | _, false :: bs => if bs.all (!·) then some [] else none
  | 0, true :: _ => none
  | fuel + 1, true :: bs => do
    let len := natOfBits (bs.take w)
    let data := bs.drop w
    if w ≤ bs.length ∧ len ≤ cap ∧ len ≤ data.length then
      let tail ← readChunk w cap fuel (data.drop len)
      return data.take len :: tail
    else none

private theorem readChunk_zeros (w cap fuel pad : ℕ) :
    readChunk w cap fuel (List.replicate pad false) = some [] := by
  cases pad with
  | zero => cases fuel <;> rfl
  | succ pad => cases fuel <;> simp [List.replicate_succ, readChunk]

private theorem readChunk_records (w cap : ℕ) (hw : cap < 2 ^ w) (js : List (List Bool))
    (fuel pad : ℕ) (hf : js.length ≤ fuel) (hj : ∀ j ∈ js, j.length ≤ cap) :
    readChunk w cap fuel (records w js ++ List.replicate pad false) = some js := by
  induction js generalizing fuel with
  | nil => exact readChunk_zeros w cap fuel pad
  | cons j js ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hlen := hj j (by simp)
      have htail := ih fuel (by simpa using hf) (fun x hx => hj x (by simp [hx]))
      have hbits := natOfBits_bitsOfNat (hlen.trans_lt hw)
      simp only [records, List.cons_append, List.append_assoc, readChunk,
        List.take_left' (length_bitsOfNat w j.length),
        List.drop_left' (length_bitsOfNat w j.length), hbits, List.length_append, length_bitsOfNat,
        Nat.le_add_right, hlen, and_self, ↓reduceIte, List.drop_left, htail, List.take_left,
        Option.bind_eq_bind, Option.bind_some, pure]

/- The private reader recovers exactly the jobs of a padded chunk. -/
private theorem readChunk_chunkBits (w cap chunk : ℕ) (hw : cap < 2 ^ w) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ cap) (hf : (records w js).length ≤ chunk) :
    readChunk w cap chunk (chunkBits w chunk js) = some js :=
  readChunk_records w cap hw js _ _ ((jobs_le_records w js).trans hf) hj

/-- A successfully parsed chunk has at most `fuel` jobs, each of at most `cap` bits. -/
theorem readChunk_bounds {w cap fuel : ℕ} {bits : List Bool} {js : List (List Bool)}
    (h : readChunk w cap fuel bits = some js) :
    js.length ≤ fuel ∧ ∀ j ∈ js, j.length ≤ cap := by
  fun_induction readChunk w cap fuel bits generalizing js with
  | case1 | case2 => cases h; simp
  | case3 | case4 | case6 => cases h
  | case5 fuel bs len data hfit ih =>
    obtain ⟨rest, hr, ⟨⟩⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hl, hj⟩ := ih hr
    refine ⟨Nat.succ_le_succ hl, List.forall_mem_cons.mpr ⟨?_, hj⟩⟩
    exact (List.length_take_le ..).trans hfit.2.1

/-- Number of binary header bits needed for lengths through the private input cap. -/
def headerWidth (n : ℕ) : ℕ := Nat.clog 2 (n.sqrt + 1)

/-- The header width is at most `w` exactly when every length through the cap fits `w` bits. -/
theorem headerWidth_le_iff {w n : ℕ} : headerWidth n ≤ w ↔ n.sqrt < 2 ^ w := by
  rw [headerWidth, Nat.clog_le_iff_le_pow (by decide), Nat.succ_le_iff]

/-- For the paper's private input cap and chunk size the maximum record occupies at
most half a chunk, with an explicit sufficient threshold. -/
theorem maxRecord_half (n : ℕ) (hn : 4096 ≤ n) :
    2 * (1 + headerWidth n + n.sqrt) ≤ n / 8 := by
  have hs : 64 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hw : headerWidth n ≤ n.sqrt := headerWidth_le_iff.mpr Nat.lt_two_pow_self
  have hm := Nat.mul_le_mul_right n.sqrt hs
  have hsq := Nat.sqrt_le n
  omega

/-- The public job groups for the short-clock parameters. -/
@[expose] def chunks (n : ℕ) (js : List (List Bool)) : List (List (List Bool)) :=
  group (headerWidth n) (n / 8) (1 + headerWidth n + n.sqrt) [] js

/-- The public stream on fixed chunk boundaries, including all padding. -/
@[expose] def stream (n : ℕ) (js : List (List Bool)) : List (List Bool) :=
  (chunks n js).map (chunkBits (headerWidth n) (n / 8))

private theorem chunk_members (n : ℕ) (js b : List (List Bool)) (hb : b ∈ chunks n js)
    (j : List Bool) (hj : j ∈ b) : j ∈ js := by
  have h : j ∈ (chunks n js).flatten := List.mem_flatten.mpr ⟨b, hb, hj⟩
  simpa [chunks, flatten_group] using h

private theorem chunk_fits (n : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) {b : List (List Bool)} (hb : b ∈ chunks n js) :
    (records (headerWidth n) b).length ≤ n / 8 := by
  have hm := maxRecord_half n hn
  apply group_fits _ _ _ [] js (by omega) (by simp [records]) _ b hb
  intro j h; exact Nat.add_le_add_left (hj j h) _

private theorem read_stream_chunks (n : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) {b : List (List Bool)} (hb : b ∈ chunks n js) :
    readChunk (headerWidth n) n.sqrt (n / 8) (chunkBits (headerWidth n) (n / 8) b) = some b :=
  readChunk_chunkBits _ _ _ (headerWidth_le_iff.mp le_rfl) b
    (fun j h => hj j (chunk_members n js b hb j h)) (chunk_fits n hn js hj hb)

private theorem stream_length (n : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) : ∀ bits ∈ stream n js, bits.length = n / 8 := by
  intro bs hbs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbs
  exact chunkBits_length _ _ b (chunk_fits n hn js hj hb)

private theorem stream_volume (w n ticks : ℕ) (hn : 4096 ≤ n) (hw : n.sqrt < 2 ^ w)
    (js : List (List Bool)) (hc : issueCost js ≤ ticks) :
    (stream n js).length * (n / 8) ≤ 2 * (w + 1) * ticks + n / 8 := by
  have hheader : headerWidth n ≤ w := headerWidth_le_iff.mpr hw
  have hvol := group_volume (headerWidth n) (n / 8) _ [] js (maxRecord_half n hn)
  simp only [records, List.length_nil, Nat.zero_add] at hvol
  rw [stream, List.length_map]
  have hprod := Nat.mul_le_mul hheader ((length_le_issueCost js).trans hc)
  have hrec : (records (headerWidth n) js).length ≤ (w + 1) * ticks := by
    rw [records_length, Nat.add_mul, Nat.one_mul]; omega
  calc
    _ ≤ 2 * (records (headerWidth n) js).length + n / 8 := hvol
    _ ≤ 2 * ((w + 1) * ticks) + n / 8 := by omega
    _ = _ := by rw [Nat.mul_assoc]

open Turing Turing.SignedReplay Turing.SignedReplay.PrivateBatch

/-- Run one private processor on the actual padded public bit string. Invalid records
contribute zero. The simulation uses the prescribed per-job and per-chunk clocks. -/
@[expose] def chunkCount (n : ℕ) (d : MultiTapeTM.Universal.Desc) (bits : List Bool) : ℤ :=
  match readChunk (headerWidth n) n.sqrt (n / 8) bits with
  | none => 0
  | some js =>
    let move := fun j : List Bool => MultiTapeTM.Universal.Signed.move d
      (j.map MultiTapeTM.Universal.eBit)
    let init := fun _ : List Bool => MultiTapeTM.Universal.Signed.initial d
    count (next move init (n ^ 20)) (n ^ 100) (start init (n ^ 20) js)

/-- A processor counts the private completions of its parsed jobs. A successful parse
bounds the number of jobs by `n / 8`, so even when `n < 2` the empty batch fits. -/
theorem chunkCount_eq_privateWeight (n : ℕ) (d : MultiTapeTM.Universal.Desc) (bits : List Bool) :
    chunkCount n d bits =
      (readChunk (headerWidth n) n.sqrt (n / 8) bits).elim 0 (privateWeight n d) := by
  unfold chunkCount
  cases h : readChunk (headerWidth n) n.sqrt (n / 8) bits with
  | none => rfl
  | some js =>
    have hj := (readChunk_bounds h).1
    rcases Nat.lt_or_ge n 2 with hn | hn
    · obtain rfl : js = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact count_start _ _ _ [] _ (by simp)
    · exact count_private_machine d js n hn (by omega)

/-- A processor on an all-zero chunk parses no jobs and counts one. -/
theorem chunkCount_zero (n : ℕ) (d : MultiTapeTM.Universal.Desc) :
    chunkCount n d (List.replicate (n / 8) false) = 1 := by
  rw [chunkCount_eq_privateWeight, readChunk_zeros, Option.elim_some, privateWeight_nil]

private theorem stream_count (n : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) (d : MultiTapeTM.Universal.Desc) :
    ((stream n js).map (chunkCount n d)).prod = privateWeight n d js := by
  have hc (b) (hb : b ∈ chunks n js) :
      chunkCount n d (chunkBits (headerWidth n) (n / 8) b) = privateWeight n d b := by
    rw [chunkCount_eq_privateWeight, read_stream_chunks n hn js hj hb, Option.elim_some]
  simp only [stream, List.map_map, Function.comp_def]
  have hjs : js = (chunks n js).flatten := by simp [chunks, flatten_group]
  rw [List.map_congr_left (fun b hb => hc b hb)]
  conv_rhs => rw [hjs]
  unfold privateWeight
  simp [List.map_flatten, List.prod_flatten, Function.comp_def]

/-- Number of private processors reserved from the public bounds alone. -/
@[expose] def processorCount (w n ticks : ℕ) : ℕ :=
  (2 * (w + 1) * ticks + n / 8) / (n / 8)

/-- Zero-fill all remaining reserved processor inputs on halt. -/
@[expose] def reservedStream (w n ticks : ℕ) (js : List (List Bool)) : List (List Bool) :=
  let bs := stream n js
  bs ++ List.replicate (processorCount w n ticks - bs.length) (List.replicate (n / 8) false)

/-- Jobs whose lengths fit the cap and whose issuing cost fits the public clock fill exactly
the reserved processors, each with a chunk of `n / 8` bits. -/
theorem reserved_shape_of_cost (w n ticks : ℕ) (hn : 4096 ≤ n) (hw : n.sqrt < 2 ^ w)
    (js : List (List Bool)) (hj : ∀ j ∈ js, j.length ≤ n.sqrt) (hc : issueCost js ≤ ticks) :
    (reservedStream w n ticks js).length = processorCount w n ticks ∧
      ∀ bs ∈ reservedStream w n ticks js, bs.length = n / 8 := by
  have hroom : (stream n js).length ≤ processorCount w n ticks :=
    (Nat.le_div_iff_mul_le (by omega : 0 < n / 8)).mpr (stream_volume w n ticks hn hw js hc)
  constructor
  · simp only [reservedStream, List.length_append, List.length_replicate]; omega
  · intro bs hb
    rcases List.mem_append.mp hb with hb | hb
    · exact stream_length n hn js hj bs hb
    · rw [List.eq_of_mem_replicate hb, List.length_replicate]

/-- Correctly bounded job strings have the same private completion count after
serialization and zero-filling the remaining reserved processors. -/
theorem reserved_count_of_lengths (w n ticks : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) (d : MultiTapeTM.Universal.Desc) :
    ((reservedStream w n ticks js).map (chunkCount n d)).prod = privateWeight n d js := by
  simpa [reservedStream, chunkCount_zero n d] using
    stream_count n hn js hj d

end Cslib.WordRAM.RegisterTrace.Jobs
