/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ChunkReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Tactic.Degree

/-!
# One rectangular witness for the private jobs of a chunk

A private processor guesses the witness words of all jobs in its chunk as a single raw word.
`attachRawWitnesses` cuts that word into consecutive words of the per-job clock length, pairs
them with the parsed jobs in order, and rejects a word that is too short or whose unused suffix
is not all zero. A fixed multitape machine does this in cubic time with linear encoded output.
Because the unused suffix must be zero, summing over raw words of a fixed length counts each
family of job words exactly once, so the chunk count of `ChunkReplay` becomes a sum over raw
witness words of one Boolean acceptance check `acceptRawReplay`.

## Main definitions

* `WitnessArgs`, `eWitnessArgs`: the clock, the parsed jobs and the raw witness word.
* `attachRawWitnesses`: pair each parsed job with its word cut from the raw witness.
* `eAttachedWitnesses`: the encoding of the optional paired batch.
* `acceptRawReplay`: parse a raw chunk, attach the raw witness and check every job.

## Main results

* `exists_of_attachRawWitnesses_eq_some`: a successful attachment is
  the replay pairing `attachReplayWords` of some family of job words.
* `attachRawWitnesses_degree`: a fixed multitape machine computes `attachRawWitnesses` in cubic
  time with linear encoded output.
* `chunkCount_eq_sum_acceptRawReplay`: the count of a raw chunk is the number of raw words of
  `n ^ 21` bits that `acceptRawReplay` accepts.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, §14.2,
  proof of Theorem 14.1(1), “Wire each chunk’s J outputs” (p. 61)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Universal.Signed

/-- The input of `attachRawWitnesses`: the length of each job's witness word, the parsed
jobs and the raw witness word. -/
structure WitnessArgs where
  /-- Number of witness bits consumed per job. -/
  clock : ℕ
  /-- The parsed jobs in order, repetitions included. -/
  jobs : List (List Bool)
  /-- The raw witness word, including its unused suffix. -/
  bits : List Bool

/-- The clock in unary, the framed list of jobs, then the raw witness word. -/
enc_structure eWitnessArgs : WitnessArgs where
  clock : encUnary, jobs : (encList encBits), bits : encBits

private structure PairCursor where
  bits : List Bool
  paired : List (List ℕ × List Bool)

private enc_structure ePairCursor : PairCursor where
  bits : encBits, paired : eReplayJobs

private def pairNext (t : ℕ) (z : Option PairCursor) (job : List Bool) : Option PairCursor :=
  z.bind fun o =>
    if t ≤ o.bits.length then
      some ⟨o.bits.drop t, o.paired ++ [(job.map eBit, o.bits.take t)]⟩
    else none

private def pairFinish (z : Option PairCursor) : Option (List (List ℕ × List Bool)) :=
  z.bind fun o => if o.bits.all (!·) then some o.paired else none

/-- Cut consecutive words of `p.clock` bits from the raw witness, pair them in order with the
parsed jobs (as `eBit` symbols), and accept only if the raw witness is long enough and its
unused suffix is all zero. -/
def attachRawWitnesses (p : WitnessArgs) : Option (List (List ℕ × List Bool)) :=
  pairFinish (p.jobs.foldl (pairNext p.clock) (some ⟨p.bits, []⟩))

private theorem pairFinish_flatten (js : List (List Bool)) {t : ℕ}
    (words : Fin js.length → Fin t → Bool) (suffix : List Bool)
    (init : List (List ℕ × List Bool)) :
    pairFinish (js.foldl (pairNext t)
        (some ⟨(List.ofFn fun i => List.ofFn (words i)).flatten ++ suffix, init⟩)) =
      if suffix.all (!·) then some (init ++ attachReplayWords js words) else none := by
  induction js generalizing init with
  | nil => simp [attachReplayWords, pairFinish]
  | cons job jobs ih =>
    have hpair : attachReplayWords (job :: jobs) words =
        (job.map eBit, List.ofFn (words 0)) :: attachReplayWords jobs (Fin.tail words) := by
      simp only [attachReplayWords, List.ofFn_succ, List.get_cons_zero, Fin.tail]
      rfl
    rw [List.foldl_cons, List.ofFn_succ, List.flatten_cons, List.append_assoc, pairNext,
      Option.bind_some]
    have hw : t ≤ (List.ofFn (words 0) ++
        ((List.ofFn fun i => List.ofFn (words i.succ)).flatten ++ suffix)).length := by
      simp only [List.length_append, List.length_ofFn]
      omega
    simp only [ite_eq_left hw, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
    rw [show (fun i : Fin jobs.length => List.ofFn (words i.succ)) =
      fun i => List.ofFn (Fin.tail words i) from rfl, ih, hpair]
    simp only [List.append_assoc, List.singleton_append]

/-- Writing the job words row by row and then an unused suffix gives exactly the replay
pairing when the suffix is zero, and rejects otherwise. -/
private theorem attachRawWitnesses_ofFn_append (js : List (List Bool)) {t : ℕ}
    (words : Fin js.length → Fin t → Bool) (suffix : List Bool) :
    attachRawWitnesses ⟨t, js, List.ofFn (BitString.blocksEquiv.symm words) ++ suffix⟩ =
      if suffix.all (!·) then some (attachReplayWords js words) else none := by
  simpa only [attachRawWitnesses, BitString.ofFn_blocksEquiv_symm, List.nil_append] using
    pairFinish_flatten js words suffix []

private theorem exists_of_pairFinish_eq_some {t : ℕ} {js : List (List Bool)} {bits : List Bool}
    {init ps : List (List ℕ × List Bool)}
    (h : pairFinish (js.foldl (pairNext t) (some ⟨bits, init⟩)) = some ps) :
    ∃ words : Fin js.length → Fin t → Bool, init ++ attachReplayWords js words = ps := by
  induction js generalizing bits init with
  | nil =>
    refine ⟨finZeroElim, ?_⟩
    simp only [List.foldl_nil, pairFinish, Option.bind_some] at h
    split_ifs at h
    simpa [attachReplayWords] using h
  | cons job jobs ih =>
    rw [List.foldl_cons, pairNext, Option.bind_some] at h
    split_ifs at h with ht
    · change t ≤ bits.length at ht
      obtain ⟨words, hw⟩ := ih h
      refine ⟨Fin.cons (fun i : Fin t => bits[i.val]) words, ?_⟩
      have hword : List.ofFn (fun i : Fin t => bits[i.val]) = bits.take t :=
        List.ext_getElem (by simp only [List.length_ofFn, List.length_take]; omega)
          fun _ _ _ => by simp
      rw [← hw]
      simp [attachReplayWords, List.ofFn_succ, hword]
    · rw [List.foldl_fixed' (f := pairNext t) (a := none) fun _ => rfl] at h
      exact absurd h nofun

/-- A successful attachment pairs each parsed job, in order, with a word of exactly
`p.clock` bits: its output is the replay pairing of some family of job words. -/
theorem exists_of_attachRawWitnesses_eq_some {p : WitnessArgs}
    {ps : List (List ℕ × List Bool)} (h : attachRawWitnesses p = some ps) :
    ∃ words : Fin p.jobs.length → Fin p.clock → Bool, attachReplayWords p.jobs words = ps := by
  simpa only [List.nil_append] using exists_of_pairFinish_eq_some h

private abbrev PairStep := (ℕ × Option PairCursor) × List Bool
private abbrev ePairStep : PairStep ↪ List Bool :=
  encProd (encProd encUnary (encSilentOption ePairCursor)) encBits

private theorem pairNext_degree :
    ComputableInDegree (fun q : PairStep => pairNext q.1.1 q.1.2 q.2)
      ePairStep (encSilentOption ePairCursor) 2 1 := by
  have hclock : ComputableInDegree (fun q : PairStep => q.1.1) ePairStep encUnary 1 1 := by degree
  have harg : ComputableInDegree (fun q : PairStep => q.1.2) ePairStep (encSilentOption ePairCursor)
      1 1 := by degree
  have hjob : ComputableInDegree (fun q : PairStep => q.2) ePairStep encBits 1 1 := by degree
  have hcur := (ComputableInDegree.optionGetD ePairCursor ⟨[], []⟩).comp harg
  have hb : ComputableInDegree PairCursor.bits ePairCursor encBits 1 1 := by degree
  have hp : ComputableInDegree PairCursor.paired ePairCursor eReplayJobs 1 1 := by degree
  have hw := hb.comp hcur
  have htail := ComputableInDegree.bitsDrop.comp (hw.prod hclock)
  have hcut := ComputableInDegree.bitsTake.comp (hw.prod hclock)
  have hadd := (ComputableInDegree.snoc eReplayArgs).comp
    ((hp.comp hcur).prod ((computableInDegree_map_eBit.comp hjob).prod
      (ComputableInDegree.bitsToList.comp hcut)))
  have hsome : ComputableInDegree some ePairCursor (encSilentOption ePairCursor) 1 1 :=
    ComputableInDegree.optionSome
  have hnext : ComputableInDegree (fun q : PairStep =>
      let z := q.1.2.getD ⟨[], []⟩
      some (PairCursor.mk (z.bits.drop q.1.1) (z.paired ++ [(q.2.map eBit, z.bits.take q.1.1)])))
      ePairStep (encSilentOption ePairCursor) 2 1 :=
    (hsome.comp ((htail.prod hadd).of_enc_eq fun _ => rfl)).mono (by decide) (by decide)
  have hlen := ComputableInOWithOutput.lengthUnary.computableInDegree DegreeBounded.self
    DegreeBounded.self (show 1 ≤ 1 from le_rfl)
  have hle := ComputableInOWithOutput.unaryLe.computableInDegree
    (⟨1, fun _ => by simp⟩) (DegreeBounded.self.add_const 1) (show 1 ≤ 2 by decide)
  have hfit := hle.comp (hclock.prod (hlen.comp hw))
  have hbad := ComputableInDegree.const (encIn := ePairStep)
    (encMid := encSilentOption ePairCursor) none
  have h := ComputableInDegree.ite_le hfit hnext hbad (d := 2) (e := 1)
    (by decide) (by decide)
  refine (ComputableInDegree.ite_le ((ComputableInDegree.isSome ePairCursor).comp harg)
    h hbad (by decide) (by decide)).of_enc_eq fun q => ?_
  obtain ⟨⟨t, o⟩, j⟩ := q
  cases o with
  | none => rfl
  | some o =>
    simp only [Function.comp_apply, Option.isSome_some, ite_true,
      Option.getD_some, decide_eq_true_eq, pairNext, Option.bind_some]

private def pairingSize : Option PairCursor → ℕ
  | none => 0
  | some c => 6 * c.bits.length + (eReplayJobs c.paired).length

private theorem encode_pairCursor_le (z : Option PairCursor) :
    ((encSilentOption ePairCursor) z).length ≤ pairingSize z + 2 := by
  cases z with
  | none => decide
  | some z =>
    simp only [pairingSize, encSilentOption_some, ePairCursor_apply, encBits_apply,
      List.length_cons, length_encProd]
    omega

private theorem pairNext_size_le (t : ℕ) (z : Option PairCursor) (job : List Bool) :
    pairingSize (pairNext t z job) ≤ pairingSize z + 6 * (2 * job.length + 1) := by
  cases z with
  | none => simp [pairNext, pairingSize]
  | some z =>
    simp only [pairNext, Option.bind_some]
    by_cases h : t ≤ z.bits.length
    · simp only [ite_eq_left h, pairingSize, eReplayJobs, encList_append, encList_cons,
        encList_nil, List.append_nil, List.length_append, length_delimit, eReplayArgs,
        length_encProd, List.length_drop]
      have hjob := length_encList_map_eBit_le job
      have hword := length_encList_le encBool (z.bits.take t) (b := 1)
        (fun s _ => by simp only [encBool_apply, List.length_singleton, le_rfl])
      rw [List.length_take, Nat.min_eq_left h] at hword
      omega
    · simp only [ite_eq_right h, pairingSize, Nat.zero_le]

private theorem fold_pairNext_size_le (t : ℕ) (z : Option PairCursor) (js : List (List Bool)) :
    pairingSize (js.foldl (pairNext t) z) ≤ pairingSize z + 6 * ((encList encBits) js).length := by
  induction js generalizing z with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons]
    have h := ih (pairNext t z j)
    have hj := pairNext_size_le t z j
    simp only [encList_cons, encBits_apply, List.length_append, length_delimit]
    omega

private def beginPairing (p : WitnessArgs) : Option PairCursor := some ⟨p.bits, []⟩

private theorem beginPairing_degree :
    ComputableInDegree beginPairing eWitnessArgs (encSilentOption ePairCursor) 1 1 := by
  have hb : ComputableInDegree WitnessArgs.bits eWitnessArgs encBits 1 1 := by degree
  have hj := ComputableInDegree.const (encIn := eWitnessArgs) (encMid := eReplayJobs) []
  have hc : ComputableInDegree (fun q : WitnessArgs => PairCursor.mk q.bits [])
      eWitnessArgs ePairCursor 1 1 := (hb.prod hj).of_enc_eq fun _ => rfl
  exact (ComputableInDegree.optionSome (enc₁ := ePairCursor)
    (enc := encSilentOption ePairCursor)).comp hc

private def collectPairs (a : WitnessArgs) : Option PairCursor :=
  a.jobs.foldl (pairNext a.clock) (beginPairing a)

private theorem collectPairs_degree :
    ComputableInDegree collectPairs eWitnessArgs (encSilentOption ePairCursor) 3 1 := by
  let size (a : WitnessArgs) := (eWitnessArgs a).length
  let B (a : WitnessArgs) := 6 * (size a + 1)
  have hw : ComputableInDegree WitnessArgs.clock eWitnessArgs encUnary 1 1 := by degree
  have hj : ComputableInDegree WitnessArgs.jobs eWitnessArgs (encList encBits) 1 1 := by degree
  have hspan (a : WitnessArgs) :
      a.clock + ((encList encBits) a.jobs).length + a.bits.length + 2 ≤ size a := by
    simp only [size, eWitnessArgs_apply, length_encProd, encUnary_apply, encBits_apply,
      List.length_replicate]
    omega
  have hstate (a : WitnessArgs) (i : ℕ) :
      ((encSilentOption ePairCursor) ((a.jobs.take i).foldl (pairNext a.clock)
        (beginPairing a))).length ≤ B a := by
    have h := fold_pairNext_size_le a.clock (beginPairing a) (a.jobs.take i)
    have he := encode_pairCursor_le ((a.jobs.take i).foldl (pairNext a.clock) (beginPairing a))
    have hsub := length_encList_take_le encBits a.jobs i
    have hf := hspan a
    have hi : pairingSize (beginPairing a) = 6 * a.bits.length := by
      simp [beginPairing, pairingSize, eReplayJobs]
    rw [hi] at h
    dsimp only [B]
    omega
  have hB : DegreeBounded size B 1 := ⟨6, fun a => by simp [B]⟩
  exact ComputableInDegree.foldlWith hw hj beginPairing_degree pairNext_degree hB
    fun a i _ => hstate a i

private theorem allZero_degree :
    ComputableInDegree (fun bits : List Bool => bits.all (!·)) encBits encBool 1 0 := by
  have hfold (bits : List Bool) (b : Bool) :
      bits.foldl (fun b u => b && !u) b = (b && bits.all (!·)) := by
    induction bits generalizing b with
    | nil => simp
    | cons u us ih => simp [ih, Bool.and_assoc]
  have h := (ComputableInOWithOutput.foldl_bits_finite encBool (fun b u => b && !u)
    true).computableInDegree (DegreeBounded.self : DegreeBounded List.length List.length 1)
    (DegreeBounded.const (d := 0) 0) (by decide)
  exact h.of_enc_eq fun bits => by rw [hfold, Bool.true_and]

/-- The optional result of `attachRawWitnesses`: `encSilentOption` of the framed batch encoding
`eReplayJobs`. -/
abbrev eAttachedWitnesses : Option (List (List ℕ × List Bool)) ↪ List Bool :=
  encSilentOption eReplayJobs

private theorem pairFinish_degree :
    ComputableInDegree pairFinish (encSilentOption ePairCursor) eAttachedWitnesses 1 1 := by
  have hraw : ComputableInDegree PairCursor.bits ePairCursor encBits 1 1 := by degree
  have hlist : ComputableInDegree PairCursor.paired ePairCursor eReplayJobs 1 1 := by degree
  have hdata := ComputableInDegree.optionGetD ePairCursor ⟨[], []⟩
  have hzero := allZero_degree.comp (hraw.comp hdata)
  have hsome : ComputableInDegree some eReplayJobs eAttachedWitnesses 1 1 :=
    ComputableInDegree.optionSome
  have hres := hsome.comp (hlist.comp hdata)
  have hnone := ComputableInDegree.const (encIn := encSilentOption ePairCursor)
    (encMid := eAttachedWitnesses) none
  have h := ComputableInDegree.ite_le hzero hres hnone (d := 1) (e := 1) (by decide) (by decide)
  refine (ComputableInDegree.ite_le (ComputableInDegree.isSome ePairCursor)
    h hnone (by decide) (by decide)).of_enc_eq fun p => ?_
  cases p <;> rfl

/-- A fixed multitape machine computes `attachRawWitnesses` in cubic time and space, with an
encoded output of linear size. -/
theorem attachRawWitnesses_degree :
    ComputableInDegree attachRawWitnesses eWitnessArgs eAttachedWitnesses 3 1 :=
  (pairFinish_degree.comp collectPairs_degree).mono (by decide) (by decide)

/-- For at most `m` jobs, summing over raw witness words of `m * t` bits counts each family
of job words once, because the unused suffix must be zero. -/
private theorem sum_attachRawWitnesses (d : Desc) (js : List (List Bool)) (m t : ℕ)
    (hm : js.length ≤ m) :
    (∑ v : BitString (m * t),
        if (attachRawWitnesses ⟨t, js, List.ofFn v⟩).any (checkReplayJobs d) then (1 : ℤ) else 0) =
      ∑ words : Fin js.length → Fin t → Bool,
        if checkReplayJobs d (attachReplayWords js words) then (1 : ℤ) else 0 := by
  classical
  let k := (m - js.length) * t
  have he : m * t = js.length * t + k := by
    rw [show k = (m - js.length) * t from rfl, ← Nat.add_mul, Nat.add_sub_of_le hm]
  let score (v : List Bool) : ℤ :=
    if (attachRawWitnesses ⟨t, js, v⟩).any (checkReplayJobs d) then 1 else 0
  change (∑ v : BitString (m * t), score (List.ofFn v)) = _
  conv_lhs => rw [he]
  rw [BitString.sum_ofFn_append (js.length * t) k score, ← BitString.blocksEquiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun words _ => ?_
  rw [Fintype.sum_eq_single (fun _ => false) fun v hv => ?_]
  · simp [score, attachRawWitnesses_ofFn_append]
  · have hz : (List.ofFn v).all (!·) = false := by
      simpa [List.all_eq_true, funext_iff] using hv
    simp [score, attachRawWitnesses_ofFn_append, hz]

/-- Read a raw chunk and its raw witness word, and accept exactly when the resulting batch
is well formed and every private job accepts. -/
@[expose] def acceptRawReplay (d : Desc) (width cap fuel clock : ℕ) (bits word : List Bool) :
    Bool :=
  (readChunk width cap fuel bits).any fun js =>
    (attachRawWitnesses ⟨clock, js, word⟩).any (checkReplayJobs d)

/-- The count of a raw chunk is the number of raw witness words of `n ^ 21` bits that
`acceptRawReplay` accepts with `n ^ 20` bits per job. A chunk has at most `n` jobs, and the
unused suffix must be zero, so each family of job words is counted once. -/
theorem chunkCount_eq_sum_acceptRawReplay (d : Desc) (n : ℕ) (bits : List Bool) :
    chunkCount n d bits =
      ∑ v : BitString (n ^ 21),
        if acceptRawReplay d (headerWidth n) n.sqrt (n / 8) (n ^ 20) bits (List.ofFn v)
        then (1 : ℤ) else 0 := by
  rw [chunkCount_eq_sum_checkReplayJobs d n bits]
  cases h : readChunk (headerWidth n) n.sqrt (n / 8) bits with
  | none => simp [acceptRawReplay, h]
  | some js =>
    have hj := (readChunk_bounds h).1
    have hmul : n ^ 21 = n * n ^ 20 := pow_succ' n 20
    conv_rhs => rw [hmul]
    simpa only [acceptRawReplay, h, Option.any_some, Option.elim_some] using
      (sum_attachRawWitnesses d js n (n ^ 20) (by omega)).symm

end Cslib.WordRAM.RegisterTrace.Jobs
