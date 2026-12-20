/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Time
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialQueries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Clocks and supported bounds for the modular choice stage

Each key callback receives the seed selected by the modular index. Selection and serialization
run on the primitive prefix, and the external adversary payload is accessed by linear cuts.
For the zero-link branch, only the key and encrypted-link prefix enters the artifact machine;
its encoded public output and the remaining raw tape are the two arguments of the adversary's
native choice machine.

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledSelectorInput`: framed primitive metadata and the
  three selector blocks.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.choiceCost`: branchwise native
  time and workspace costs of the modular choice.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledChoiceJob.exists_link_time_bound`: native
  time/workspace bound for the encrypted-link choice branch.
* `Cslib.Crypto.Homomorphic.Leveled.exists_zeroLinkChoose_time_bound`: native time/workspace
  bound for the zero-link choice branch.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.exists_choiceCost`: composed
  native time/workspace bound for the complete modular choice stage.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.zeroChoice_bounds_of_allocated` and
  `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.linkJob_bounds_of_allocated`:
  supported primitive size and callback bounds on allocated choice tapes.
-/

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing.MultiTapeTM

namespace ModLeveledChoiceJob

/-- Original capped modular index for one selector block. -/
@[expose] public def index (bound width : ℕ) (seed : List Bool) :=
  min bound (BitString.binaryValue (seed.take width) % bound)

/-- All key seeds presented to the original link choice, in their actual order. -/
@[expose] public def linkSeeds (j : ModLeveledChoiceJob) : List (List Bool) :=
  let m := j.primitive
  let i := index m.depth m.indexCoins j.seed
  linkKeySeeds (m.depth - i - 1) i m.keyCoins ((j.seed.drop m.indexCoins).drop m.indexCoins)

private theorem linkSeeds_length_le (j : ModLeveledChoiceJob) :
    j.linkSeeds.length ≤ (encModLeveledChoiceJob j).length + 1 := by
  have hn := encModLeveledPrimitiveParameters_depth_length_le j.primitive
  have hp := encModLeveledChoiceJob_primitive_length_le j
  simp only [encUnary_apply, List.length_replicate] at hn
  have hrle : index j.primitive.depth j.primitive.indexCoins j.seed ≤ j.primitive.depth :=
    Nat.min_le_left _ _
  simp only [linkSeeds, linkKeySeeds, List.length_append, BitString.length_listRows,
    List.length_cons]
  omega

private theorem length_job_with_keys_le (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool) (seeds : List (List Bool)) :
    (encProd encModLeveledChoiceJob encGeneratedKeyRows
      (j, seeds.map (evalK j.primitive.n))).length ≤
      2 * (encModLeveledChoiceJob j).length + 1 +
        seeds.length *
          (2 * listMax (fun w => (encProd encBits encBits (evalK j.primitive.n w)).length) seeds +
            1) := by
  rw [length_encProd]
  exact Nat.add_le_add_left
    (length_encList_map_le_listMax (encProd encBits encBits) (evalK j.primitive.n) seeds) _

/-- The saved link choice runs its key callbacks on the actual seed rows. The fixed polynomial
covers selector arithmetic, materializing the saved context and the encoded key lengths.
The clock of a key generation occurs linearly per row and peak workspace occurs once. -/
public theorem exists_link_time_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧
      ∀ (evalK : ℕ → List Bool → List Bool × List Bool) (T S : ℕ × List Bool → ℕ),
      ComputableInOWithOutput (fun p => evalK p.1 p.2) (encProd encUnary encBits)
        (encProd encBits encBits) T S →
      let K := fun j : ModLeveledChoiceJob => listMax
        (fun w => (encProd encBits encBits (evalK j.primitive.n w)).length) j.linkSeeds
      ComputableInOWithOutput
        (fun j : ModLeveledChoiceJob => Scheme.chooseModLinkCoins evalK j.primitive.n
        j.primitive.indexCoins j.primitive.keyCoins j.primitive.depth j.primitive.capacity j.pk
        j.seed) encModLeveledChoiceJob (Encryption.encChoiceOut encBool)
        (fun j => P ((encModLeveledChoiceJob j).length + K j) + (j.linkSeeds.length + 1) *
          listMax (fun w => T (j.primitive.n, w)) j.linkSeeds)
        (fun j => P ((encModLeveledChoiceJob j).length + K j) +
          listMax (fun w => S (j.primitive.n, w)) j.linkSeeds) := by
  let r (j : ModLeveledChoiceJob) := index j.primitive.depth j.primitive.indexCoins j.seed
  let k (j : ModLeveledChoiceJob) :=
    index j.primitive.capacity j.primitive.indexCoins (j.seed.drop j.primitive.indexCoins)
  have hp := encModLeveledChoiceJob_primitive_polyTime .id'
  have hi := encModLeveledPrimitiveParameters_indexCoins_polyTime hp
  have hd := encModLeveledPrimitiveParameters_depth_polyTime hp
  have hs := encModLeveledChoiceJob_seed_polyTime .id'
  have hdrop := ComputableInPolyTime.bitsDropWithInput hs hi
  have hr : ComputableInPolyTime r encModLeveledChoiceJob encUnary :=
    computableInPolyTime_min_binaryValue_mod hd (.bitsTakeWithInput hs hi)
  have hk : ComputableInPolyTime k encModLeveledChoiceJob encUnary :=
    computableInPolyTime_min_binaryValue_mod
      (encModLeveledPrimitiveParameters_capacity_polyTime hp) (.bitsTakeWithInput hdrop hi)
  obtain ⟨g, _, htdeg⟩ := ((hr.unary_lt' hd).bool_and'
    (hk.unary_lt' (encModLeveledPrimitiveParameters_capacity_polyTime hp))).exists_degree
  obtain ⟨P, hP, d, hlink⟩ := linkChoice_time_bound
    (n := fun j : ModLeveledChoiceJob => j.primitive.n) (after := r) (cut := k)
    (before := fun j => j.primitive.depth - r j - 1) (width := fun j => j.primitive.keyCoins)
    (pk := ModLeveledChoiceJob.pk)
    (tape := fun j => (j.seed.drop j.primitive.indexCoins).drop j.primitive.indexCoins)
    (encModLeveledPrimitiveParameters_n_polyTime hp) ((hd.unary_sub' hr).unary_sub' (.const 1)) hr
    (encModLeveledPrimitiveParameters_keyCoins_polyTime hp) hk
    (encModLeveledChoiceJob_pk_polyTime .id') (.bitsDropWithInput hdrop hi)
  obtain ⟨q, hq⟩ := hP.exists_polynomial_le
  let post (s : ℕ) := 2 * s + 1 + (s + 1) * (2 * s + 1) + 1
  refine ⟨fun s => (s + 1) ^ g + s + q.eval s + (s + 2) * ((s + 1) * (s + 1)) + post s ^ d,
    ?_, fun x y h => ?_, fun evalK T S heval => ?_⟩
  · dsimp only [post]
    fun_prop
  · have := q.monotone_eval h
    dsimp only [post]
    gcongr
  have hresult := ComputableInOWithOutput.ite htdeg.inO (hlink evalK T S heval)
    (ComputableInOWithOutput.const (encIn := encModLeveledChoiceJob)
      (encMid := Encryption.encChoiceOut encBool) Scheme.rejectLinkChoice)
  let K (j : ModLeveledChoiceJob) :=
    listMax (fun w => (encProd encBits encBits (evalK j.primitive.n w)).length) j.linkSeeds
  have reduceTime (j : ModLeveledChoiceJob) :
      let size := (encModLeveledChoiceJob j).length
      let len := (encProd encModLeveledChoiceJob encGeneratedKeyRows
        (j, j.linkSeeds.map (evalK j.primitive.n))).length
      (size + 1) ^ g + size + P size + (j.linkSeeds.length + 1) * (j.linkSeeds.length * (K j + 1)) +
        (len + 1) ^ d ≤ (size + K j + 1) ^ g + (size + K j) + q.eval (size + K j) +
        (size + K j + 2) * ((size + K j + 1) * (size + K j + 1)) + post (size + K j) ^ d := by
    intro size len
    set s := size + K j
    have hN : j.linkSeeds.length ≤ s + 1 := (linkSeeds_length_le j).trans (by omega)
    have hlen := length_job_with_keys_le j evalK j.linkSeeds
    have hmul := Nat.mul_le_mul hN (show 2 * K j + 1 ≤ 2 * s + 1 by omega)
    have := Nat.pow_le_pow_left (show len + 1 ≤ post s by
      dsimp only [len, post, s, size, K] at hlen hmul ⊢
      omega) d
    have := Nat.mul_le_mul (show j.linkSeeds.length + 1 ≤ s + 2 by omega)
      (Nat.mul_le_mul hN (show K j + 1 ≤ s + 1 by omega))
    have := Nat.pow_le_pow_left (show size + 1 ≤ s + 1 by omega) g
    have := (hq size).2.trans (q.monotone_eval (Nat.le_add_right size (K j)))
    dsimp only [s] at *
    omega
  refine (hresult.mono 2 (fun j => ?_) (fun j => ?_)).of_enc_eq fun j => ?_
  · have hred := reduceTime j
    dsimp only [Function.comp_apply]
    split_ifs <;> simp only [linkSeeds, r, K, Nat.mul_add] at hred ⊢ <;> omega
  · have hred := reduceTime j
    have hsmall := Nat.le_mul_of_pos_left (j.linkSeeds.length * (K j + 1))
      (Nat.add_pos_right j.linkSeeds.length zero_lt_one)
    dsimp only [Function.comp_apply]
    split_ifs <;> simp only [linkSeeds, r, K] at hred hsmall ⊢ <;> omega
  · refine congrArg (Encryption.encChoiceOut encBool) ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ite_and]
    rfl

private theorem length_linkSeeds (j : ModLeveledChoiceJob) (hD : 0 < j.primitive.depth) :
    j.linkSeeds.length = j.primitive.depth := by
  have hr := Nat.mod_lt (BitString.binaryValue (j.seed.take j.primitive.indexCoins)) hD
  simp only [linkSeeds, linkKeySeeds, index, Nat.min_eq_right (Nat.le_of_lt hr),
    List.length_append, BitString.length_listRows, List.length_cons]
  omega

private theorem length_of_mem_linkSeeds {j : ModLeveledChoiceJob} (hD : 0 < j.primitive.depth)
    (hseed : 2 * j.primitive.indexCoins + j.primitive.depth * j.primitive.keyCoins ≤ j.seed.length)
    {seed : List Bool} (hm : seed ∈ j.linkSeeds) : seed.length = j.primitive.keyCoins := by
  let r := index j.primitive.depth j.primitive.indexCoins j.seed
  have hr : r < j.primitive.depth := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.mod_lt _ hD)
  have hc : (j.primitive.depth - r - 1 + 1) * j.primitive.keyCoins ≤
      j.primitive.depth * j.primitive.keyCoins := Nat.mul_le_mul_right _ (by omega)
  simp only [linkSeeds, linkKeySeeds, List.mem_append, List.mem_cons] at hm
  rcases hm with h | h | h
  · exact BitString.length_of_mem_listRows h
  · subst seed
    simp only [List.length_take, List.length_drop]
    apply Nat.min_eq_left
    rw [Nat.add_mul, Nat.one_mul] at hc
    dsimp only [r] at hc
    omega
  · exact BitString.length_of_mem_listRows h

end ModLeveledChoiceJob

public section

/-- The three actual selector blocks and the compact primitive runtime metadata. -/
structure ModLeveledSelectorInput where
  /-- Compact primitive runtime metadata. -/
  primitive : ModLeveledPrimitiveParameters
  /-- First selector block choosing the branch hop. -/
  hopBits : List Bool
  /-- Second selector block choosing the reverse index. -/
  reverseBits : List Bool
  /-- Third selector block choosing the bit index. -/
  bitBits : List Bool

/-- Right-nested encoding of framed primitive parameters and the three selector blocks. -/
enc_structure encModLeveledSelectorInput : ModLeveledSelectorInput where
  primitive : encModLeveledPrimitiveParameters, hopBits : encBits, reverseBits : encBits,
  bitBits : encBits

namespace ModLeveledGameParameters

/-- Read three contiguous width-sized blocks. On short tapes the cuts retain their raw length. -/
@[expose] def selectorInput (x : ChoiceInput) : ModLeveledSelectorInput :=
  let i := x.parameters.primitive.indexCoins
  let t := x.tape
  ⟨x.parameters.primitive, t.take i, (t.drop i).take i, ((t.drop i).drop i).take i⟩

/-- Original modular selector, including the two zero-range fallback cases and rejection. -/
@[expose] def selectorTag (x : ModLeveledSelectorInput) : Bool × Bool :=
  let D := x.primitive.depth
  let C := x.primitive.capacity
  if 0 < D ∧ 0 < C then
    let hop := min 3 (BitString.binaryValue x.hopBits % 3)
    if hop = 0 then (false, false) else if hop = 1 then (false, true)
    else if min D (BitString.binaryValue x.reverseBits % D) = 0 then
      if min C (BitString.binaryValue x.bitBits % C) = 0 then (true, false) else (true, true)
    else (true, true)
  else (true, false)

/-- The link receives two selector blocks and the allocated primitive key-generation prefix. -/
@[expose] def linkJob (x : ChoiceInput) : ModLeveledChoiceJob :=
  let m := x.parameters.primitive
  ⟨m, x.targetKey, (x.tape.drop m.indexCoins).take (2 * m.indexCoins + m.depth * m.keyCoins)⟩

/-- The zero-link branch uses the common payload following all three selector blocks. -/
@[expose] def zeroInput (x : ChoiceInput) : ChoiceInput :=
  let i := x.parameters.primitive.indexCoins
  ⟨x.parameters, x.targetKey, ((x.tape.drop i).drop i).drop i⟩

private theorem selectorTag_poly : ComputableInPolyTime selectorTag encModLeveledSelectorInput
    (encProd encBool encBool) := by
  have hprim := encModLeveledSelectorInput_primitive_polyTime .id'
  have _ := computableInPolyTime_min_binaryValue_mod (.const 3)
    (encModLeveledSelectorInput_hopBits_polyTime .id')
  have _ := computableInPolyTime_min_binaryValue_mod
    (encModLeveledPrimitiveParameters_depth_polyTime hprim)
    (encModLeveledSelectorInput_reverseBits_polyTime .id')
  have _ := computableInPolyTime_min_binaryValue_mod
    (encModLeveledPrimitiveParameters_capacity_polyTime hprim)
    (encModLeveledSelectorInput_bitBits_polyTime .id')
  realize_ppt [selectorTag]

private theorem tag_linear (a b : Bool) : ComputableInOWithOutput (tagLeveledChoice a b)
    (Encryption.encChoiceOut encBool) (Encryption.encChoiceOut encBool)
    (fun x => (Encryption.encChoiceOut encBool x).length)
    (fun x => (Encryption.encChoiceOut encBool x).length) := by
  have htag := (ComputableInOWithOutput.const (encIn := Encryption.encChoiceOut encBool)
    (encMid := encBits) [a, b]).append (g := fun x : Encryption.ChoiceOut Bool => a :: b :: x.state)
    (encOut := encBits) (Encryption.encChoiceOut_state_inO encBool) (fun _ => rfl)
  refine (Encryption.encChoiceOut_mk_inO encBool
    (Encryption.encChoiceOut_toMessagePair_inO encBool) htag).mono 3 (fun _ => ?_) (fun _ => ?_)
  · dsimp
    omega
  · dsimp
    omega

private theorem swap_linear : ComputableInOWithOutput swapLeveledChoice
    (Encryption.encChoiceOut encBool) (Encryption.encChoiceOut encBool)
    (fun x => (Encryption.encChoiceOut encBool x).length)
    (fun x => (Encryption.encChoiceOut encBool x).length) := by
  have hmsgProd := (ComputableInOWithOutput.of_eq (encIn := encMessagePair encBool)
    (encMid := encProd encBool encBool) (f := fun m : MessagePair Bool => (m.msg₀, m.msg₁))
    (fun _ => rfl)).comp_linear (Encryption.encChoiceOut_toMessagePair_inO encBool)
  have hswap := (hmsgProd.snd'.prod hmsgProd.fst').of_enc_eq
    (encC := encMessagePair encBool) (g := fun x => MessagePair.mk x.msg₁ x.msg₀) (fun _ => rfl)
  refine (Encryption.encChoiceOut_mk_inO encBool hswap
    (Encryption.encChoiceOut_state_inO encBool)).mono 3 (fun _ => by omega) (fun _ => by omega)

/-- The exact lazy clock of the selected branch of the original choice. -/
@[expose] def choiceBranchCost (link : ModLeveledChoiceJob → ℕ) (zero : ChoiceInput → ℕ)
    (x : ChoiceInput) : ℕ :=
  let tag := selectorTag (selectorInput x)
  if tag.1 then (if tag.2 then 0 else zero (zeroInput x)) else link (linkJob x)

/-- The raw chooser evaluates only the selected link or zero-link payload. -/
theorem choose_eq_dispatch
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool) (x : ChoiceInput) :
    let z := zeroInput x
    let j := linkJob x
    let m := j.primitive
    let link := Scheme.chooseModLinkCoins evalK m.n m.indexCoins m.keyCoins m.depth m.capacity
      j.pk j.seed
    let zero := zeroLinkChooseCoins evalK evalE evalCh m.n m.depth m.capacity m.keyCoins m.encCoins
      z.targetKey z.tape
    let tag := selectorTag (selectorInput x)
    x.parameters.choose evalK evalE evalCh x.targetKey x.tape =
      if tag.1 then (if tag.2 then rejectLeveledChoice else tagLeveledChoice true false zero)
      else (if tag.2 then tagLeveledChoice false true (swapLeveledChoice link)
        else tagLeveledChoice false false link) := by
  dsimp only [choose, modLeveledChooseCoins, selectorInput, selectorTag, zeroInput, linkJob]
  rw [show 3 * x.parameters.primitive.indexCoins = x.parameters.primitive.indexCoins +
    (x.parameters.primitive.indexCoins + x.parameters.primitive.indexCoins) by omega]
  simp only [List.drop_drop, Nat.add_assoc]
  by_cases hpos : 0 < x.parameters.primitive.depth ∧ 0 < x.parameters.primitive.capacity
  · simp only [hpos, and_self, ↓reduceIte]
    by_cases h0 :
        min 3 (BitString.binaryValue (x.tape.take x.parameters.primitive.indexCoins) % 3) = 0
    · simp only [h0, ↓reduceIte, Bool.false_eq_true]
    · by_cases h1 :
          min 3 (BitString.binaryValue (x.tape.take x.parameters.primitive.indexCoins) % 3) = 1
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true]
      · simp only [h0, h1, ↓reduceIte]
        by_cases hr : min x.parameters.primitive.depth
            (BitString.binaryValue ((x.tape.drop x.parameters.primitive.indexCoins).take
              x.parameters.primitive.indexCoins) % x.parameters.primitive.depth) = 0 <;>
          by_cases hb : min x.parameters.primitive.capacity
            (BitString.binaryValue ((x.tape.drop (x.parameters.primitive.indexCoins +
              x.parameters.primitive.indexCoins)).take x.parameters.primitive.indexCoins) %
              x.parameters.primitive.capacity) = 0 <;>
          simp only [hr, hb, ↓reduceIte, Bool.false_eq_true]
  · simp only [hpos, ↓reduceIte, Bool.false_eq_true]

/-- Two native branch certificates compose with the original selector, swap and tags. Only
the compact selector and primitive metadata are passed to polynomial preprocessing. -/
theorem exists_choose_dispatch_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧
    ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (TL SL : ModLeveledChoiceJob → ℕ) (TZ SZ : ChoiceInput → ℕ),
    ComputableInOWithOutput
      (fun j : ModLeveledChoiceJob => Scheme.chooseModLinkCoins evalK j.primitive.n
      j.primitive.indexCoins j.primitive.keyCoins j.primitive.depth j.primitive.capacity
      j.pk j.seed)
      encModLeveledChoiceJob (Encryption.encChoiceOut encBool) TL SL →
    ComputableInOWithOutput (fun x : ChoiceInput => zeroLinkChooseCoins evalK evalE evalCh
      x.parameters.primitive.n x.parameters.primitive.depth x.parameters.primitive.capacity
      x.parameters.primitive.keyCoins x.parameters.primitive.encCoins x.targetKey x.tape)
      encModLeveledChoiceReplay (Encryption.encChoiceOut encBool) TZ SZ →
    ComputableInOWithOutput (fun x : ChoiceInput =>
        x.parameters.choose evalK evalE evalCh x.targetKey x.tape)
      encModLeveledChoiceReplay (Encryption.encChoiceOut encBool)
      (fun x => (encModLeveledChoiceReplay x).length +
        P (encModLeveledSelectorInput (selectorInput x)).length + choiceBranchCost TL TZ x)
      (fun x => (encModLeveledChoiceReplay x).length +
        P (encModLeveledSelectorInput (selectorInput x)).length + choiceBranchCost SL SZ x) := by
  obtain ⟨d, _, hwd⟩ := (show ComputableInPolyTime (fun p : ModLeveledPrimitiveParameters =>
      2 * p.indexCoins + p.depth * p.keyCoins) encModLeveledPrimitiveParameters encUnary by
    fun_prop).exists_degree
  obtain ⟨e, _, hsd⟩ := selectorTag_poly.exists_degree
  let P := fun n : ℕ => (n + 1) ^ d + (n + 1) ^ e
  refine ⟨P, ?_, fun x y h => ?_, fun evalK evalE evalCh TL SL TZ SZ hl hz => ?_⟩
  · dsimp only [P]
    fun_prop
  · dsimp only [P]
    gcongr
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear
    encModLeveledChoiceReplay_parameters_inO
  have hi := encModLeveledPrimitiveParameters_indexCoins_inO.comp_linear hp
  have htake := ComputableInOWithOutput.of_linear ComputableInDegree.bitsTake
  have hdrop := ComputableInOWithOutput.of_linear ComputableInDegree.bitsDrop
  have hrem := hdrop.comp_linear (encModLeveledChoiceReplay_tape_inO.prod hi)
  have hrest := hdrop.comp_linear (hrem.prod hi)
  have htag := hsd.inO.comp (encModLeveledSelectorInput_mk_inO hp
    (htake.comp_linear (encModLeveledChoiceReplay_tape_inO.prod hi))
    (htake.comp_linear (hrem.prod hi)) (htake.comp_linear (hrest.prod hi)))
  have hlink := hl.comp (encModLeveledChoiceJob_mk_inO hp encModLeveledChoiceReplay_targetKey_inO
    (htake.comp_linear (hrem.prod (hwd.inO.comp hp))))
  have hzero := hz.comp (encModLeveledChoiceReplay_mk_inO encModLeveledChoiceReplay_parameters_inO
    encModLeveledChoiceReplay_targetKey_inO (hdrop.comp_linear (hrest.prod hi)))
  have hraw := ComputableInOWithOutput.ite htag.fst'
    (ComputableInOWithOutput.ite htag.snd'
      (ComputableInOWithOutput.const (encIn := encModLeveledChoiceReplay)
        (encMid := Encryption.encChoiceOut encBool) rejectLeveledChoice)
      ((tag_linear true false).comp_linear hzero))
    (ComputableInOWithOutput.ite htag.snd'
      ((tag_linear false true).comp_linear (swap_linear.comp_linear hlink))
      ((tag_linear false false).comp_linear hlink))
  refine (hraw.mono 64 ?_ ?_).of_enc_eq (fun x =>
    congrArg (Encryption.encChoiceOut encBool) (choose_eq_dispatch evalK evalE evalCh x))
  all_goals
    intro x
    have h : ((encModLeveledPrimitiveParameters x.parameters.primitive).length + 1) ^ d ≤
        ((encModLeveledSelectorInput (selectorInput x)).length + 1) ^ d :=
      Nat.pow_le_pow_left (by enc_len [encModLeveledSelectorInput_apply,
        encModLeveledSelectorInputFields, selectorInput]) d
    cases h₁ : (selectorTag (selectorInput x)).1 <;>
      cases h₂ : (selectorTag (selectorInput x)).2 <;>
      dsimp only [Function.comp_apply, choiceBranchCost, P, selectorInput, linkJob,
        zeroInput] at h h₁ h₂ ⊢ <;>
      simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] <;> omega

end ModLeveledGameParameters

/-! ## Zero-link choice on the original adversary tape -/

/-- Number of key and encryption bits preceding the adversary's choice bits. -/
@[expose] def ModLeveledPrimitiveParameters.zeroLinkPrefix
    (m : ModLeveledPrimitiveParameters) : ℕ :=
  m.depth * m.keyCoins + m.depth * m.capacity * m.encCoins

/-- Compact input of the zero-link artifact traversal. -/
@[expose] def ModLeveledGameParameters.zeroChoiceJob (p : ModLeveledGameParameters)
    (pk tape : List Bool) : ModLeveledChoiceJob :=
  ⟨p.primitive, pk, tape.take p.primitive.zeroLinkPrefix⟩

/-- The disjoint random rows used by the zero-link key generator. -/
@[expose] def ModLeveledChoiceJob.zeroKeySeeds (j : ModLeveledChoiceJob) : List (List Bool) :=
  BitString.listRows j.primitive.depth j.primitive.keyCoins
    (j.seed.take (j.primitive.depth * j.primitive.keyCoins))

/-- Generated key rows in a compact zero-link job. -/
@[expose] def ModLeveledChoiceJob.zeroKeys (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool) : List (List Bool × List Bool) :=
  j.zeroKeySeeds.map (evalK j.primitive.n)

/-- The native zero-link traversal returns the parameter and structured public artifact. -/
@[expose] def ModLeveledChoiceJob.zeroArtifact (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) :
    ℕ × List (List Bool) × List (List (List Bool)) :=
  let m := j.primitive
  let keys := j.zeroKeys evalK
  (m.n, j.pk :: keys.map Prod.fst, Scheme.encryptKeyLinksCoins evalE m.n m.encCoins m.capacity
    true ((j.pk, (keys.headD ([], [])).2) :: keys)
    ((j.seed.drop (m.depth * m.keyCoins)).take (m.depth * m.capacity * m.encCoins)))

/-- Inputs to the external choice callback after running the compact job. -/
@[expose] def ModLeveledGameParameters.zeroChoiceArg (p : ModLeveledGameParameters)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (pk tape : List Bool) : (ℕ × List Bool) × List Bool :=
  let a := (p.zeroChoiceJob pk tape).zeroArtifact evalK evalE
  ((a.1, encPublicKey a.2), tape.drop p.primitive.zeroLinkPrefix)

/-- The cut through the primitive prefix preserves the original replay on all raw tapes. -/
theorem ModLeveledGameParameters.zeroLinkChooseCoins_eq (p : ModLeveledGameParameters)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (pk tape : List Bool) :
    zeroLinkChooseCoins evalK evalE evalCh p.primitive.n p.primitive.depth p.primitive.capacity
      p.primitive.keyCoins p.primitive.encCoins pk tape =
      evalCh (p.zeroChoiceArg evalK evalE pk tape).1 (p.zeroChoiceArg evalK evalE pk tape).2 := by
  simp [zeroLinkChooseCoins, zeroChoiceArg, zeroChoiceJob, ModLeveledChoiceJob.zeroArtifact,
    ModLeveledChoiceJob.zeroKeys, ModLeveledChoiceJob.zeroKeySeeds,
    ModLeveledPrimitiveParameters.zeroLinkPrefix, List.drop_take,
    List.drop_drop, List.take_take]

private theorem ModLeveledGameParameters.exists_zeroChoice_comp :
    ∃ d : ℕ, ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (TA SA : ModLeveledChoiceJob → ℕ) (TC SC : (ℕ × List Bool) × List Bool → ℕ),
      ComputableInOWithOutput (fun j => j.zeroArtifact evalK evalE) encModLeveledChoiceJob
        (encProd encUnary encPublicKey) TA SA →
      ComputableInOWithOutput (fun x => evalCh x.1 x.2) encChooseCoinsInput
        (Encryption.encChoiceOut encBool) TC SC →
      let cost := fun x : ModLeveledGameParameters.ChoiceInput =>
        (encModLeveledChoiceReplay x).length +
          ((encModLeveledPrimitiveParameters x.parameters.primitive).length + 1) ^ d
      let job := fun x : ModLeveledGameParameters.ChoiceInput =>
        x.parameters.zeroChoiceJob x.targetKey x.tape
      let arg := fun x : ModLeveledGameParameters.ChoiceInput =>
        x.parameters.zeroChoiceArg evalK evalE x.targetKey x.tape
      ComputableInOWithOutput
        (fun x => zeroLinkChooseCoins evalK evalE evalCh x.parameters.primitive.n
        x.parameters.primitive.depth x.parameters.primitive.capacity
        x.parameters.primitive.keyCoins x.parameters.primitive.encCoins x.targetKey x.tape)
        encModLeveledChoiceReplay (Encryption.encChoiceOut encBool)
        (fun x => cost x + TA (job x) + TC (arg x))
        (fun x => cost x + SA (job x) + SC (arg x)) := by
  have hcut : ComputableInPolyTime ModLeveledPrimitiveParameters.zeroLinkPrefix
      encModLeveledPrimitiveParameters encUnary := by
    unfold ModLeveledPrimitiveParameters.zeroLinkPrefix
    fun_prop
  obtain ⟨d, _, hcut⟩ := hcut.exists_degree
  refine ⟨d, fun evalK evalE evalCh TA SA TC SC ha hc => ?_⟩
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear
    encModLeveledChoiceReplay_parameters_inO
  have harg := encModLeveledChoiceReplay_tape_inO.prod (hcut.inO.comp hp)
  have htake := (ComputableInOWithOutput.of_linear ComputableInDegree.bitsTake).comp_linear harg
  have hdrop := (ComputableInOWithOutput.of_linear ComputableInDegree.bitsDrop).comp_linear harg
  have hj := encModLeveledChoiceJob_mk_inO hp encModLeveledChoiceReplay_targetKey_inO htake
  have hencoded := ha.of_enc_eq (encC := encProd encUnary encBits)
    (g := fun j => ((j.zeroArtifact evalK evalE).1, encPublicKey (j.zeroArtifact evalK evalE).2))
    (fun _ => rfl)
  have h := hc.comp ((hencoded.comp hj).prod hdrop)
  simp_rw [ModLeveledGameParameters.zeroLinkChooseCoins_eq]
  apply h.mono 16 <;> intro x <;>
    dsimp only [Function.comp_apply, zeroChoiceJob, zeroChoiceArg] <;>
    omega

/-- The largest key cost on the rows that this job traverses. -/
@[expose] def ModLeveledChoiceJob.zeroKeyMax (j : ModLeveledChoiceJob)
    (f : ℕ × List Bool → ℕ) : ℕ :=
  listMax (fun row => f (j.primitive.n, row)) j.zeroKeySeeds

/-- The actual adjacent key pairs, including the initial placeholder secret. -/
@[expose] def ModLeveledChoiceJob.zeroEdges (j : ModLeveledChoiceJob)
    (keys : List (List Bool × List Bool)) :=
  ((j.pk, (keys.headD ([], [])).2) :: keys).zip keys

/-- Maximum secret width on the adjacent pairs. -/
@[expose] def ModLeveledChoiceJob.zeroWidth (j : ModLeveledChoiceJob)
    (keys : List (List Bool × List Bool)) : ℕ :=
  listMax (fun ((_, secret), _) => secret.length) (j.zeroEdges keys)

/-- The encryption arguments generated by the zero-link artifact, with its actual per-bit
seed slices. No adversary randomness appears in this primitive job. -/
@[expose] def ModLeveledChoiceJob.zeroEncryptionCalls (j : ModLeveledChoiceJob)
    (keys : List (List Bool × List Bool)) : List ((ℕ × List Bool × Bool) × List Bool) :=
  let m := j.primitive
  keyLinkEncryptionCalls m.n m.encCoins m.capacity true
    ((j.pk, (keys.headD ([], [])).2) :: keys)
    ((j.seed.drop (m.depth * m.keyCoins)).take (m.depth * m.capacity * m.encCoins))

/-- Maximum cost over this job's actual zero-link encryption arguments. -/
@[expose] def ModLeveledChoiceJob.zeroLinkMax (j : ModLeveledChoiceJob)
    (keys : List (List Bool × List Bool)) (f : (ℕ × List Bool × Bool) × List Bool → ℕ) : ℕ :=
  listMax f (j.zeroEncryptionCalls keys)

/-- The compact-job size, including the generated keys and the largest participating ciphertext.
It only measures values used by the primitive traversal. -/
@[expose] noncomputable def ModLeveledChoiceJob.zeroSize (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) : ℕ :=
  (encModLeveledPrimitiveParameters j.primitive).length + (encModLeveledChoiceJob j).length +
    (encProd encModLeveledChoiceJob encGeneratedKeyRows (j, j.zeroKeys evalK)).length +
    j.primitive.depth + j.zeroKeyMax (fun x => (encProd encBits encBits (evalK x.1 x.2)).length) +
    j.zeroLinkMax (j.zeroKeys evalK) (fun x => (evalE x.1 x.2).length)

/-- The original zero-link branch has a single native machine. The polynomial for the compact
primitive work precedes all component algorithms and clocks. The final choice receives the
actual correlated artifact and the original suffix on arbitrary raw inputs. -/
theorem exists_zeroLinkChoose_time_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧
      ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
        (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
        (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
        (TC SC : (ℕ × List Bool) × List Bool → ℕ),
      ComputableInOWithOutput (fun x => evalK x.1 x.2) (encProd encUnary encBits)
        (encProd encBits encBits)
        TK SK →
      ComputableInOWithOutput (fun x => evalE x.1 x.2) encBitEncryptionSeed encBits TE SE →
      ComputableInOWithOutput (fun x => evalCh x.1 x.2) encChooseCoinsInput
        (Encryption.encChoiceOut encBool) TC SC →
      let job := fun x : ModLeveledGameParameters.ChoiceInput =>
        x.parameters.zeroChoiceJob x.targetKey x.tape
      let arg := fun x : ModLeveledGameParameters.ChoiceInput =>
        x.parameters.zeroChoiceArg evalK evalE x.targetKey x.tape
      let prep := fun x => (encModLeveledChoiceReplay x).length + P ((job x).zeroSize evalK evalE)
      ComputableInOWithOutput
        (fun x => zeroLinkChooseCoins evalK evalE evalCh x.parameters.primitive.n
        x.parameters.primitive.depth x.parameters.primitive.capacity
        x.parameters.primitive.keyCoins x.parameters.primitive.encCoins x.targetKey x.tape)
        encModLeveledChoiceReplay (Encryption.encChoiceOut encBool)
        (fun x => let j := job x
                  let keys := j.zeroKeys evalK
                  prep x + (j.primitive.depth + 1) * j.zeroKeyMax TK +
                    (j.primitive.depth + 1) * (j.zeroWidth keys + 1) * j.zeroLinkMax keys TE +
                    TC (arg x))
        (fun x => let j := job x
                  prep x + max (j.zeroKeyMax SK) (max (j.zeroLinkMax (j.zeroKeys evalK) SE)
                    (SC (arg x)))) := by
  have hp : ComputableInPolyTime ModLeveledChoiceJob.primitive encModLeveledChoiceJob
      encModLeveledPrimitiveParameters := by fun_prop
  obtain ⟨PK, PL, PP, hPK, hPL, hPP, hart⟩ := exists_zeroLinkArtifact_time_bound
    (encModLeveledPrimitiveParameters_n_polyTime hp)
    (encModLeveledPrimitiveParameters_depth_polyTime hp)
    (encModLeveledPrimitiveParameters_capacity_polyTime hp)
    (encModLeveledPrimitiveParameters_keyCoins_polyTime hp)
    (encModLeveledPrimitiveParameters_encCoins_polyTime hp)
    (challengePk := ModLeveledChoiceJob.pk) (tape := ModLeveledChoiceJob.seed)
    (by fun_prop) (by fun_prop)
  obtain ⟨d, hcomp⟩ := ModLeveledGameParameters.exists_zeroChoice_comp
  obtain ⟨qK, hqK⟩ := hPK.exists_polynomial_le
  obtain ⟨qL, hqL⟩ := hPL.exists_polynomial_le
  obtain ⟨qP, hqP⟩ := hPP.exists_polynomial_le
  let P := fun v : ℕ =>
    (v + 1) ^ d + v + qK.eval v + (v + 1) ^ 3 + 2 * qP.eval v + qL.eval v * (v + 1)
  refine ⟨P, ?_, fun u v huv => ?_, fun evalK evalE evalCh TK SK TE SE TC SC hk he hc => ?_⟩
  · dsimp only [P]
    fun_prop
  · have := qK.monotone_eval huv
    have := qL.monotone_eval huv
    have := qP.monotone_eval huv
    dsimp only [P]
    gcongr
  let K := fun j : ModLeveledChoiceJob =>
    j.zeroKeyMax (fun x => (encProd encBits encBits (evalK x.1 x.2)).length)
  let L := fun j : ModLeveledChoiceJob =>
    j.zeroLinkMax (j.zeroKeys evalK) (fun x => (evalE x.1 x.2).length)
  let size := fun j : ModLeveledChoiceJob =>
    (encProd encModLeveledChoiceJob encGeneratedKeyRows (j, j.zeroKeys evalK)).length
  have ha := hart evalK evalE TK SK TE SE hk he (fun j => j.zeroKeyMax TK)
    (fun j => j.zeroKeyMax SK) K (fun j ks => j.zeroLinkMax ks TE) (fun j ks => j.zeroLinkMax ks SE)
    (fun j ks => j.zeroLinkMax ks (fun x => (evalE x.1 x.2).length)) ModLeveledChoiceJob.zeroWidth
    (fun j _ hj => le_listMax (f := fun w => TK (j.primitive.n, w)) hj)
    (fun j _ hj => le_listMax (f := fun w => SK (j.primitive.n, w)) hj)
    (fun j _ hj =>
      le_listMax (f := fun w => (encProd encBits encBits (evalK j.primitive.n w)).length) hj)
    (fun _ _ _ _ _ hj => le_listMax (f := fun e => e.1.2.length) hj)
    (fun _ _ _ h => le_listMax (f := TE) h) (fun _ _ _ h => le_listMax (f := SE) h)
    (fun _ _ _ h => le_listMax (f := fun x => (evalE x.1 x.2).length) h)
  have hprep (j : ModLeveledChoiceJob) :
      ((encModLeveledPrimitiveParameters j.primitive).length + 1) ^ d +
        (encModLeveledChoiceJob j).length + PK (encModLeveledChoiceJob j).length +
        (j.primitive.depth + 1) * (j.primitive.depth * (K j + 1)) +
        (2 * PP (size j) + PL (size j) * (L j + 1)) ≤ P (j.zeroSize evalK evalE) := by
    let v := j.zeroSize evalK evalE
    have hv : v = (encModLeveledPrimitiveParameters j.primitive).length +
        (encModLeveledChoiceJob j).length + size j + j.primitive.depth + K j + L j := rfl
    have := (hqK _).2.trans (qK.monotone_eval (by omega : (encModLeveledChoiceJob j).length ≤ v))
    have hl' := (hqL _).2.trans (qL.monotone_eval (by omega : size j ≤ v))
    have := (hqP _).2.trans (qP.monotone_eval (by omega : size j ≤ v))
    have := (Nat.mul_le_mul (by omega : j.primitive.depth + 1 ≤ v + 1)
      (Nat.mul_le_mul (by omega : j.primitive.depth ≤ v + 1) (by omega : K j + 1 ≤ v + 1))).trans_eq
      (by rw [pow_succ, pow_two, Nat.mul_assoc] : (v + 1) * ((v + 1) * (v + 1)) = (v + 1) ^ 3)
    have := Nat.mul_le_mul hl' (show L j + 1 ≤ v + 1 by omega)
    have := Nat.pow_le_pow_left
      (show (encModLeveledPrimitiveParameters j.primitive).length + 1 ≤ v + 1 by omega) d
    dsimp only [P, v] at *
    omega
  refine (hcomp evalK evalE evalCh _ _ TC SC ha hc).mono 3 (fun x => ?_) (fun x => ?_)
  · have hp := hprep (x.parameters.zeroChoiceJob x.targetKey x.tape)
    dsimp only [Function.comp_apply, K, L, size, ModLeveledChoiceJob.zeroKeys,
      ModLeveledChoiceJob.zeroKeySeeds, ModLeveledGameParameters.zeroChoiceJob] at hp ⊢
    rw [Nat.mul_add]
    omega
  · have hp := hprep (x.parameters.zeroChoiceJob x.targetKey x.tape)
    have hsmall := Nat.le_mul_of_pos_left
      (x.parameters.primitive.depth * (K (x.parameters.zeroChoiceJob x.targetKey x.tape) + 1))
      (Nat.add_pos_right x.parameters.primitive.depth zero_lt_one)
    dsimp only [Function.comp_apply, K, L, size, ModLeveledChoiceJob.zeroKeys,
      ModLeveledChoiceJob.zeroKeySeeds, ModLeveledGameParameters.zeroChoiceJob] at hp hsmall ⊢
    omega

/-- The largest key clock is bounded by the clock on seeds of the allocated width, including on
short jobs because the key traversal pads each row. -/
theorem ModLeveledChoiceJob.zeroKeyMax_le (j : ModLeveledChoiceJob)
    (f : ℕ × List Bool → ℕ) {bound : ℕ}
    (h : ∀ seed : List Bool, seed.length = j.primitive.keyCoins → f (j.primitive.n, seed) ≤ bound) :
    j.zeroKeyMax f ≤ bound :=
  listMax_le fun row hr => h row (BitString.length_of_mem_listRows hr)

private theorem zeroLinkMax_le (j : ModLeveledChoiceJob) (keys : List (List Bool × List Bool))
    (f : (ℕ × List Bool × Bool) × List Bool → ℕ) {bound : ℕ}
    (h : ∀ e ∈ j.zeroEdges keys, ∀ bit ∈ List.replicate e.1.2.length false,
      ∀ seed : List Bool, seed.length = j.primitive.encCoins →
        f ((j.primitive.n, e.2.1, bit), seed) ≤ bound) : j.zeroLinkMax keys f ≤ bound :=
  listMax_le fun call hc => by
    obtain ⟨edge, he, b, hb, seed, hs, rfl⟩ := keyLinkEncryptionCalls_input hc
    exact h edge he b hb seed hs

private theorem zeroLink_charge_le (j : ModLeveledChoiceJob) (keys : List (List Bool × List Bool))
    (f : (ℕ × List Bool × Bool) × List Bool → ℕ) {bound : ℕ}
    (hlen : keys.length = j.primitive.depth)
    (hwidth : ∀ e ∈ j.zeroEdges keys, e.1.2.length ≤ j.primitive.capacity)
    (hf : j.zeroLinkMax keys f ≤ bound) :
    (j.primitive.depth + 1) * (j.zeroWidth keys + 1) * j.zeroLinkMax keys f ≤
      4 * j.primitive.depth * j.primitive.capacity * bound := by
  by_cases hd : j.primitive.depth = 0
  · have hempty := List.eq_nil_of_length_eq_zero (hlen.trans hd)
    simp [hempty, ModLeveledChoiceJob.zeroLinkMax, ModLeveledChoiceJob.zeroEncryptionCalls,
      keyLinkEncryptionCalls, listMax]
  by_cases hc : j.primitive.capacity = 0
  · have hz : j.zeroLinkMax keys f ≤ 0 := by
      apply zeroLinkMax_le
      intro e he b hb
      have hw : e.1.2.length = 0 := Nat.eq_zero_of_le_zero (hc ▸ hwidth e he)
      simp [hw] at hb
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero]
    exact Nat.zero_le _
  have hw : j.zeroWidth keys ≤ j.primitive.capacity := listMax_le hwidth
  have hh := Nat.mul_le_mul (show j.primitive.depth + 1 ≤ 2 * j.primitive.depth by omega)
    (show j.zeroWidth keys + 1 ≤ 2 * j.primitive.capacity by omega)
  rw [show 4 * j.primitive.depth * j.primitive.capacity =
    2 * j.primitive.depth * (2 * j.primitive.capacity) by
    rw [Nat.mul_left_comm (2 * j.primitive.depth) 2, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2 2]]
  exact Nat.mul_le_mul hh hf

private theorem zeroSize_le (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (K L : ℕ) (hpk : j.pk.length ≤ K) (hseed : j.seed.length ≤ j.primitive.zeroLinkPrefix)
    (hK : j.zeroKeyMax (fun x => (encProd encBits encBits (evalK x.1 x.2)).length) ≤
      2 * K + 1 + j.primitive.capacity)
    (hL : j.zeroLinkMax (j.zeroKeys evalK) (fun x => (evalE x.1 x.2).length) ≤ L) :
    let m := j.primitive
    j.zeroSize evalK evalE ≤
      100 * (m.n + m.indexCoins + m.depth + m.capacity + m.keyCoins +
        m.encCoins + K + L + 1) ^ 3 := by
  dsimp only
  set v := j.primitive.n + j.primitive.indexCoins + j.primitive.depth + j.primitive.capacity +
    j.primitive.keyCoins + j.primitive.encCoins + K + L + 1
  have hm : (encModLeveledPrimitiveParameters j.primitive).length ≤ 7 * v := by
    enc_len [v, encModLeveledPrimitiveParameters_apply, encModLeveledPrimitiveParametersFields]
  have hj : (encModLeveledChoiceJob j).length ≤
      2 * (encModLeveledPrimitiveParameters j.primitive).length + 2 * K + 2 +
        j.primitive.zeroLinkPrefix := by
    enc_len [encModLeveledChoiceJob_apply, encModLeveledChoiceJobFields]
  have hd : j.primitive.depth ≤ v := by omega
  have hv : 1 ≤ v := Nat.succ_pos _
  have hprefix : j.primitive.zeroLinkPrefix ≤ v * v + v * v * v :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  have hpair := ModLeveledChoiceJob.length_job_with_keys_le j evalK j.zeroKeySeeds
  rw [show j.zeroKeySeeds.length = j.primitive.depth from BitString.length_listRows ..] at hpair
  have hrows : j.primitive.depth * (2 * j.zeroKeyMax
      (fun x => (encProd encBits encBits (evalK x.1 x.2)).length) + 1) ≤ 9 * (v * v) := by
    have hmul : 2 * j.zeroKeyMax
        (fun x => (encProd encBits encBits (evalK x.1 x.2)).length) + 1 ≤ 9 * v := by
      omega
    exact (Nat.mul_le_mul hd hmul).trans_eq (Nat.mul_left_comm v 9 v)
  have := Nat.le_mul_of_pos_right v hv
  have := Nat.le_mul_of_pos_right (v * v) hv
  rw [show v ^ 3 = v * v * v by rw [pow_succ, pow_two]]
  dsimp only [ModLeveledChoiceJob.zeroSize, ModLeveledChoiceJob.zeroKeys,
    ModLeveledChoiceJob.zeroKeyMax] at hK hL hpair hrows ⊢
  omega

/-- On an allocated zero payload, the small polynomial argument depends only on primitive sizes.
All key and ciphertext bounds follow from their original PMF laws. The encryption coefficient is
zero whenever either the depth or capacity vanishes. The external call uses a bounded artifact and
the allocated number of choice bits. -/
theorem ModLeveledGameParameters.zeroChoice_bounds_of_allocated (p : ModLeveledGameParameters)
    (E : Scheme) (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (K L : ℕ) (target : List Bool × List Bool) (payload : List Bool)
    (htarget : target ∈ (ProbComp.eval (E.keyGen p.primitive.n)).support)
    (hkey : ProbComp.eval (E.keyGen p.primitive.n) =
      (BitString.uniformList p.primitive.keyCoins).map (evalK p.primitive.n))
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen p.primitive.n)).support,
      key.1.length ≤ K ∧ key.2.length ≤ p.primitive.capacity)
    (hencrypt : ∀ pk : List Bool, pk.length ≤ K → ∀ bit,
      ProbComp.eval (E.encrypt p.primitive.n pk bit) =
        (BitString.uniformList p.primitive.encCoins).map (evalE (p.primitive.n, pk, bit)) ∧
      ∀ c ∈ (ProbComp.eval (E.encrypt p.primitive.n pk bit)).support, c.length ≤ L)
    (hpay : payload.length = p.primitive.zeroLinkPrefix + p.chooseCoins) :
    let m := p.primitive
    let j := p.zeroChoiceJob target.1 payload
    let keys := j.zeroKeys evalK
    let ((_, artifact), suffix) := p.zeroChoiceArg evalK evalE target.1 payload
    j.zeroSize evalK evalE ≤
        100 * (m.n + m.indexCoins + m.depth + m.capacity + m.keyCoins + m.encCoins + K + L +
          1) ^ 3 ∧
      artifact.length ≤ publicKeyLengthBound m.depth m.capacity K L ∧
      suffix.length = p.chooseCoins ∧
      ∀ (f : (ℕ × List Bool × Bool) × List Bool → ℕ) (bound : ℕ),
        (∀ pk : List Bool, pk.length ≤ K → ∀ b (seed : List Bool), seed.length = m.encCoins →
          f ((m.n, pk, b), seed) ≤ bound) →
        j.zeroLinkMax keys f ≤ bound ∧
          (m.depth + 1) * (j.zeroWidth keys + 1) * j.zeroLinkMax keys f ≤
          4 * m.depth * m.capacity * bound := by
  let m := p.primitive
  let j := p.zeroChoiceJob target.1 payload
  let keys := j.zeroKeys evalK
  have hrow (s : List Bool) (hs : s.length = m.keyCoins) :
      evalK m.n s ∈ (ProbComp.eval (E.keyGen m.n)).support :=
    BitString.mem_support_of_uniformList_map hkey hs
  have hall (k) (hk : k ∈ keys) : k.1.length ≤ K ∧ k.2.length ≤ m.capacity := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hk
    exact hkeys _ (hrow s (BitString.length_of_mem_listRows hs))
  have hlen : keys.length = m.depth := by
    simp [keys, ModLeveledChoiceJob.zeroKeys, ModLeveledChoiceJob.zeroKeySeeds, j,
      zeroChoiceJob, m, BitString.length_listRows]
  have hseed : j.seed.length = m.zeroLinkPrefix :=
    List.length_take_of_le (hpay.symm ▸ Nat.le_add_right _ _)
  have hhead : (keys.headD ([], [])).2.length ≤ m.capacity := by
    cases hh : keys with
    | nil => simp
    | cons k ks => exact (hall k (by simp [hh])).2
  have hparticipants : ∀ key ∈ (j.pk, (keys.headD ([], [])).2) :: keys,
      key.1.length ≤ K ∧ key.2.length ≤ m.capacity :=
    List.forall_mem_cons.mpr ⟨⟨(hkeys target htarget).1, hhead⟩, hall⟩
  have hw (e) (he : e ∈ j.zeroEdges keys) : e.1.2.length ≤ m.capacity :=
    (hparticipants _ (List.of_mem_zip he).1).2
  have henc (f : (ℕ × List Bool × Bool) × List Bool → ℕ) (b : ℕ)
      (hf : ∀ pk : List Bool, pk.length ≤ K → ∀ bit (s : List Bool), s.length = m.encCoins →
        f ((m.n, pk, bit), s) ≤ b) : j.zeroLinkMax keys f ≤ b :=
    zeroLinkMax_le _ _ _ fun e he bit _ s hs =>
      hf _ (hall _ (List.of_mem_zip he).2).1 bit s hs
  have hK := j.zeroKeyMax_le (fun x => (encProd encBits encBits (evalK x.1 x.2)).length)
    (bound := 2 * K + 1 + m.capacity) fun s hs => by
      have hh := hkeys _ (hrow s hs)
      simp only [length_encProd, encBits_apply]
      dsimp only [j, zeroChoiceJob, m] at hh ⊢
      omega
  have hL := henc (fun x => (evalE x.1 x.2).length) L fun pk hpk bit s hs =>
    (hencrypt pk hpk bit).2 _ (BitString.mem_support_of_uniformList_map (hencrypt pk hpk bit).1 hs)
  refine ⟨zeroSize_le j evalK evalE K L (hkeys target htarget).1 hseed.le hK hL, ?_, ?_,
    fun f b hf => ⟨henc f b hf, zeroLink_charge_le j keys f hlen hw (henc f b hf)⟩⟩
  · have hlaw := E.eval_encryptKeyLinks_eq_map_coins evalE m.n m.encCoins m.capacity true
      ((j.pk, (keys.headD ([], [])).2) :: keys) (fun k hk => (hparticipants k hk).2)
      (fun k hk bit => (hencrypt _ (hparticipants k hk).1 bit).1)
    simp only [List.tail_cons, List.length_zip, List.length_cons, Nat.min_eq_right (Nat.le_succ _),
      hlen, ← Nat.mul_assoc, ↓reduceIte] at hlaw
    rw [← hlen]
    apply length_encPublicKey_support_zeroLink_le (hkeys target htarget).1 hall
      (fun pk hpk bit => (hencrypt pk hpk bit).2)
    refine BitString.mem_support_of_uniformList_map hlaw ?_
    change ((j.seed.drop (m.depth * m.keyCoins)).take
      (m.depth * m.capacity * m.encCoins)).length = _
    rw [List.length_take, List.length_drop, hseed]
    simp [ModLeveledPrimitiveParameters.zeroLinkPrefix]
  · change (payload.drop m.zeroLinkPrefix).length = p.chooseCoins
    simp [List.length_drop, hpay, m]

/-! ## Supported resource bounds for modular choice -/

/-- Security parameter, primitive widths, selector and output lengths. -/
@[expose] def ModLeveledPrimitiveParameters.resourceSize (m : ModLeveledPrimitiveParameters)
    (K L : ℕ) : ℕ :=
  m.n + m.depth + m.capacity + m.indexCoins + m.keyCoins + m.encCoins + K + L + 1

/-- Bound the entire native primitive metadata without any adversary tape or saved state. -/
theorem ModLeveledPrimitiveParameters.length_le_resourceSize (m : ModLeveledPrimitiveParameters)
    (K L : ℕ) : (encModLeveledPrimitiveParameters m).length ≤ 8 * m.resourceSize K L := by
  enc_len [resourceSize, encModLeveledPrimitiveParameters_apply,
    encModLeveledPrimitiveParametersFields]

namespace ModLeveledGameParameters

/-- Three raw bit blocks and primitive metadata have size bounded by the primitive parameters. -/
theorem length_selectorInput_le (x : ChoiceInput) (K L : ℕ) :
    (encModLeveledSelectorInput (selectorInput x)).length ≤
      32 * x.parameters.primitive.resourceSize K L := by
  have h := x.parameters.primitive.length_le_resourceSize K L
  enc_len [selectorInput, encModLeveledSelectorInput_apply, encModLeveledSelectorInputFields,
    List.length_take, List.length_drop, ModLeveledPrimitiveParameters.resourceSize] at *

/-- The linear raw-game overhead includes the paid unary allocations as well as the tape. -/
theorem length_replay_le (m : ModLeveledPrimitiveParameters) (qCh qGu K L : ℕ)
    (tape : List Bool) (htape : tape.length = modLeveledGameCoinBudget m.indexCoins m.depth
      m.capacity m.keyCoins m.encCoins qCh qGu) :
    (encModLeveledReplay (prepare m qCh qGu, tape)).length ≤
      64 * (m.resourceSize K L + tape.length) := by
  have hm := m.length_le_resourceSize K L
  unfold modLeveledGameCoinBudget leveledGuessCoinBudget modLeveledChooseCoinBudget at htape
  enc_len [encModLeveledReplay, encModLeveledGameParameters_apply,
    encModLeveledGameParametersFields, prepare, modLeveledChooseCoinBudget,
    ModLeveledPrimitiveParameters.resourceSize] at hm ⊢

/-- A supported positive-depth link receives a full seed for every native key callback.
The size presented to the polynomial overhead depends only on the displayed primitive sizes. -/
theorem linkJob_bounds_of_allocated
    (x : ChoiceInput) (K L : ℕ) (evalK : ℕ → List Bool → List Bool × List Bool)
    (H : ℕ × List Bool → ℕ) (R : ℕ)
    (hD : 0 < x.parameters.primitive.depth) (hpk : x.targetKey.length ≤ K)
    (hlen : 3 * x.parameters.primitive.indexCoins +
      x.parameters.primitive.depth * x.parameters.primitive.keyCoins ≤ x.tape.length)
    (hkey : ∀ seed : List Bool, seed.length = x.parameters.primitive.keyCoins →
      (evalK x.parameters.primitive.n seed).1.length ≤ K ∧
      (evalK x.parameters.primitive.n seed).2.length ≤ x.parameters.primitive.capacity ∧
      H (x.parameters.primitive.n, seed) ≤ R) :
    let j := linkJob x
    let s := x.parameters.primitive.resourceSize K L
    j.linkSeeds.length = x.parameters.primitive.depth ∧
      listMax (fun w => H (x.parameters.primitive.n, w)) j.linkSeeds ≤ R ∧
      (encModLeveledChoiceJob j).length +
        listMax (fun w => (encProd encBits encBits (evalK x.parameters.primitive.n w)).length)
          j.linkSeeds ≤ 32 * (s + 1) ^ 2 := by
  let m := x.parameters.primitive
  let j := linkJob x
  let s := m.resourceSize K L
  have hseed : j.seed.length = 2 * m.indexCoins + m.depth * m.keyCoins := by
    dsimp only [j, linkJob, m]
    simp only [List.length_take, List.length_drop]
    omega
  have hw (w) (hw : w ∈ j.linkSeeds) : w.length = m.keyCoins :=
    ModLeveledChoiceJob.length_of_mem_linkSeeds hD hseed.ge hw
  have hf (w) (hw' : w ∈ j.linkSeeds) := hkey w (hw w hw')
  refine ⟨j.length_linkSeeds hD, listMax_le (fun w h => (hf w h).2.2), ?_⟩
  have hK : listMax (fun w => (encProd encBits encBits (evalK m.n w)).length) j.linkSeeds ≤
      2 * K + 1 + m.capacity := by
    apply listMax_le
    intro w h
    obtain ⟨h₁, h₂, _⟩ := hf w h
    enc_len [m]
  have hm := m.length_le_resourceSize K L
  have hmul : m.depth * m.keyCoins ≤ (s + 1) * (s + 1) := by
    apply Nat.mul_le_mul <;> dsimp only [s, ModLeveledPrimitiveParameters.resourceSize] <;> omega
  change (encModLeveledChoiceJob j).length + _ ≤ 32 * (s + 1) ^ 2
  simp only [encModLeveledChoiceJob_apply, encModLeveledChoiceJobFields, length_encProd,
    encBits_apply]
  change 2 * (encModLeveledPrimitiveParameters m).length + 1 +
    (2 * x.targetKey.length + 1 + j.seed.length) + _ ≤ _
  rw [hseed, pow_two]
  have hs : s + 1 ≤ (s + 1) * (s + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  enc_len [j, m, s, ModLeveledPrimitiveParameters.resourceSize] at *

/-- Branchwise native costs of the original choice. With `time = false` each key or encryption
routine contributes its peak workspace, independently of the number of rows. -/
@[expose] noncomputable def choiceCost (P Q R : ℕ → ℕ) (time : Bool)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (K : ℕ × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (A : (ℕ × List Bool) × List Bool → ℕ) (x : ChoiceInput) : ℕ :=
  let lk := fun j : ModLeveledChoiceJob =>
    let w := listMax (fun t => (encProd encBits encBits (evalK j.primitive.n t)).length) j.linkSeeds
    Q ((encModLeveledChoiceJob j).length + w) +
      (if time then j.linkSeeds.length + 1 else 1) * listMax (fun t => K (j.primitive.n, t))
        j.linkSeeds
  let z := fun a : ChoiceInput =>
    let j := a.parameters.zeroChoiceJob a.targetKey a.tape
    let keys := j.zeroKeys evalK
    let overhead := (encModLeveledChoiceReplay a).length + R (j.zeroSize evalK evalE)
    let arg := a.parameters.zeroChoiceArg evalK evalE a.targetKey a.tape
    overhead + (if time then (j.primitive.depth + 1) * j.zeroKeyMax K +
      (j.primitive.depth + 1) * (j.zeroWidth keys + 1) * j.zeroLinkMax keys E + A arg
      else max (j.zeroKeyMax K) (max (j.zeroLinkMax keys E) (A arg)))
  (encModLeveledChoiceReplay x).length + P (encModLeveledSelectorInput (selectorInput x)).length +
    choiceBranchCost lk z x

/-- Raw modular choice has a native realization using only the original three callback clocks.
The polynomial overheads for selector, link branch and zero branch are fixed beforehand. -/
theorem exists_choiceCost :
    ∃ P Q R : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧ PolynomiallyBounded Q ∧ Monotone Q ∧
      PolynomiallyBounded R ∧ Monotone R ∧
    ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ),
    ComputableInOWithOutput (fun a => evalK a.1 a.2) (encProd encUnary encBits)
      (encProd encBits encBits)
      TK SK →
    ComputableInOWithOutput (fun a => evalE a.1 a.2) encBitEncryptionSeed encBits TE SE →
    ComputableInOWithOutput (fun a => evalCh a.1 a.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInOWithOutput (fun x : ChoiceInput =>
        x.parameters.choose evalK evalE evalCh x.targetKey x.tape)
      encModLeveledChoiceReplay (Encryption.encChoiceOut encBool)
      (choiceCost P Q R true evalK evalE TK TE TC)
      (choiceCost P Q R false evalK evalE SK SE SC) := by
  obtain ⟨P, hP, hmP, hbranch⟩ := exists_choose_dispatch_bound
  obtain ⟨Q, hQ, hmQ, hlink⟩ := ModLeveledChoiceJob.exists_link_time_bound
  obtain ⟨R, hR, hmR, hzero⟩ := exists_zeroLinkChoose_time_bound
  refine ⟨P, Q, R, hP, hmP, hQ, hmQ, hR, hmR, ?_⟩
  intro evalK evalE evalCh TK SK TE SE TC SC hk he hc
  have h := hbranch evalK evalE evalCh _ _ _ _ (hlink evalK TK SK hk)
    (hzero evalK evalE evalCh TK SK TE SE TC SC hk he hc)
  refine h.mono_le (fun x => ?_) (fun x => ?_)
  · simp only [choiceCost, choiceBranchCost, ↓reduceIte, Nat.add_assoc]
    exact le_rfl
  · simp only [choiceCost, choiceBranchCost, Bool.false_eq_true, ↓reduceIte, one_mul,
      Nat.add_assoc]
    exact le_rfl

/-- The original tagged choice dispatches to a link only with positive depth and capacity. -/
theorem positive_of_selectorTag {x : ChoiceInput}
    (hx : (selectorTag (selectorInput x)).1 = false) :
    0 < x.parameters.primitive.depth ∧ 0 < x.parameters.primitive.capacity := by
  by_contra h
  simp [selectorTag, selectorInput, h] at hx

end ModLeveledGameParameters

end

end Cslib.Crypto.Homomorphic.Leveled
