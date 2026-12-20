/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.FairCoin.PairedPorts
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ListOption
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.Nat.Size

/-!
# Logarithmic-space certificates for clocked paired-port configuration graphs

This module proves that all instance-dependent components of the clocked paired-port reduction for
fair-coin logspace machines (`Turing.MultiTapePTM`) are computable in deterministic logarithmic
space (`Turing.MultiTapeTM.ComputableInLogSpace`).

Each port/reward certificate first checks in logarithmic space that the binary lengths of the
numeric arguments lie within the polynomial clocked-box bit budget `O(log |w|)` (returning the
exact out-of-range fallback `false`, `0`, or `none` otherwise), queries the `O(1)` required input
bits via `computableInLogSpace_bitsGetElem?`, and evaluates the linear-space register arithmetic
from `FairCoin.PairedPorts` on the resulting `O(log L)`-bit summary via
`comp_logSpace_of_length_log`.

## Main definitions

* `Turing.MultiTapePTM.ConfigurationGraph.encPortQuery`: the encoding of a port query (input
  word, vertex, port).

## Main results

* `Turing.MultiTapeNTM.ConfigurationGraph.computableInLogSpace_clockedVertexBound`,
  `Turing.MultiTapeNTM.ConfigurationGraph.computableInLogSpace_startID`,
  `Turing.MultiTapeNTM.ConfigurationGraph.computableInLogSpace_clockedAccept`: logarithmic-space
  certificates for dimension, start ID, and terminal reward.
* `Turing.MultiTapePTM.ConfigurationGraph.computableInLogSpace_clockedOutCount`,
  `Turing.MultiTapePTM.ConfigurationGraph.computableInLogSpace_clockedOutPort`,
  `Turing.MultiTapePTM.ConfigurationGraph.computableInLogSpace_clockedInPort`: logarithmic-space
  certificates for clocked port multiplicities and port lookups.
-/

public section

namespace Turing.MultiTapeNTM.ConfigurationGraph

open MultiTapeTM ComputableInSpaceWithOutput

/-- When `u` is at least `clockedVertexBound D d n`, `clockedAccept` returns `false`. -/
theorem clockedAccept_eq_false_of_ge_bound {k : ℕ} {State : Type} [Fintype State]
    {D d n u : ℕ} (hu : clockedVertexBound (k := k) D d n ≤ u) :
    clockedAccept (k := k) (State := State) (radix D n) n (polyClock d n) u = false := by
  have hB : 1 ≤ radix D n := Nat.one_le_pow D (n + 2) (by omega)
  have hN : 0 < vertexBound (k := k) (radix D n) := Nat.pow_pos hB
  have hdiv : polyClock d n + 1 ≤ u / vertexBound (k := k) (radix D n) :=
    (Nat.le_div_iff_mul_le hN).mpr hu
  have hne : u / vertexBound (k := k) (radix D n) ≠ polyClock d n :=
    Nat.ne_of_gt hdiv
  dsimp only [clockedAccept]
  exact ite_eq_right hne

/-- Any clocked identifier below `clockedVertexBound D d n` has binary length bounded linearly in
the binary length of `n`. -/
theorem length_encNat_lt_of_lt_clockedVertexBound {k : ℕ} {D d n u : ℕ}
    (hu : u < clockedVertexBound (k := k) D d n) :
    (encNat u).length <
      (D * Fintype.card (Register k) + d + 2) * ((encNat n).length + 1) + 1 := by
  let E := D * Fintype.card (Register k) + d + 2
  have hn_lt : n < 2 ^ (encNat n).length := by
    simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.lt_size_self n
  have htwo_n : 2 * (n + 1) ≤ 2 ^ ((encNat n).length + 1) := by
    rw [pow_succ']
    omega
  have hbox := clockedVertexBound_add_one_le_pow (k := k) D d n
  have hu_pow : u < 2 ^ (E * ((encNat n).length + 1)) := by
    calc
      u < clockedVertexBound (k := k) D d n := hu
      _ < (2 * (n + 1)) ^ E := Nat.lt_of_succ_le hbox
      _ ≤ (2 ^ ((encNat n).length + 1)) ^ E := Nat.pow_le_pow_left htwo_n E
      _ = 2 ^ (E * ((encNat n).length + 1)) := by rw [← pow_mul, Nat.mul_comm]
  exact Nat.lt_succ_of_le (length_encNat_le_of_lt_two_pow hu_pow)

/-- Computing the clocked compact dimension `clockedVertexBound D d w.length` from `w` in
logarithmic space. -/
theorem computableInLogSpace_clockedVertexBound {k : ℕ} (D d : ℕ) :
    ComputableInLogSpace
      (fun w : List Bool => clockedVertexBound (k := k) D d w.length)
      encBits encNat :=
  (comp_logSpace_of_length_log
    computableInLogSpace_bitsLength
    length_bitsLength_log
    (clockedVertexBound_budget (k := k) D d (budget_id (.refl _)))).congr_fun fun _ => rfl

/-- Computing the clock-zero compact start identifier `startID ntm (radix D w.length)` from `w` in
logarithmic space. -/
theorem computableInLogSpace_startID {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D : ℕ) :
    ComputableInLogSpace
      (fun w : List Bool => startID ntm (radix D w.length))
      encBits encNat := by
  have hn := budget_id (BigOLe.refl fun n => (encNat n).length)
  have hB := radix_budget D hn
  exact (comp_logSpace_of_length_log
    computableInLogSpace_bitsLength
    length_bitsLength_log
    (startID_budget ntm hB)).congr_fun fun _ => rfl

/-- Computing the terminal accepting-ID indicator `clockedAccept` on `(w, u)` in logarithmic
space. -/
theorem computableInLogSpace_clockedAccept {k : ℕ} {State : Type} [Fintype State] (D d : ℕ) :
    ComputableInLogSpace
      (fun (w, u) => clockedAccept (k := k) (State := State)
        (radix D w.length) w.length (polyClock d w.length) u)
      (encProd encBits encNat) encBool := by
  let E := D * Fintype.card (Register k) + d + 2
  let encWU := encProd encBits encNat
  let guard (x : List Bool × ℕ) : Bool :=
    decide ((encNat x.2).length < E * ((encNat x.1.length).length + 1) + 1)
  have hln : ComputableInLogSpace (fun x : List Bool × ℕ => (encNat x.1.length).length)
      encWU encNat :=
    computableInLogSpace_natBitLength.comp
      (computableInLogSpace_bitsLength.comp (ComputableInLogSpace.fst encBits encNat))
  have hlu : ComputableInLogSpace (fun x : List Bool × ℕ => (encNat x.2).length)
      encWU encNat :=
    computableInLogSpace_natBitLength.comp (ComputableInLogSpace.snd encBits encNat)
  have hpair_len : ∃ C, ∀ x : List Bool × ℕ,
      (encProd encNat encNat ((encNat x.1.length).length, (encNat x.2).length)).length ≤
        C * (Nat.log2 (encWU x).length + 1) := by
    refine ⟨4, fun x => ?_⟩
    have hw_le : x.1.length ≤ (encWU x).length := by
      enc_len [encWU]
    have hln_le : (encNat x.1.length).length ≤ (encWU x).length :=
      (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans hw_le
    have hlu_le : (encNat x.2).length ≤ (encWU x).length :=
      length_le_encProd_right encBits encNat x
    have h1 := length_encNat_le_log2 hln_le
    have h2 := length_encNat_le_log2 hlu_le
    enc_len
  have hguard_space : ComputableInSpaceWithOutput
      (fun p : ℕ × ℕ => decide (p.2 < E * (p.1 + 1) + 1))
      (encProd encNat encNat) encBool fun p => (encProd encNat encNat p).length := by space
  have hguard : ComputableInLogSpace guard encWU encBool :=
    (comp_logSpace_of_length_log (ComputableInLogSpace.pair hln hlu) hpair_len
      hguard_space).congr_fun fun _ => rfl
  let encSub := (Function.Embedding.subtype (fun x => guard x = true)).trans encWU
  have hnu_log : ComputableInLogSpace
      (fun s : {x : List Bool × ℕ // guard x = true} => (s.val.1.length, s.val.2))
      encSub (encProd encNat encNat) :=
    (ComputableInLogSpace.pair
      (computableInLogSpace_bitsLength.comp (ComputableInLogSpace.fst encBits encNat))
      (ComputableInLogSpace.snd encBits encNat)).restrict _
  have hnu_len : ∃ C, ∀ s : {x : List Bool × ℕ // guard x = true},
      (encProd encNat encNat (s.val.1.length, s.val.2)).length ≤
        C * (Nat.log2 (encSub s).length + 1) := by
    refine ⟨2 * E + 4, fun s => ?_⟩
    let L := Nat.log2 (encSub s).length + 1
    have hL : 1 ≤ L := Nat.le_add_left _ _
    have hw_le : s.val.1.length ≤ (encSub s).length := by
      change s.val.1.length ≤ (encWU s.val).length
      enc_len [encWU]
    have hln_le : (encNat s.val.1.length).length ≤ L :=
      length_encNat_le_log2 hw_le
    have hlu_lt : (encNat s.val.2).length ≤ E * (L + 1) := by
      have hlt : (encNat s.val.2).length < E * ((encNat s.val.1.length).length + 1) + 1 :=
        of_decide_eq_true s.property
      exact (Nat.le_of_lt_succ hlt).trans (Nat.mul_le_mul_left E (Nat.add_le_add_right hln_le 1))
    calc (encProd encNat encNat (s.val.1.length, s.val.2)).length
        = 2 * (encNat s.val.1.length).length + 1 + (encNat s.val.2).length :=
          length_encProd _ _ (s.val.1.length, s.val.2)
      _ ≤ 2 * L + L + E * (L + L) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hln_le) hL)
            (hlu_lt.trans (Nat.mul_le_mul_left E (Nat.add_le_add_left hL L)))
      _ ≤ (2 * E + 4) * L := by
          calc 2 * L + L + E * (L + L) = (2 * E + 3) * L := by ring
            _ ≤ (2 * E + 4) * L := Nat.mul_le_mul_right L (by omega)
  have hacc_space : ComputableInSpaceWithOutput
      (fun p : ℕ × ℕ => clockedAccept (k := k) (State := State)
        (radix D p.1) p.1 (polyClock d p.1) p.2)
      (encProd encNat encNat) encBool fun p => (encProd encNat encNat p).length :=
    clockedAccept_budget (k := k) (State := State)
      (radix_budget D (by space)) (by space) (polyClock_budget d (by space)) (by space)
  let f (x : List Bool × ℕ) : Bool :=
    clockedAccept (k := k) (State := State)
      (radix D x.1.length) x.1.length (polyClock d x.1.length) x.2
  have htrue : ComputableInLogSpace (f ∘ Subtype.val) encSub encBool :=
    (comp_logSpace_of_length_log hnu_log hnu_len hacc_space).congr_fun fun _ => rfl
  have hfalse : ComputableInLogSpace
      ((fun _ : List Bool × ℕ => false) ∘ Subtype.val)
      ((Function.Embedding.subtype (fun x => guard x = false)).trans encWU) encBool :=
    (ComputableInLogSpace.const false).restrict _
  refine (ComputableInLogSpace.ite_subtype hguard htrue hfalse).congr_fun fun ⟨w, u⟩ => ?_
  by_cases hg : guard (w, u) = true
  · simp [hg, f]
  · have hg' : guard (w, u) = false := Bool.eq_false_iff.mpr hg
    have hnot : ¬ (encNat u).length < E * ((encNat w.length).length + 1) + 1 :=
      of_decide_eq_false hg'
    have hge : clockedVertexBound (k := k) D d w.length ≤ u := by
      by_contra hlt
      exact hnot (length_encNat_lt_of_lt_clockedVertexBound (Nat.lt_of_not_ge hlt))
    simp [hg', clockedAccept_eq_false_of_ge_bound hge]

end Turing.MultiTapeNTM.ConfigurationGraph

namespace Turing.MultiTapePTM.ConfigurationGraph

open MultiTapeNTM.ConfigurationGraph MultiTapeTM ComputableInSpaceWithOutput

section PortLogSpace

variable {k : ℕ} {State : Type} [Fintype State]

private abbrev Triple := List Bool × ℕ × ℕ

/-- The encoding of a port query `(w, a, p)`: the input word `w` as itself, framed, then the
vertex `a`, framed, and the port `p`, both in binary. -/
abbrev encPortQuery : List Bool × ℕ × ℕ ↪ List Bool :=
  encProd encBits (encProd encNat encNat)

/-- Summary `(len, id, port)` of a guarded port query: input length, vertex ID, and port index. -/
private structure NAP where
  /-- Input word length `w.length` (or its bit length in `portGuard`). -/
  len : ℕ
  /-- Vertex identifier `a` (or its bit length in `portGuard`). -/
  id : ℕ
  /-- Port index `p` (or its bit length in `portGuard`). -/
  port : ℕ

/-- Binary encoding of `NAP`, encoding `(len, id, port)` in field order as
`encProd encNat (encProd encNat encNat)`. -/
private enc_structure encNAP : NAP where
  len : encNat,
  id : encNat,
  port : encNat

private theorem pair_length_log {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → γ}
    (hf : ∃ C, ∀ a, (encB (f a)).length ≤ C * (Nat.log2 (encA a).length + 1))
    (hg : ∃ C, ∀ a, (encC (g a)).length ≤ C * (Nat.log2 (encA a).length + 1)) :
    ∃ C, ∀ a, (encProd encB encC (f a, g a)).length ≤ C * (Nat.log2 (encA a).length + 1) := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  refine ⟨2 * Cf + Cg + 1, fun a => ?_⟩
  let L := Nat.log2 (encA a).length + 1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  calc (encProd encB encC (f a, g a)).length
      = 2 * (encB (f a)).length + 1 + (encC (g a)).length :=
        length_encProd _ _ (f a, g a)
    _ ≤ 2 * (Cf * L) + L + Cg * L :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (hCf a)) hL) (hCg a)
    _ = (2 * Cf + Cg + 1) * L := by ring

private theorem optionBool_length_log {α : Type} {encA : α ↪ List Bool} {f : α → Option Bool}
    (_ : ComputableInLogSpace f encA (encSilentOption encBool)) :
    ∃ C, ∀ a, (encSilentOption encBool (f a)).length ≤ C * (Nat.log2 (encA a).length + 1) :=
  ⟨2, fun a => (length_encOption_encBool_le (f a)).trans
    (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _))⟩

private theorem length_encList_optionBool_le :
    ∀ l : List (Option Bool), (encList (encSilentOption encBool) l).length ≤ 5 * l.length
  | [] => by simp
  | o :: os => by
    have ho := length_encOption_encBool_le o
    have ih := length_encList_optionBool_le os
    enc_len

private theorem optionBoolList_length_log {α : Type} {encA : α ↪ List Bool}
    {g : α → List (Option Bool)} (m : ℕ)
    (_ : ComputableInLogSpace g encA (encList (encSilentOption encBool)))
    (hm : ∀ a, (g a).length = m) :
    ∃ C, ∀ a, (encList (encSilentOption encBool) (g a)).length ≤
      C * (Nat.log2 (encA a).length + 1) :=
  ⟨5 * m, fun a => by
    have h1 := length_encList_optionBool_le (g a)
    rw [hm a] at h1
    exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩

private def portGuard (k D d P : ℕ) : Triple → Bool
  | (w, a, p) =>
    let E := D * Fintype.card (Register k) + d + 2
    decide ((encNat a).length < E * ((encNat w.length).length + 1) + 1 ∧
      (encNat p).length < Nat.size P + 1)

private theorem length_encNat_lt_of_lt_port {P p : ℕ} (hp : p < P) :
    (encNat p).length < Nat.size P + 1 := by
  have hp_pow : p < 2 ^ Nat.size P := lt_trans hp (Nat.lt_size_self P)
  exact Nat.lt_succ_of_le (length_encNat_le_of_lt_two_pow hp_pow)

private theorem computableInLogSpace_portGuard (k D d P : ℕ) :
    ComputableInLogSpace (portGuard k D d P) encPortQuery encBool := by
  let E := D * Fintype.card (Register k) + d + 2
  have hw := ComputableInLogSpace.fst encBits (encProd encNat encNat)
  have hap := ComputableInLogSpace.snd encBits (encProd encNat encNat)
  have hln := computableInLogSpace_natBitLength.comp (computableInLogSpace_bitsLength.comp hw)
  have hla := computableInLogSpace_natBitLength.comp
    ((ComputableInLogSpace.fst encNat encNat).comp hap)
  have hlp := computableInLogSpace_natBitLength.comp
    ((ComputableInLogSpace.snd encNat encNat).comp hap)
  -- each field length fits in the triple, so its bit length is logarithmic
  have hfield : ∀ g : Triple → ℕ, (∀ x, g x ≤ (encPortQuery x).length) →
      ∃ C, ∀ x, (encNat (g x)).length ≤ C * (Nat.log2 (encPortQuery x).length + 1) :=
    fun g hg => ⟨1, fun x => by simpa using length_encNat_le_log2 (hg x)⟩
  have hln_len := hfield (fun x => (encNat x.1.length).length) fun ⟨w, a, p⟩ =>
    (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans (by enc_len [encPortQuery])
  have hla_len := hfield (fun x => (encNat (Prod.fst x.2)).length) fun ⟨w, a, p⟩ => by
    enc_len [encPortQuery]
  have hlp_len := hfield (fun x => (encNat (Prod.snd x.2)).length) fun ⟨w, a, p⟩ => by
    enc_len [encPortQuery]
  let snap (x : Triple) : NAP :=
    ⟨(encNat x.1.length).length, (encNat (Prod.fst x.2)).length, (encNat (Prod.snd x.2)).length⟩
  have hlengths : ComputableInLogSpace snap encPortQuery encNAP :=
    (ComputableInLogSpace.pair hln (ComputableInLogSpace.pair hla hlp)).congr fun _ => rfl
  have hlen_bound : ∃ C, ∀ x,
      (encNAP (snap x)).length ≤ C * (Nat.log2 (encPortQuery x).length + 1) :=
    pair_length_log hln_len (pair_length_log hla_len hlp_len)
  have htest : ComputableInSpaceWithOutput
      (fun z : NAP => decide (z.id < E * (z.len + 1) + 1 ∧ z.port < Nat.size P + 1))
      encNAP encBool fun z => (encNAP z).length := by
    space
  exact (comp_logSpace_of_length_log hlengths hlen_bound htest).congr_fun fun ⟨w, a, p⟩ => rfl

private abbrev GuardedSub (k D d P : ℕ) :=
  {x : Triple // portGuard k D d P x = true}

private abbrev encGuardedSub (k D d P : ℕ) : GuardedSub k D d P ↪ List Bool :=
  (Function.Embedding.subtype (fun x => portGuard k D d P x = true)).trans encPortQuery

private def wordSub {k D d P : ℕ} (s : GuardedSub k D d P) : List Bool := s.val.1

private def lenSub {k D d P : ℕ} (s : GuardedSub k D d P) : ℕ := s.val.1.length

private def idSub {k D d P : ℕ} (s : GuardedSub k D d P) : ℕ := (Prod.snd s.val).1

private def portSub {k D d P : ℕ} (s : GuardedSub k D d P) : ℕ := (Prod.snd s.val).2

private def napOfSub {k D d P : ℕ} (s : GuardedSub k D d P) : NAP :=
  ⟨lenSub s, idSub s, portSub s⟩

private theorem computableInLogSpace_wordSub (k D d P : ℕ) :
    ComputableInLogSpace (wordSub (k := k) (D := D) (d := d) (P := P))
      (encGuardedSub k D d P) encBits :=
  (ComputableInLogSpace.fst encBits (encProd encNat encNat)).restrict _

private theorem computableInLogSpace_lenSub (k D d P : ℕ) :
    ComputableInLogSpace (lenSub (k := k) (D := D) (d := d) (P := P))
      (encGuardedSub k D d P) encNat :=
  computableInLogSpace_bitsLength.comp (computableInLogSpace_wordSub k D d P)

private theorem length_lenSub_log (k D d P : ℕ) :
    ∃ C, ∀ s : GuardedSub k D d P,
      (encNat (lenSub s)).length ≤ C * (Nat.log2 (encGuardedSub k D d P s).length + 1) := by
  refine ⟨1, fun ⟨⟨w, a, p⟩, _⟩ => ?_⟩
  have hw_le : w.length ≤ (encPortQuery (w, a, p)).length := by
    enc_len [encPortQuery]
  simpa [lenSub] using length_encNat_le_log2 hw_le

private theorem computableInLogSpace_napOfSub (k D d P : ℕ) :
    ComputableInLogSpace (napOfSub (k := k) (D := D) (d := d) (P := P))
      (encGuardedSub k D d P) encNAP := by
  have hw := ComputableInLogSpace.fst encBits (encProd encNat encNat)
  have hap := ComputableInLogSpace.snd encBits (encProd encNat encNat)
  exact ((ComputableInLogSpace.pair (computableInLogSpace_bitsLength.comp hw) hap).restrict
    _).congr fun ⟨⟨w, a, p⟩, _⟩ => rfl

private theorem length_napOfSub_log (k D d P : ℕ) :
    ∃ C, ∀ s : GuardedSub k D d P,
      (encNAP (napOfSub s)).length ≤ C * (Nat.log2 (encGuardedSub k D d P s).length + 1) := by
  let E := D * Fintype.card (Register k) + d + 2
  have hid_len : ∃ C, ∀ s : GuardedSub k D d P,
      (encNat (idSub s)).length ≤ C * (Nat.log2 (encGuardedSub k D d P s).length + 1) := by
    refine ⟨2 * E, fun ⟨⟨w, a, p⟩, hs⟩ => ?_⟩
    let L := Nat.log2 (encPortQuery (w, a, p)).length + 1
    have hL : 1 ≤ L := Nat.le_add_left _ _
    have hw_le : w.length ≤ (encPortQuery (w, a, p)).length := by
      enc_len [encPortQuery]
    have hln : (encNat w.length).length ≤ L := length_encNat_le_log2 hw_le
    obtain ⟨hla_lt, -⟩ := of_decide_eq_true hs
    have hla_le : (encNat a).length ≤ E * (L + 1) :=
      (Nat.le_of_lt_succ hla_lt).trans (Nat.mul_le_mul_left E (Nat.add_le_add_right hln 1))
    calc (encNat a).length
        ≤ E * (L + L) := hla_le.trans (Nat.mul_le_mul_left E (Nat.add_le_add_left hL L))
      _ = 2 * E * L := by ring
  have hport_len : ∃ C, ∀ s : GuardedSub k D d P,
      (encNat (portSub s)).length ≤ C * (Nat.log2 (encGuardedSub k D d P s).length + 1) := by
    refine ⟨Nat.size P, fun ⟨⟨w, a, p⟩, hs⟩ => ?_⟩
    obtain ⟨-, hlp_lt⟩ := of_decide_eq_true hs
    exact (Nat.le_of_lt_succ hlp_lt).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact pair_length_log (length_lenSub_log k D d P) (pair_length_log hid_len hport_len)

/-- Query `w[idx (f s)]?` in logarithmic space when `idx` is computed in linear space from an
`O(log L)`-bit summary `f s`. -/
private theorem computableInLogSpace_queryAt {k D d P : ℕ} {β : Type} {encB : β ↪ List Bool}
    {f : GuardedSub k D d P → β} {idx : β → ℕ}
    (hf : ComputableInLogSpace f (encGuardedSub k D d P) encB)
    (hlen : ∃ C, ∀ s, (encB (f s)).length ≤ C * (Nat.log2 (encGuardedSub k D d P s).length + 1))
    (hidx : ComputableInSpaceWithOutput idx encB encNat fun b => (encB b).length) :
    ComputableInLogSpace (fun s => (wordSub s)[idx (f s)]?)
      (encGuardedSub k D d P) (encSilentOption encBool) := by
  have hidx_log := comp_logSpace_of_length_log hf hlen hidx
  exact computableInLogSpace_bitsGetElem?.comp
    (ComputableInLogSpace.pair (computableInLogSpace_wordSub k D d P) hidx_log)

private theorem computableInLogSpace_recipeSymbols (D : ℕ) {k' d P : ℕ}
    {vFun : GuardedSub k' D d P → ℕ}
    (hv_log : ComputableInLogSpace vFun (encGuardedSub k' D d P) encNat)
    (hv_len : ∃ C, ∀ s, (encNat (vFun s)).length ≤
      C * (Nat.log2 (encGuardedSub k' D d P s).length + 1)) :
    ∀ recs : List (PredRecipe k' State),
      ComputableInLogSpace
        (fun s : GuardedSub k' D d P =>
          recs.map fun rec =>
            (wordSub s)[queryIndex (k := k') (radix D (lenSub s))
              (evalPredRecipe rec (radix D (lenSub s)) (vFun s))]?)
        (encGuardedSub k' D d P) (encList (encSilentOption encBool))
  | [] => ComputableInLogSpace.const []
  | rec :: recs => by
    have hnv_log := ComputableInLogSpace.pair (computableInLogSpace_lenSub k' D d P) hv_log
    have hnv_len := pair_length_log (length_lenSub_log k' D d P) hv_len
    have hidx_space : ComputableInSpaceWithOutput
        (fun p : ℕ × ℕ => queryIndex (k := k') (radix D p.1) (evalPredRecipe rec (radix D p.1) p.2))
        (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length := by
      have hB := radix_budget D (fst encNat encNat)
      exact queryIndex_budget (k := k') hB (evalPredRecipe_budget rec hB (snd encNat encNat))
    have hhead := computableInLogSpace_queryAt hnv_log hnv_len hidx_space
    have htail := computableInLogSpace_recipeSymbols D hv_log hv_len recs
    exact ComputableInLogSpace.listCons hhead htail

private theorem budget_listGetDOptionBool {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} :
    ∀ (idx : ℕ) {l : α → List (Option Bool)},
      ComputableInSpaceWithOutput l enc (encList (encSilentOption encBool)) S →
      ComputableInSpaceWithOutput (fun x => (l x).getD idx none) enc (encSilentOption encBool) S
  | 0, l, hl => (budget_headD none hl).of_enc_eq fun x => by cases l x <;> rfl
  | idx + 1, l, hl =>
    (budget_listGetDOptionBool idx (budget_tail hl)).of_enc_eq fun x => by cases l x <;> rfl

private theorem ge_bound_or_port_ge_of_portGuard_false {k' D d P : ℕ} {w : List Bool} {a p : ℕ}
    (h : portGuard k' D d P (w, a, p) = false) :
    clockedVertexBound (k := k') D d w.length ≤ a ∨ P ≤ p := by
  have hnot := of_decide_eq_false h
  by_cases ha : a < clockedVertexBound (k := k') D d w.length
  · refine Or.inr ?_
    by_contra hp
    exact hnot ⟨length_encNat_lt_of_lt_clockedVertexBound ha,
      length_encNat_lt_of_lt_port (Nat.lt_of_not_ge hp)⟩
  · exact Or.inl (Nat.le_of_not_lt ha)

/-- A port lookup that returns `z` outside the clocked box and at ports at least `P` is
computable in logarithmic space once it is computable on the triples that pass `portGuard`. -/
private theorem computableInLogSpace_of_portGuard {k' D d P : ℕ} {β : Type}
    {encB : β ↪ List Bool} {f : Triple → β} (z : β)
    (hge : ∀ w a p, clockedVertexBound (k := k') D d w.length ≤ a → f (w, a, p) = z)
    (hport : ∀ w a p, P ≤ p → f (w, a, p) = z)
    (htrue : ComputableInLogSpace (f ∘ Subtype.val) (encGuardedSub k' D d P) encB) :
    ComputableInLogSpace f encPortQuery encB := by
  refine (ComputableInLogSpace.ite_subtype (computableInLogSpace_portGuard k' D d P) htrue
    ((ComputableInLogSpace.const z).restrict _)).congr_fun fun ⟨w, a, p⟩ => ?_
  by_cases hg : portGuard k' D d P (w, a, p) = true
  · simp [hg]
  · have hg' := Bool.eq_false_iff.mpr hg
    rcases ge_bound_or_port_ge_of_portGuard_false hg' with ha | hp
    · simp [hg', hge w a p ha]
    · simp [hg', hport w a p hp]

private abbrev encOutQueryPack : NAP × Option Bool ↪ List Bool :=
  encProd encNAP (encSilentOption encBool)

private noncomputable def outQueryPack {k D d : ℕ} (s : GuardedSub k D d 2) :
    NAP × Option Bool :=
  let z := napOfSub s
  let B := radix D z.len
  (z, (wordSub s)[queryIndex (k := k) B (z.id % vertexBound (k := k) B)]?)

private theorem outQueryPack_log (k D d : ℕ) :
    ComputableInLogSpace outQueryPack (encGuardedSub k D d 2) encOutQueryPack ∧
    ∃ C, ∀ s : GuardedSub k D d 2, (encOutQueryPack (outQueryPack s)).length ≤
      C * (Nat.log2 (encGuardedSub k D d 2 s).length + 1) := by
  have hnap_log := computableInLogSpace_napOfSub k D d 2
  have hnap_len := length_napOfSub_log k D d 2
  have hidxOut_space : ComputableInSpaceWithOutput
      (fun z : NAP =>
        queryIndex (k := k) (radix D z.len) (z.id % vertexBound (k := k) (radix D z.len)))
      encNAP encNat fun z => (encNAP z).length := by
    have hB := radix_budget D (by space : ComputableInSpaceWithOutput NAP.len encNAP encNat _)
    have hN := vertexBound_budget (k := k) hB
    exact queryIndex_budget (k := k) hB (by space)
  have hsymOut_log := computableInLogSpace_queryAt hnap_log hnap_len hidxOut_space
  exact ⟨ComputableInLogSpace.pair hnap_log hsymOut_log,
    pair_length_log hnap_len (optionBool_length_log hsymOut_log)⟩

/-- Outgoing port multiplicity `clockedOutCount machine D d w a p` is computable in deterministic
logarithmic space. -/
theorem computableInLogSpace_clockedOutCount (machine : MultiTapePTM k Bool State) (D d : ℕ) :
    ComputableInLogSpace
      (fun (w, a, p) => clockedOutCount machine D d w a p)
      encPortQuery encNat := by
  obtain ⟨hpack_log, hpack_len⟩ := outQueryPack_log k D d
  have hcnt_space : ComputableInSpaceWithOutput
      (fun z : NAP × Option Bool =>
        clockedOutCountWithSymbol machine D d z.1.len z.1.id z.1.port z.2)
      encOutQueryPack encNat fun z => (encOutQueryPack z).length :=
    clockedOutCountWithSymbol_budget machine D d (by space) (by space) (by space) (by space)
  let f : Triple → ℕ := fun (w, a, p) => clockedOutCount machine D d w a p
  have htrue : ComputableInLogSpace (f ∘ Subtype.val) (encGuardedSub k D d 2) encNat :=
    (comp_logSpace_of_length_log hpack_log hpack_len hcnt_space).congr_fun fun ⟨⟨w, a, p⟩, _⟩ => rfl
  exact computableInLogSpace_of_portGuard 0 (fun _ _ p ha => clockedOutCount_eq_zero_of_ge_bound
    machine ha p) (fun _ a _ hp => clockedOutCount_eq_zero_of_port_ge machine a hp) htrue

/-- The packed symbol list has one entry per predecessor recipe. -/
private theorem ofFn_getD_predRecipeSymbols (machine : MultiTapePTM k Bool State)
    (f : PredRecipe k State → Option Bool) :
    (List.ofFn fun i : Fin (inPortBound machine) => ((predRecipes machine).map f).getD i.val none) =
      (predRecipes machine).map f :=
  List.ofFn_getD_eq_of_length none (List.length_map _)

/-- Outgoing paired-port lookup `clockedOutPort machine D d w a p` is computable in deterministic
logarithmic space. -/
theorem computableInLogSpace_clockedOutPort (machine : MultiTapePTM k Bool State) (D d : ℕ) :
    ComputableInLogSpace
      (fun (w, a, p) => clockedOutPort machine D d w a p)
      encPortQuery (encSilentOption (encProd encNat encNat)) := by
  obtain ⟨hpack1_log, hpack1_len⟩ := outQueryPack_log k D d
  have hvVal_space : ComputableInSpaceWithOutput
      (fun z : NAP × Option Bool =>
        ((coinOutTargetsWithSymbol machine (radix D z.1.len) z.1.len
          (z.1.id % vertexBound (k := k) (radix D z.1.len)) z.2)[z.1.port]?).getD 0)
      encOutQueryPack encNat fun z => (encOutQueryPack z).length := by
    have hz := fst encNAP (encSilentOption encBool)
    have hn := encNAP_len_budget hz
    have hsym := snd encNAP (encSilentOption encBool)
    have hB := radix_budget D hn
    have hN := vertexBound_budget (k := k) hB
    have houtList :=
      coinOutTargetsWithSymbol_budget machine hB hn (budget_natMod (encNAP_id_budget hz) hN) hsym
    exact getElem?_getD_zero_budget 2 (fun _ => length_coinOutTargetsWithSymbol_le ..) houtList
      (encNAP_port_budget hz)
  have hvVal_log := comp_logSpace_of_length_log hpack1_log hpack1_len hvVal_space
  have hvVal_len := length_log_of_inSpace hpack1_len hvVal_space
  have hinSyms_log := computableInLogSpace_recipeSymbols D hvVal_log hvVal_len
    (predRecipes machine)
  have hpack2_log := ComputableInLogSpace.pair hpack1_log hinSyms_log
  have hpack2_len := pair_length_log hpack1_len
    (optionBoolList_length_log (inPortBound machine) hinSyms_log fun _ => List.length_map _)
  have hp1 := fst encOutQueryPack (encList (encSilentOption encBool))
  have hz := budget_comp_linear (fst encNAP (encSilentOption encBool)) hp1
  have hsymOut := budget_comp_linear (snd encNAP (encSilentOption encBool)) hp1
  have hinSyms := snd encOutQueryPack (encList (encSilentOption encBool))
  have hout_space := clockedOutPortWithSymbols_budget machine D d _
    (encNAP_len_budget hz) (encNAP_id_budget hz) (encNAP_port_budget hz) hsymOut
    (fun i => budget_listGetDOptionBool i.val hinSyms)
  let f : Triple → Option (ℕ × ℕ) := fun (w, a, p) => clockedOutPort machine D d w a p
  have htrue : ComputableInLogSpace (f ∘ Subtype.val) (encGuardedSub k D d 2)
      (encSilentOption (encProd encNat encNat)) := by
    refine (comp_logSpace_of_length_log hpack2_log hpack2_len hout_space).congr_fun
      fun ⟨⟨w, a, p⟩, _⟩ => ?_
    dsimp only [Function.comp_apply, f, outQueryPack, napOfSub, wordSub, lenSub, idSub, portSub]
    dsimp only [clockedOutPortWithSymbols, clockedOutPort, clockedOutPortWithSources,
      coinInSources]
    rw [ofFn_getD_predRecipeSymbols]
    split_ifs
    · split <;> rename_i htarget <;> simp only [htarget, Option.getD]
    · rfl
  exact computableInLogSpace_of_portGuard none (fun _ _ p ha => clockedOutPort_eq_none_of_ge_bound
    machine ha p) (fun _ a _ hp => clockedOutPort_eq_none_of_port_ge machine a hp) htrue

/-- Incoming paired-port lookup `clockedInPort machine D d w b q` is computable in deterministic
logarithmic space. -/
theorem computableInLogSpace_clockedInPort (machine : MultiTapePTM k Bool State) (D d : ℕ) :
    ComputableInLogSpace
      (fun (w, b, q) => clockedInPort machine D d w b q)
      encPortQuery (encSilentOption (encProd encNat encNat)) := by
  let P := inPortBound machine
  have hnap_log := computableInLogSpace_napOfSub k D d P
  have hnap_len := length_napOfSub_log k D d P
  have hv_space : ComputableInSpaceWithOutput
      (fun z : NAP => z.id % vertexBound (k := k) (radix D z.len))
      encNAP encNat fun z => (encNAP z).length := by
    have hz := budget_id (enc := encNAP) (.refl _)
    have hB := radix_budget D (encNAP_len_budget hz)
    exact budget_natMod (encNAP_id_budget hz) (vertexBound_budget (k := k) hB)
  have hv_log := comp_logSpace_of_length_log hnap_log hnap_len hv_space
  have hv_len := length_log_of_inSpace hnap_len hv_space
  have hinSyms_log := computableInLogSpace_recipeSymbols D hv_log hv_len (predRecipes machine)
  have hpack1_log := ComputableInLogSpace.pair hnap_log hinSyms_log
  have hpack1_len := pair_length_log hnap_len
    (optionBoolList_length_log P hinSyms_log fun _ => List.length_map _)
  let encPack1 := encProd encNAP (encList (encSilentOption encBool))
  have hidxPred_space : ComputableInSpaceWithOutput
      (fun z : NAP × List (Option Bool) =>
        queryIndex (k := k) (radix D z.1.len)
          (((coinInSourcesWithSymbols machine (radix D z.1.len) z.1.len
            (z.1.id % vertexBound (k := k) (radix D z.1.len))
            (List.ofFn fun i : Fin P => z.2.getD i.val none))[z.1.port]?).getD 0))
      encPack1 encNat fun z => (encPack1 z).length := by
    have hz := fst encNAP (encList (encSilentOption encBool))
    have hn := encNAP_len_budget hz
    have hinSyms := snd encNAP (encList (encSilentOption encBool))
    have hB := radix_budget D hn
    have hN := vertexBound_budget (k := k) hB
    have hinList := coinInSourcesWithSymbols_ofFn_budget machine
      (fun i z => z.2.getD i.val none)
      hB hn (budget_natMod (encNAP_id_budget hz) hN)
      (fun i => budget_listGetDOptionBool i.val hinSyms)
    have huVal := getElem?_getD_zero_budget P (fun _ => length_coinInSourcesWithSymbols_le ..)
      hinList (encNAP_port_budget hz)
    exact queryIndex_budget (k := k) hB huVal
  have hsymPred_log := computableInLogSpace_queryAt hpack1_log hpack1_len hidxPred_space
  have hpack2_log := ComputableInLogSpace.pair hpack1_log hsymPred_log
  have hpack2_len := pair_length_log hpack1_len (optionBool_length_log hsymPred_log)
  have hp1 := fst encPack1 (encSilentOption encBool)
  have hz := budget_comp_linear (fst encNAP (encList (encSilentOption encBool))) hp1
  have hinSyms := budget_comp_linear (snd encNAP (encList (encSilentOption encBool))) hp1
  have hsymPred := snd encPack1 (encSilentOption encBool)
  have hin_space := clockedInPortWithSymbols_budget machine D d _
    (encNAP_len_budget hz) (encNAP_id_budget hz) (encNAP_port_budget hz)
    (fun i => budget_listGetDOptionBool i.val hinSyms) hsymPred
  let f : Triple → Option (ℕ × ℕ) := fun (w, b, q) => clockedInPort machine D d w b q
  have htrue : ComputableInLogSpace (f ∘ Subtype.val) (encGuardedSub k D d P)
      (encSilentOption (encProd encNat encNat)) := by
    refine (comp_logSpace_of_length_log hpack2_log hpack2_len hin_space).congr_fun
      fun ⟨⟨w, b, q⟩, _⟩ => ?_
    dsimp only [Function.comp_apply, f, napOfSub, wordSub, lenSub, idSub, portSub]
    dsimp only [clockedInPortWithSymbols, clockedInPort, clockedInPortWithSources,
      coinInSources]
    rw [ofFn_getD_predRecipeSymbols]
    split_ifs
    · split <;> rename_i htarget <;> simp only [htarget, Option.getD]
    · rfl
  exact computableInLogSpace_of_portGuard none (fun _ _ q hb => clockedInPort_eq_none_of_ge_bound
    machine hb q) (fun _ b _ hq => clockedInPort_eq_none_of_port_ge machine b hq) htrue

end PortLogSpace

end Turing.MultiTapePTM.ConfigurationGraph
