/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.DHPSI.Security
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Tactic.PPT

/-!
# Tests and non-vacuity checks for word-level `DH-PSI` security

Covers:
1. Concrete deterministic-RO round-trips (including empty-peer sets), canonicalization,
   non-subgroup/identity/zero-exponent `Option` rejection, and nonzero collision-induced
   false-positive witnesses over the Schnorr subgroup of order `11` modulo `23` (`d23`), together
   with universal rejection theorems across arbitrary `DecodablePrimeOrderGroupFamily` and odd-order
   `schnorrDecodableGroups` instances.
2. An unconditional non-vacuity witness `not_dhpsiServer2Secure_const_d23` proving that
   `DHPSIServer2Secure schnorrDecodableGroups (fun _ => PMF.pure d23)` fails unconditionally via
   an explicit adaptive ROM distinguisher `server2BrokenEnv`.
-/

public section

namespace CslibFrontierTests.Crypto.DHPSISecurity

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.DHPSI Cslib.Probability
open Turing.MultiTapeTM OracleComp
open scoped NNReal

/-! ### 1. Concrete Schnorr-group fixture and word-level RO boundary tests -/

/-- Valid Schnorr group parameters `(23, 11, 2)`: subgroup of order `11` modulo `23`. -/
@[expose] def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

/-- Order of `d23` is definitionally `11`. -/
private theorem order_d23 : schnorrDecodableGroups.order d23 = 11 := rfl

/-- Concrete generator of `d23` in `Carrier d23`. -/
@[expose] def g23 : schnorrDecodableGroups.Carrier d23 :=
  schnorrDecodableGroups.generator d23

/-- Deterministic collision-free hash function on four 2-bit inputs into `d23`. -/
@[expose] def toyH (w : List Bool) : schnorrDecodableGroups.Carrier d23 :=
  match w with
  | [false] => (1 : ZMod (schnorrDecodableGroups.order d23)) • g23
  | [false, true] => (2 : ZMod (schnorrDecodableGroups.order d23)) • g23
  | [true, false] => (3 : ZMod (schnorrDecodableGroups.order d23)) • g23
  | [true, true] => (4 : ZMod (schnorrDecodableGroups.order d23)) • g23
  | _ => 0

/-- Toy client unit key `3 ∈ (ZMod (order d23))ˣ`. -/
@[expose] def toyAlpha : (ZMod (schnorrDecodableGroups.order d23))ˣ :=
  ZMod.unitOfCoprime 3 (by decide)

/-- Toy server unit key `5 ∈ (ZMod (order d23))ˣ`. -/
@[expose] def toyBeta : (ZMod (schnorrDecodableGroups.order d23))ˣ :=
  ZMod.unitOfCoprime 5 (by decide)

/-- Client input list with out-of-order and duplicate entries. -/
@[expose] def toyClientInput : List (List Bool) :=
  [[true, false], [false], [true, false]]

/-- Server input list with out-of-order entries. -/
@[expose] def toyServerInput : List (List Bool) :=
  [[true, true], [true, false], [false, true]]

/-- Oracle witness verifying `toyH` has no cross-set collisions on `toyClientInput` and
`toyServerInput`. -/
private theorem toyH_noCrossCollision :
    ∀ x ∈ toyClientInput, ∀ y ∈ toyServerInput, toyH x = toyH y → x = y := by
  intro x hx y hy hxy
  have hinj := schnorrDecodableGroups.smul_generator_injective d23
  dsimp only [toyClientInput, toyServerInput] at hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp only [toyH] at hxy
  · exact absurd (congrArg ZMod.val (hinj hxy)) (by decide)
  · rfl
  · exact absurd (congrArg ZMod.val (hinj hxy)) (by decide)
  · exact absurd (congrArg ZMod.val (hinj hxy)) (by decide)
  · exact absurd (congrArg ZMod.val (hinj hxy)) (by decide)
  · exact absurd (congrArg ZMod.val (hinj hxy)) (by decide)
  · exact absurd (congrArg ZMod.val (hinj hxy)) (by decide)
  · rfl
  · exact absurd (congrArg ZMod.val (hinj hxy)) (by decide)

private theorem toyH_no_zero_client : ¬ ∃ x ∈ toyClientInput, toyH x = 0 := by
  rintro ⟨x, hx, h0⟩
  simp only [toyClientInput, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    exact absurd (by simpa only [toyH] using h0)
      (smul_ne_zero (by decide) (show g23 ≠ 0 from schnorrDecodableGroups.generator_ne_zero d23))

private theorem toyH_no_zero_server : ¬ ∃ y ∈ toyServerInput, toyH y = 0 := by
  rintro ⟨y, hy, h0⟩
  simp only [toyServerInput, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;>
    exact absurd (by simpa only [toyH] using h0)
      (smul_ne_zero (by decide) (show g23 ≠ 0 from schnorrDecodableGroups.generator_ne_zero d23))

/-- Deterministic RO execution of `dhpsiClientRound1Word` and 2-message `dhpsiClientFinalizeWord`
recovers canonical `some [[true, false]]` (and `some []` against an empty server set). -/
theorem concrete_roundtrip_client2 :
    let H : List Bool → schnorrDecodableGroups.Carrier d23 := toyH
    let α : ℕ := (toyAlpha : ZMod (schnorrDecodableGroups.order d23)).val
    let β : ℕ := (toyBeta : ZMod (schnorrDecodableGroups.order d23)).val
    let hA := (dhpsiCanonWords toyClientInput).map fun x =>
      (x, schnorrDecodableGroups.encode d23 (H x))
    let hB := (dhpsiCanonWords toyServerInput).map fun y =>
      (y, schnorrDecodableGroups.encode d23 (H y))
    (ProbOracleComp.runWith
      (fun q : Unit × List Bool =>
        StateT.lift (PMF.pure (schnorrDecodableGroups.encode d23 (H q.2))))
      (dhpsiClientRound1Word schnorrDecodableGroups (dhpsiHashLen schnorrDecodableGroups d23)
        d23 α toyClientInput) ()).map (fun r => (r.1.map List.toFinset, r.2)) =
      PMF.pure (some ((clientRound1 H toyAlpha toyClientInput.toFinset).image
        (schnorrDecodableGroups.encode d23)), ()) ∧
    (do
      let msg₁ ← dhpsiBlindWords schnorrDecodableGroups d23 α (hA.map Prod.snd)
      let echoed ← dhpsiDoubleBlindWords schnorrDecodableGroups d23 β msg₁
      let srvB ← dhpsiBlindWords schnorrDecodableGroups d23 β (hB.map Prod.snd)
      dhpsiClientFinalizeWord schnorrDecodableGroups d23 α hA ⟨echoed, srvB⟩) =
      some [[true, false]] ∧
    (do
      let msg₁ ← dhpsiBlindWords schnorrDecodableGroups d23 α (hA.map Prod.snd)
      let echoed ← dhpsiDoubleBlindWords schnorrDecodableGroups d23 β msg₁
      let srvB ← dhpsiBlindWords schnorrDecodableGroups d23 β []
      dhpsiClientFinalizeWord schnorrDecodableGroups d23 α hA ⟨echoed, srvB⟩) =
      some [] := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [toyH_no_zero_client, ↓reduceIte] using
      runWith_dhpsiClientRound1Word_det schnorrDecodableGroups d23 toyH toyAlpha
        toyClientInput (dhpsiHashLen schnorrDecodableGroups d23)
        (fun x _ => length_encode_le_dhpsiHashLen schnorrDecodableGroups d23 (toyH x)) ()
  · have hfin := dhpsiClientFinalizeWord_eq_inter schnorrDecodableGroups d23 toyH toyAlpha toyBeta
      toyClientInput toyServerInput toyH_noCrossCollision
    have hcanon : dhpsiCanonInter toyClientInput toyServerInput = [[true, false]] := by decide
    simp only [toyH_no_zero_client, toyH_no_zero_server, or_self, ↓reduceIte, hcanon] at hfin
    simpa only [List.map_map, Function.comp_def] using hfin
  · have hfin := dhpsiClientFinalizeWord_eq_inter schnorrDecodableGroups d23 toyH toyAlpha toyBeta
      toyClientInput [] (fun _ _ _ hy => by cases hy)
    have hcanon : dhpsiCanonInter toyClientInput [] = [] := by decide
    have hnil : dhpsiCanonWords ([] : List (List Bool)) = [] := rfl
    simp only [toyH_no_zero_client, List.not_mem_nil, false_and, exists_false, or_false, ↓reduceIte,
      hcanon, hnil, List.map_nil] at hfin
    simpa only [List.map_map, Function.comp_def] using hfin

/-- Deterministic RO execution of `dhpsiServerRound2Word`, `dhpsiClientRound3Word`, and
3-message `dhpsiServerFinalizeWord` recovers `some [[true, false]]`. -/
theorem concrete_roundtrip_server3 :
    let H : List Bool → schnorrDecodableGroups.Carrier d23 := toyH
    let α : ℕ := (toyAlpha : ZMod (schnorrDecodableGroups.order d23)).val
    let β : ℕ := (toyBeta : ZMod (schnorrDecodableGroups.order d23)).val
    let hA := (dhpsiCanonWords toyClientInput).map fun x =>
      (x, schnorrDecodableGroups.encode d23 (H x))
    let hB := (dhpsiCanonWords toyServerInput).map fun y =>
      (y, schnorrDecodableGroups.encode d23 (H y))
    let msg₁ := (dhpsiBlindWords schnorrDecodableGroups d23 α (hA.map Prod.snd)).getD []
    (ProbOracleComp.runWith
      (fun q : Unit × List Bool =>
        StateT.lift (PMF.pure (schnorrDecodableGroups.encode d23 (H q.2))))
      (dhpsiServerRound2Word schnorrDecodableGroups (dhpsiHashLen schnorrDecodableGroups d23)
        d23 β msg₁ toyServerInput) () =
      PMF.pure ((dhpsiDoubleBlindWords schnorrDecodableGroups d23 β msg₁).bind fun echoed =>
        (dhpsiBlindWords schnorrDecodableGroups d23 β (hB.map Prod.snd)).map
          (DHPSIServerResponseWord.mk echoed), ())) ∧
    (do
      let msg₁ ← dhpsiBlindWords schnorrDecodableGroups d23 α (hA.map Prod.snd)
      let echoed ← dhpsiDoubleBlindWords schnorrDecodableGroups d23 β msg₁
      let srvB ← dhpsiBlindWords schnorrDecodableGroups d23 β (hB.map Prod.snd)
      let echoed₂ ← dhpsiClientRound3Word schnorrDecodableGroups d23 α ⟨echoed, srvB⟩
      dhpsiServerFinalizeWord schnorrDecodableGroups d23 β hB echoed₂ msg₁) =
      some [[true, false]] := by
  refine ⟨?_, ?_⟩
  · simpa only [List.map_map, Function.comp_def] using
      runWith_dhpsiServerRound2Word_det schnorrDecodableGroups d23 toyH toyBeta _ toyServerInput
        (dhpsiHashLen schnorrDecodableGroups d23)
        (fun y _ => length_encode_le_dhpsiHashLen schnorrDecodableGroups d23 (toyH y)) ()
  · have hfin := dhpsiServerFinalizeWord_eq_inter schnorrDecodableGroups d23 toyH toyAlpha toyBeta
      toyClientInput toyServerInput toyH_noCrossCollision
    have hcanon : dhpsiCanonInter toyClientInput toyServerInput = [[true, false]] := by decide
    simp only [toyH_no_zero_client, toyH_no_zero_server, or_self, ↓reduceIte, hcanon] at hfin
    simpa only [List.map_map, Function.comp_def] using hfin

/-- `dhpsiCanonWords` deduplicates and sorts bit strings canonically. -/
theorem concrete_canon_dedup :
    dhpsiCanonWords toyClientInput = [[false], [true, false]] := by
  decide

/-- Non-element, non-canonical, trailing-zero-padded, order-2 twist, and identity encodings on `d23`
fail `isElem` and `decode` (where non-subgroup) and are rejected with `none` by `dhpsiBlindWord`,
`dhpsiBlindWords`, and `dhpsiDoubleBlindWords`. -/
theorem negative_invalid_words_return_none (e : ℕ) :
    let wBad := [true, false, true]
    let wZero := [false]
    let wNonCanon := [true, false]
    let wId := schnorrDecodableGroups.encode d23 0
    let wTwist := (22 : ℕ).bits
    let wPad := (2 : ℕ).bits ++ [false]
    schnorrDecodableGroups.isElem (d23, wBad) = false ∧
    schnorrDecodableGroups.isElem (d23, wZero) = false ∧
    schnorrDecodableGroups.isElem (d23, wNonCanon) = false ∧
    schnorrDecodableGroups.isElem (d23, wTwist) = false ∧
    schnorrDecodableGroups.isElem (d23, wPad) = false ∧
    schnorrDecodableGroups.decode d23 wBad = none ∧
    schnorrDecodableGroups.decode d23 wZero = none ∧
    schnorrDecodableGroups.decode d23 wNonCanon = none ∧
    dhpsiBlindWord schnorrDecodableGroups d23 e wBad = none ∧
    dhpsiBlindWord schnorrDecodableGroups d23 e wZero = none ∧
    dhpsiBlindWord schnorrDecodableGroups d23 e wNonCanon = none ∧
    dhpsiBlindWord schnorrDecodableGroups d23 e wId = none ∧
    dhpsiBlindWord schnorrDecodableGroups d23 e wTwist = none ∧
    dhpsiBlindWord schnorrDecodableGroups d23 e wPad = none ∧
    dhpsiBlindWords schnorrDecodableGroups d23 e [wId] = none ∧
    dhpsiDoubleBlindWords schnorrDecodableGroups d23 e [wTwist] = none := by
  have hb : schnorrDecodableGroups.isElem (d23, [true, false, true]) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have hz : schnorrDecodableGroups.isElem (d23, [false]) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have hn : schnorrDecodableGroups.isElem (d23, [true, false]) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have htw : schnorrDecodableGroups.isElem (d23, (22 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have hp : schnorrDecodableGroups.isElem (d23, (2 : ℕ).bits ++ [false]) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  refine ⟨hb, hz, hn, htw, hp,
    schnorrDecodableGroups.decode_eq_none_iff.mpr
      ((schnorrDecodableGroups.isElem_eq_false_iff d23 _).mp hb),
    schnorrDecodableGroups.decode_eq_none_iff.mpr
      ((schnorrDecodableGroups.isElem_eq_false_iff d23 _).mp hz),
    schnorrDecodableGroups.decode_eq_none_iff.mpr
      ((schnorrDecodableGroups.isElem_eq_false_iff d23 _).mp hn),
    by simp [dhpsiBlindWord, dhpsiIsValidElemWord, hb],
    by simp [dhpsiBlindWord, dhpsiIsValidElemWord, hz],
    by simp [dhpsiBlindWord, dhpsiIsValidElemWord, hn],
    by simp [dhpsiBlindWord, dhpsiIsValidElemWord],
    by simp [dhpsiBlindWord, dhpsiIsValidElemWord, htw],
    by simp [dhpsiBlindWord, dhpsiIsValidElemWord, hp],
    by simp [dhpsiBlindWords, dhpsiIsValidElemWord],
    (dhpsiDoubleBlindWords_eq_none_iff schnorrDecodableGroups d23 e _).mpr
      ⟨_, List.mem_singleton_self _,
        (dhpsiBlindWord_eq_none_iff schnorrDecodableGroups d23 e _).mpr (Or.inl htw)⟩⟩

/-- Universal rejection of malicious empty-set identity injection and non-subgroup words across
every `DecodablePrimeOrderGroupFamily`, every group `d`, every exponent `e`, and every hash table.
-/
theorem universal_rejects_identity_and_non_subgroup_injection
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : ℕ)
    (hSelf : List (List Bool × List Bool)) (echoed : List DHPSIDoubleBlindedWord)
    (peerBlinded : List (List Bool)) (u wBad : List Bool)
    (hbad : F.isElem (d, wBad) = false) :
    dhpsiBlindWord F d e (F.encode d 0) = none ∧
    dhpsiBlindWord F d e wBad = none ∧
    dhpsiBlindWord F d 0 u = none ∧
    dhpsiBlindWord F d (F.order d) u = none ∧
    dhpsiBlindWords F d e [F.encode d 0] = none ∧
    dhpsiBlindWords F d e [wBad] = none ∧
    dhpsiDoubleBlindWords F d e [F.encode d 0] = none ∧
    dhpsiDoubleBlindWords F d e [wBad] = none ∧
    dhpsiClientFinalizeWord F d e hSelf ⟨echoed, [F.encode d 0]⟩ = none ∧
    dhpsiClientFinalizeWord F d e hSelf ⟨echoed, [wBad]⟩ = none ∧
    dhpsiClientFinalizeWord F d e hSelf ⟨[⟨u, F.encode d 0⟩], peerBlinded⟩ = none ∧
    dhpsiClientFinalizeWord F d e hSelf ⟨[⟨u, wBad⟩], peerBlinded⟩ = none ∧
    dhpsiClientFinalizeWord F d e hSelf ⟨[⟨F.encode d 0, u⟩], peerBlinded⟩ = none ∧
    dhpsiServerFinalizeWord F d e hSelf echoed [F.encode d 0] = none ∧
    dhpsiServerFinalizeWord F d e hSelf echoed [wBad] = none ∧
    dhpsiServerFinalizeWord F d e hSelf [⟨u, F.encode d 0⟩] peerBlinded = none := by
  have hz_bw : dhpsiBlindWord F d e (F.encode d 0) = none :=
    (dhpsiBlindWord_eq_none_iff F d e _).mpr (Or.inr (Or.inl rfl))
  have hb_bw : dhpsiBlindWord F d e wBad = none :=
    (dhpsiBlindWord_eq_none_iff F d e wBad).mpr (Or.inl hbad)
  have h0_exp : dhpsiBlindWord F d 0 u = none := by
    by_cases hu : F.isElem (d, u)
    · rcases (F.isElem_eq_true_iff d u).mp hu with ⟨x, rfl⟩
      simp [dhpsiBlindWord_encode]
    · exact (dhpsiBlindWord_eq_none_iff F d 0 u).mpr (Or.inl (Bool.eq_false_iff.mpr hu))
  have hq_exp : dhpsiBlindWord F d (F.order d) u = none := by
    rw [← dhpsiBlindWord_mod F d (F.order d) u, Nat.mod_self]
    exact h0_exp
  have hz_iv : dhpsiIsValidElemWord F d (F.encode d 0) = false := by simp [dhpsiIsValidElemWord]
  have hb_iv : dhpsiIsValidElemWord F d wBad = false := by simp [dhpsiIsValidElemWord, hbad]
  exact ⟨hz_bw, hb_bw, h0_exp, hq_exp,
    (dhpsiBlindWords_eq_none_iff F d e _).mpr ⟨_, List.mem_singleton_self _, hz_bw⟩,
    (dhpsiBlindWords_eq_none_iff F d e _).mpr ⟨_, List.mem_singleton_self _, hb_bw⟩,
    (dhpsiDoubleBlindWords_eq_none_iff F d e _).mpr ⟨_, List.mem_singleton_self _, hz_bw⟩,
    (dhpsiDoubleBlindWords_eq_none_iff F d e _).mpr ⟨_, List.mem_singleton_self _, hb_bw⟩,
    (dhpsiFinalizeWords_eq_none_iff F d e _ _ _).mpr
      (Or.inl ⟨_, List.mem_singleton_self _, hz_bw⟩),
    (dhpsiFinalizeWords_eq_none_iff F d e _ _ _).mpr
      (Or.inl ⟨_, List.mem_singleton_self _, hb_bw⟩),
    (dhpsiFinalizeWords_eq_none_iff F d e _ _ _).mpr
      (Or.inr (Or.inr ⟨_, List.mem_singleton_self _, Or.inr hz_iv⟩)),
    (dhpsiFinalizeWords_eq_none_iff F d e _ _ _).mpr
      (Or.inr (Or.inr ⟨_, List.mem_singleton_self _, Or.inr hb_iv⟩)),
    (dhpsiFinalizeWords_eq_none_iff F d e _ _ _).mpr
      (Or.inr (Or.inr ⟨_, List.mem_singleton_self _, Or.inl hz_iv⟩)),
    (dhpsiFinalizeWords_eq_none_iff F d e _ _ _).mpr
      (Or.inl ⟨_, List.mem_singleton_self _, hz_bw⟩),
    (dhpsiFinalizeWords_eq_none_iff F d e _ _ _).mpr
      (Or.inl ⟨_, List.mem_singleton_self _, hb_bw⟩),
    (dhpsiFinalizeWords_eq_none_iff F d e _ _ _).mpr
      (Or.inr (Or.inr ⟨_, List.mem_singleton_self _, Or.inr hz_iv⟩))⟩

/-- Universal rejection of empty bit-string `[]` and canonical order-2 twist `(d.modulus - 1).bits`
across every odd-order Schnorr group (`2 < d.order`) and every exponent `α` (both odd and even). -/
theorem schnorr_rejects_nil_and_order_two_twist
    (d : schnorrGroups.Desc) (hq : 2 < d.order) (α : ℕ)
    (hA : List (List Bool × List Bool)) (echoed : List DHPSIDoubleBlindedWord) :
    schnorrDecodableGroups.isElem (d, []) = false ∧
    schnorrDecodableGroups.isElem (d, (d.modulus - 1).bits) = false ∧
    dhpsiBlindWord schnorrDecodableGroups d α [] = none ∧
    dhpsiBlindWord schnorrDecodableGroups d α (d.modulus - 1).bits = none ∧
    dhpsiClientFinalizeWord schnorrDecodableGroups d α hA ⟨echoed, [[]]⟩ = none ∧
    dhpsiClientFinalizeWord schnorrDecodableGroups d α hA
      ⟨echoed, [(d.modulus - 1).bits]⟩ = none ∧
    dhpsiServerFinalizeWord schnorrDecodableGroups d α hA echoed [[]] = none ∧
    dhpsiServerFinalizeWord schnorrDecodableGroups d α hA
      echoed [(d.modulus - 1).bits] = none := by
  have hnil : schnorrDecodableGroups.isElem (d, []) = false := by
    rw [schnorrDecodableGroups_isElem]
    have h0 : ofBits [] = 0 := rfl
    simp [SchnorrGroup.isElem, h0]
  have htw : schnorrDecodableGroups.isElem (d, (d.modulus - 1).bits) = false := by
    have hp2 : 2 < d.modulus := by
      have h1 := d.one_lt_generator
      have h2 := d.generator_lt
      omega
    have hqOdd : d.order % 2 = 1 :=
      (Nat.Prime.eq_two_or_odd d.prime_order).resolve_left (Nat.ne_of_gt hq)
    rw [schnorrDecodableGroups_isElem]
    simp only [SchnorrGroup.isElem, ofBits_bits]
    have : NeZero d.modulus := ⟨by omega⟩
    have hcast : (((d.modulus - 1) ^ d.order % d.modulus : ℕ) : ZMod d.modulus) =
        ((d.modulus - 1 : ℕ) : ZMod d.modulus) := by
      simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ d.modulus),
        ZMod.natCast_self, zero_sub, Nat.cast_one]
      have hodd : d.order = 2 * (d.order / 2) + 1 := by omega
      rw [hodd, pow_succ, pow_mul, neg_sq]
      simp
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
      ZMod.val_natCast_of_lt (by omega : d.modulus - 1 < d.modulus)] at hval
    have hne1 : (d.modulus - 1) ^ d.order % d.modulus ≠ 1 := by omega
    simp [hne1]
  obtain ⟨_, hbw1, _, _, _, _, _, _, _, hcf1, _, _, _, _, hsf1, _⟩ :=
    universal_rejects_identity_and_non_subgroup_injection
      schnorrDecodableGroups d α hA echoed [] [] [] hnil
  obtain ⟨_, hbw2, _, _, _, _, _, _, _, hcf2, _, _, _, _, hsf2, _⟩ :=
    universal_rejects_identity_and_non_subgroup_injection
      schnorrDecodableGroups d α hA echoed [] [] (d.modulus - 1).bits htw
  exact ⟨hnil, htw, hbw1, hbw2, hcf1, hcf2, hsf1, hsf2⟩

/-- Nonzero cross-set hash collisions on disjoint sets `[[false]]` and `[[true]]` cause
false-positive membership in both 2-message client and 3-message server finalization, whereas a
zero-valued hash function `fun _ => 0` is rejected with `none`. -/
theorem negative_collision_induces_false_positive :
    let Hcol : List Bool → schnorrDecodableGroups.Carrier d23 := fun _ => g23
    let Hzero : List Bool → schnorrDecodableGroups.Carrier d23 := fun _ => 0
    let A := [[false]]
    let B := [[true]]
    let α : ℕ := (toyAlpha : ZMod (schnorrDecodableGroups.order d23)).val
    let β : ℕ := (toyBeta : ZMod (schnorrDecodableGroups.order d23)).val
    let hA := A.map fun x => (x, schnorrDecodableGroups.encode d23 (Hcol x))
    let hB := B.map fun y => (y, schnorrDecodableGroups.encode d23 (Hcol y))
    dhpsiCanonInter A B = [] ∧
    (do
      let msg₁ ← dhpsiBlindWords schnorrDecodableGroups d23 α (hA.map Prod.snd)
      let echoed ← dhpsiDoubleBlindWords schnorrDecodableGroups d23 β msg₁
      let srvB ← dhpsiBlindWords schnorrDecodableGroups d23 β (hB.map Prod.snd)
      dhpsiClientFinalizeWord schnorrDecodableGroups d23 α hA ⟨echoed, srvB⟩) =
      some [[false]] ∧
    (do
      let msg₁ ← dhpsiBlindWords schnorrDecodableGroups d23 α (hA.map Prod.snd)
      let echoed ← dhpsiDoubleBlindWords schnorrDecodableGroups d23 β msg₁
      let srvB ← dhpsiBlindWords schnorrDecodableGroups d23 β (hB.map Prod.snd)
      let echoed₂ ← dhpsiClientRound3Word schnorrDecodableGroups d23 α ⟨echoed, srvB⟩
      dhpsiServerFinalizeWord schnorrDecodableGroups d23 β hB echoed₂ msg₁) =
      some [[true]] ∧
    dhpsiBlindWords schnorrDecodableGroups d23 α
      (A.map fun x => schnorrDecodableGroups.encode d23 (Hzero x)) = none := by
  have hg0 : (g23 : schnorrDecodableGroups.Carrier d23) ≠ 0 :=
    schnorrDecodableGroups.generator_ne_zero d23
  have hcomm : (toyBeta : ZMod (schnorrDecodableGroups.order d23)) •
      ((toyAlpha : ZMod (schnorrDecodableGroups.order d23)) • g23) =
      (toyAlpha : ZMod (schnorrDecodableGroups.order d23)) •
      ((toyBeta : ZMod (schnorrDecodableGroups.order d23)) • g23) :=
    smul_comm _ _ _
  refine ⟨by decide, ?_, ?_, by simp [dhpsiBlindWords, dhpsiIsValidElemWord]⟩
  · simp [Option.bind_eq_bind, dhpsiClientFinalizeWord, dhpsiFinalizeWords, dhpsiDoubleBlindWords,
      dhpsiBlindWords, schnorrDecodableGroups.smul_encode,
      (schnorrDecodableGroups.encode_injective d23).eq_iff, hg0, List.filter_cons, hcomm,
      dhpsiCanonWords]
  · simp [Option.bind_eq_bind, dhpsiServerFinalizeWord, dhpsiClientRound3Word, dhpsiFinalizeWords,
      dhpsiDoubleBlindWords, dhpsiBlindWords, schnorrDecodableGroups.smul_encode,
      (schnorrDecodableGroups.encode_injective d23).eq_iff, hg0, List.filter_cons, hcomm,
      dhpsiCanonWords]

/-! ### 2. Unconditional non-vacuity witness for `DHPSIServer2Secure` on fixed `d23` -/

/-- Adaptive distinguisher input phase: samples `r ← {0,1}^{n+1}` privately (without calling the RO)
and sets `clientSet = [false :: r, true :: r]`, `serverSet = []`, `state = r`. -/
private noncomputable def server2BrokenChoose (n : ℕ) (_d : schnorrDecodableGroups.Desc) :
    FunctionOracleComp Unit DHPSIChoice := do
  let r ← ProbOracleComp.sample (BitString.sampleList (n + 1))
  return ⟨[false :: r, true :: r], [], r⟩

/-- Adaptive distinguisher guess phase: queries the RO on `[false :: r, true :: r]` and checks
whether any nonzero exponent `k + 1 ∈ {1, ..., 10}` blinds the hashes to `inp.view.clientMsg`. -/
private noncomputable def server2BrokenGuess
    (inp : DHPSIGuessInput schnorrDecodableGroups.Desc DHPSIServerView2) :
    FunctionOracleComp Unit Bool := do
  let h ← dhpsiQueryHashes (dhpsiHashLen schnorrDecodableGroups d23)
    [false :: inp.state, true :: inp.state]
  return (List.range 10).any fun k =>
    decide ((dhpsiBlindWords schnorrDecodableGroups d23 (k + 1) (h.map Prod.snd)).getD [] =
      inp.view.clientMsg)

/-- Complete PPT adaptive ROM environment refuting `DHPSIServer2Secure` on fixed `d23`. -/
private noncomputable def server2BrokenEnv :
    DHPSIEnvironment schnorrDecodableGroups.Desc DHPSIServerView2 where
  choose := server2BrokenChoose
  guess := server2BrokenGuess

/-- Polynomial-time certificate for `server2BrokenEnv`. -/
private theorem server2BrokenEnv_isPPT :
    server2BrokenEnv.IsPPT schnorrDecodableGroups.encDesc encDHPSIServerView2 := by
  refine ⟨?_, ?_⟩
  · have harg : ComputableInPolyTime (fun p : ℕ × schnorrDecodableGroups.Desc => p.1 + 1)
        (encDHPSISetupInput schnorrDecodableGroups.encDesc) encUnary := by fun_prop
    have hs : IsOraclePPTOn (encDHPSISetupInput schnorrDecodableGroups.encDesc) encBits
        (fun p => ProbOracleComp.sample (BitString.sampleList (p.1 + 1))) :=
      (ComputableInPolyTime.sampleList harg).isOraclePPTOn (Operation := Unit)
    refine (hs.map (f := fun r : List Bool => (⟨[false :: r, true :: r], [], r⟩ : DHPSIChoice))
      (by fun_prop)).congr fun p State oracle s => ?_
    simp [server2BrokenEnv, server2BrokenChoose, PMF.map, PMF.pure_bind]
  · have hq : IsOraclePPTOn (encDHPSIGuessInput schnorrDecodableGroups.encDesc encDHPSIServerView2)
        (encList (encProd encBits encBits))
        (fun inp => dhpsiQueryHashes (dhpsiHashLen schnorrDecodableGroups d23)
          [false :: inp.state, true :: inp.state]) :=
      isOraclePPTOn_dhpsiQueryHashes (ComputableInPolyTime.const _) (by fun_prop)
    refine (hq.map_with (f := fun inp h => (List.range 10).any fun k =>
        decide ((dhpsiBlindWords schnorrDecodableGroups d23 (k + 1) (h.map Prod.snd)).getD [] =
          inp.view.clientMsg)) ?_).congr fun inp State oracle s => ?_
    · refine ComputableInPolyTime.anyConst (List.range 10) fun k _ => ?_
      refine ComputableInPolyTime.decide_eq' ?_ (by fun_prop)
      exact (computableInPolyTime_dhpsiBlindWords schnorrDecodableGroups
        (ComputableInPolyTime.const d23) (ComputableInPolyTime.const (k + 1))
        ((ComputableInPolyTime.map (ComputableInPolyTime.snd encBits encBits)).comp
          (ComputableInPolyTime.snd _ _))).optionGetDWithInput (.const [])
    · simp [server2BrokenEnv, server2BrokenGuess, PMF.map]

/-- Canonical sorting leaves `[false :: r, true :: r]` unchanged. -/
private theorem dhpsiCanonWords_false_true (r : List Bool) :
    dhpsiCanonWords [false :: r, true :: r] = [false :: r, true :: r] :=
  dhpsiCanonWords_eq_self_of_pairwise (by
    simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, and_true, false_implies, implies_true]
    exact List.Lex.rel (by decide : false < true))

/-- Running `dhpsiQueryHashes (dhpsiHashLen F d) [x, y]` with `x < y` on fresh queries `(x, y)`
draws two independent uniform group elements and appends them to the cache. -/
private theorem runWith_dhpsiROOracle_two_fresh (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {x y : List Bool} (hlt : x < y) {st : List ((Unit × List Bool) × List Bool)}
    (hx : st.lookup ((), x) = none) (hy : st.lookup ((), y) = none) :
    ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) [x, y]) st =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun t₀ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun t₁ =>
          let w₀ := F.encode d (t₀ • F.generator d)
          let w₁ := F.encode d (t₁ • F.generator d)
          ([(x, w₀), (y, w₁)], (((), y), w₁) :: (((), x), w₀) :: st) := by
  have hcanon : dhpsiCanonWords [x, y] = [x, y] :=
    dhpsiCanonWords_eq_self_of_pairwise (by simp [hlt])
  have hnePair : (((), y) == ((), x)) = false := beq_false_of_ne (by simp [hlt.ne.symm])
  simp only [dhpsiQueryHashes, hcanon, List.mapM_cons, List.mapM_nil, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    dhpsiROOracle, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, memoize_of_none _ _ _ hx, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  congr 1; funext t₀
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
  have hlookup : ((((), x), F.encode d (t₀ • F.generator d)) :: st).lookup ((), y) = none := by
    rw [List.lookup_cons, hnePair]; exact hy
  rw [memoize_of_none _ _ _ hlookup]
  simp only [Function.comp_def, Prod.map_apply, id_eq, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    List.take_of_length_le (length_encode_le_dhpsiHashLen F d _), PMF.map]

/-- Running `dhpsiQueryHashes (dhpsiHashLen F d) [x, y]` when `((), x)` and `((), y)` are already
cached returns the cached values deterministically without modifying the cache. -/
private theorem runWith_dhpsiROOracle_two_cached (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {x y : List Bool} (hlt : x < y) {st : List ((Unit × List Bool) × List Bool)}
    {w₀ w₁ : List Bool} (hx : st.lookup ((), x) = some w₀)
    (hy : st.lookup ((), y) = some w₁)
    (hw₀ : w₀.length ≤ dhpsiHashLen F d) (hw₁ : w₁.length ≤ dhpsiHashLen F d) :
    ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) [x, y]) st = PMF.pure ([(x, w₀), (y, w₁)], st) := by
  have hcanon : dhpsiCanonWords [x, y] = [x, y] :=
    dhpsiCanonWords_eq_self_of_pairwise (by simp [hlt])
  simp only [dhpsiQueryHashes, hcanon, List.mapM_cons, List.mapM_nil, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    dhpsiROOracle, PMF.bind_bind, PMF.pure_bind, Function.comp_def, ← PMF.bind_pure_comp,
    memoize_of_some _ _ _ _ hx, memoize_of_some _ _ _ _ hy, PMF.monad_pure_eq_pure,
    Prod.map_apply, id_eq, List.take_of_length_le hw₀, List.take_of_length_le hw₁]

/-- In `dhpsiServer2RealGame` on `fun _ => PMF.pure d23`, `server2BrokenEnv` succeeds with
probability `1`. -/
private theorem succProbability_real_server2Broken (n : ℕ) :
    Game.succProbability
      (dhpsiServer2RealGame schnorrDecodableGroups (fun _ => PMF.pure d23) server2BrokenEnv n) =
      1 := by
  set g := dhpsiServer2RealGame schnorrDecodableGroups (fun _ => PMF.pure d23) server2BrokenEnv n
  suffices hsup : ∀ b ∈ g.support, b = true by
    have hfalse : g false = 0 := by
      by_contra hne
      exact Bool.false_ne_true (hsup false hne)
    have hsum : ∑ b : Bool, g b = 1 := by simpa [tsum_fintype] using g.tsum_coe
    have ht : g true = 1 := by simpa [Fintype.sum_bool, hfalse] using hsum
    rw [Game.succProbability, ht, ENNReal.toNNReal_one]
  intro b hb
  dsimp only [g] at hb
  unfold dhpsiServer2RealGame at hb
  simp only [PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    exists_eq_left] at hb
  dsimp only [server2BrokenEnv] at hb
  rcases hb with ⟨⟨ch, st₀⟩, hch, α, hα, β, _, ⟨hA, st₁⟩, hhA, ⟨resp, st₂⟩, hresp, hb⟩
  simp only [server2BrokenChoose, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hch
  rcases hch with ⟨⟨r, s₀⟩, ⟨_, _, hpair⟩, hch⟩
  cases hpair; cases hch
  have hlt : false :: r < true :: r := List.Lex.rel (by decide)
  rw [dhpsiCanonWords_false_true,
    runWith_dhpsiROOracle_two_fresh schnorrDecodableGroups d23 hlt rfl rfl] at hhA
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hhA
  rcases hhA with ⟨t₀, _, t₁, _, hpair⟩
  rw [Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl, rfl⟩
  simp only [List.map_cons, List.map_nil] at hresp hb
  set w₀ := schnorrDecodableGroups.encode d23 (t₀ • schnorrDecodableGroups.generator d23)
  set w₁ := schnorrDecodableGroups.encode d23 (t₁ • schnorrDecodableGroups.generator d23)
  set st' : List ((Unit × List Bool) × List Bool) :=
    (((), true :: r), w₁) :: (((), false :: r), w₀) :: []
  have hsrv0 : ∃ resp0 : Option DHPSIServerResponseWord,
      ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
        (dhpsiServerRound2Word schnorrDecodableGroups (dhpsiHashLen schnorrDecodableGroups d23)
          d23 β ((dhpsiBlindWords schnorrDecodableGroups d23 α [w₀, w₁]).getD [])
          (dhpsiCanonWords []))
        st' = PMF.pure (resp0, st') := by
    simp only [dhpsiServerRound2Word, dhpsiQueryHashes, dhpsiCanonWords, List.foldl_nil,
      List.mapM_nil, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
    exact ⟨_, rfl⟩
  rcases hsrv0 with ⟨resp0, hsrv0⟩
  rw [hsrv0, PMF.mem_support_pure_iff, Prod.mk.injEq] at hresp
  rw [hresp.2] at hb
  have hne : ((), false :: r) ≠ ((), true :: r) := by simp
  have hlx : st'.lookup ((), false :: r) = some w₀ := by
    simp [st', List.lookup_cons, beq_false_of_ne hne]
  have hly : st'.lookup ((), true :: r) = some w₁ := by simp [st']
  have hg (cout : List (List Bool)) :
      ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
        (server2BrokenGuess {
          secParam := n
          groupParameters := d23
          state := r
          view := {
            serverSet := dhpsiCanonWords []
            keyExp := β
            clientMsg := (dhpsiBlindWords schnorrDecodableGroups d23 α [w₀, w₁]).getD []
          }
          clientOutput := cout
          serverOutput := []
        }) st' =
      PMF.pure ((List.range 10).any fun k =>
        decide ((dhpsiBlindWords schnorrDecodableGroups d23 (k + 1) [w₀, w₁]).getD [] =
          (dhpsiBlindWords schnorrDecodableGroups d23 α [w₀, w₁]).getD []), st') := by
    simp only [server2BrokenGuess, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
    rw [runWith_dhpsiROOracle_two_cached schnorrDecodableGroups d23 hlt hlx hly
      (length_encode_le_dhpsiHashLen schnorrDecodableGroups d23 _)
      (length_encode_le_dhpsiHashLen schnorrDecodableGroups d23 _)]
    simp [PMF.pure_bind]
  simp only [PMF.mem_support_map_iff, hg, PMF.mem_support_pure_iff] at hb
  rcases hb with ⟨⟨res, _⟩, hres, rfl⟩
  cases hres
  obtain ⟨_, hαlt⟩ := schnorrDecodableGroups.mem_support_sampleNonzeroExp n d23 hα
  rw [order_d23] at hαlt
  refine List.any_eq_true.mpr ⟨α - 1, List.mem_range.mpr (by omega), decide_eq_true ?_⟩
  rw [show α - 1 + 1 = α by omega]

/-- Every matching pair `(t₀, t₁)` in `ZMod (order d23) × ZMod (order d23)` for a fixed
`clientMsg` covers at most `4` values for each `k ∈ range 10`, yielding at most `40` out of
`121`. -/
private theorem card_pair_matching_le (L : List (List Bool)) :
    (Finset.univ.filter fun
      p : ZMod (schnorrDecodableGroups.order d23) × ZMod (schnorrDecodableGroups.order d23) =>
        (List.range 10).any fun k => decide ((dhpsiBlindWords schnorrDecodableGroups d23 (k + 1)
          [schnorrDecodableGroups.encode d23 (p.1 • schnorrDecodableGroups.generator d23),
           schnorrDecodableGroups.encode d23 (p.2 • schnorrDecodableGroups.generator d23)]).getD
            [] = L)).card ≤ 40 := by
  let G := schnorrDecodableGroups
  let enc (c : ZMod (G.order d23)) := G.encode d23 (c • G.generator d23)
  let step (k : ℕ) (p : ZMod (G.order d23) × ZMod (G.order d23)) : Bool :=
    decide ((dhpsiBlindWords G d23 (k + 1) [enc p.1, enc p.2]).getD [] = L)
  have hkpos (k : ℕ) (hk : k < 10) : ((k + 1 : ℕ) : ZMod (G.order d23)) ≠ 0 := fun h0 => by
    have hdvd := (ZMod.natCast_eq_zero_iff (k + 1) _).mp h0
    rw [order_d23] at hdvd
    exact absurd (Nat.le_of_dvd (Nat.succ_pos k) hdvd) (by omega)
  by_cases hLnil : L = []
  · subst hLnil
    refine (Finset.card_le_card (t := Finset.univ.filter
      fun p : ZMod (G.order d23) × ZMod (G.order d23) => p.1 = 0 ∨ p.2 = 0) fun p hp => ?_).trans
      (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
      List.mem_range] at hp ⊢
    rcases hp with ⟨k, hk, hpk⟩
    have hEq := of_decide_eq_true hpk
    by_contra hnz
    have hbw (c) (hc : c ≠ 0) : dhpsiBlindWord G d23 (k + 1) (enc c) ≠ none := by
      rw [dhpsiBlindWord_encode]
      simp only [smul_ne_zero hc (G.generator_ne_zero d23), hkpos k hk, or_self, ↓reduceIte, Ne,
        reduceCtorEq, not_false_eq_true]
    rcases hb : dhpsiBlindWords G d23 (k + 1) [enc p.1, enc p.2] with _ | ws
    · rcases (dhpsiBlindWords_eq_none_iff G d23 (k + 1) _).mp hb with ⟨w, hw, hwn⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw.elim (fun h => hbw p.1 (fun h0 => hnz (Or.inl h0)) (h ▸ hwn))
        (fun h => hbw p.2 (fun h0 => hnz (Or.inr h0)) (h ▸ hwn))
    · rw [hb, Option.getD_some] at hEq
      dsimp only [dhpsiBlindWords] at hb
      split_ifs at hb
      exact List.not_mem_nil ((hEq ▸ Option.some.inj hb) ▸
        mem_dhpsiCanonWords.mpr (List.mem_map_of_mem List.mem_cons_self))
  have hsub : (Finset.univ.filter fun p => (List.range 10).any fun k => step k p) ⊆
      (Finset.range 10).biUnion fun k => Finset.univ.filter (fun p => step k p = true) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_range,
      Finset.mem_biUnion, Finset.mem_range] at hp ⊢
    exact hp
  have hcard : ∀ k ∈ Finset.range 10, (Finset.univ.filter fun p => step k p = true).card ≤ 4 := by
    intro k hk
    have hk0 := hkpos k (Finset.mem_range.mp hk)
    let f (p : ZMod (G.order d23) × ZMod (G.order d23)) : List Bool × List Bool :=
      (enc (((k + 1 : ℕ) : ZMod (G.order d23)) * p.1),
       enc (((k + 1 : ℕ) : ZMod (G.order d23)) * p.2))
    have hinj : Function.Injective f := fun p₁ p₂ h =>
      Prod.ext (mul_left_cancel₀ hk0 (G.smul_generator_injective d23
          (G.encode_injective d23 (Prod.ext_iff.mp h).1)))
        (mul_left_cancel₀ hk0 (G.smul_generator_injective d23
          (G.encode_injective d23 (Prod.ext_iff.mp h).2)))
    have hstep_some (p) (hsp : step k p = true) :
        L = dhpsiCanonWords [G.smul (d23, k + 1, enc p.1), G.smul (d23, k + 1, enc p.2)] := by
      have hEq := of_decide_eq_true hsp
      dsimp only [dhpsiBlindWords] at hEq
      split_ifs at hEq
      · exact hEq.symm
      · exact absurd hEq.symm hLnil
    rcases (Finset.univ.filter fun p => step k p = true).eq_empty_or_nonempty with
      hempty | ⟨p₀, hp₀⟩
    · simp [hempty]
    · have himg : (Finset.univ.filter (fun p => step k p = true)).image f ⊆
          L.toFinset ×ˢ L.toFinset := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        simp [Finset.mem_product, hstep_some p (Finset.mem_filter.mp hp).2, enc, G.smul_encode, f,
          mul_smul]
      have hl : L.toFinset.card ≤ 2 :=
        (List.toFinset_card_le L).trans
          (hstep_some p₀ (Finset.mem_filter.mp hp₀).2 ▸ length_dhpsiCanonWords_le _)
      rw [← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card himg).trans
        (by simpa [Finset.card_product] using Nat.mul_le_mul hl hl)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le).trans ((Finset.sum_le_sum hcard).trans (by simp)))

/-- When `r` misses the simulator cache `st₁`, `server2BrokenGuess` succeeds with probability at
most `40 / 121`. -/
private theorem succProbability_guess_fresh_le (n : ℕ) (view : DHPSIServerView2)
    {st₁ : List ((Unit × List Bool) × List Bool)} {r : List Bool}
    (hx : st₁.lookup ((), false :: r) = none) (hy : st₁.lookup ((), true :: r) = none) :
    ((ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
      (server2BrokenGuess ⟨n, d23, r, view, [], []⟩) st₁).map Prod.fst) true ≤
      (40 : ENNReal) / 121 := by
  have hlt : false :: r < true :: r := List.Lex.rel (by decide)
  have hrun : (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
      (server2BrokenGuess ⟨n, d23, r, view, [], []⟩) st₁).map Prod.fst =
      (PMF.uniformOfFintype
        (ZMod (schnorrDecodableGroups.order d23) × ZMod (schnorrDecodableGroups.order d23))).map
        fun p => (List.range 10).any fun k =>
          decide ((dhpsiBlindWords schnorrDecodableGroups d23 (k + 1)
            [schnorrDecodableGroups.encode d23 (p.1 • schnorrDecodableGroups.generator d23),
             schnorrDecodableGroups.encode d23 (p.2 • schnorrDecodableGroups.generator d23)]).getD
             [] = view.clientMsg) := by
    simp only [server2BrokenGuess, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
    rw [runWith_dhpsiROOracle_two_fresh schnorrDecodableGroups d23 hlt hx hy]
    rw [← Probability.PMF.uniformOfFintype_prod
      (α := ZMod (schnorrDecodableGroups.order d23))
      (β := ZMod (schnorrDecodableGroups.order d23))]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, List.map_cons,
      List.map_nil]
  rw [hrun, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ZMod.card]
  rw [← Finset.sum_filter (p := fun
    b : ZMod (schnorrDecodableGroups.order d23) × ZMod (schnorrDecodableGroups.order d23) =>
      true = (List.range 10).any fun k =>
        decide ((dhpsiBlindWords schnorrDecodableGroups d23 (k + 1)
          [schnorrDecodableGroups.encode d23 (b.1 • schnorrDecodableGroups.generator d23),
           schnorrDecodableGroups.encode d23 (b.2 • schnorrDecodableGroups.generator d23)]).getD
           [] = view.clientMsg))]
  rw [Finset.sum_const, nsmul_eq_mul]
  have h121 : (↑(schnorrDecodableGroups.order d23 * schnorrDecodableGroups.order d23) : ENNReal) =
      121 := by
    rw [order_d23]; norm_num
  rw [h121, div_eq_mul_inv]
  gcongr
  have hle := Nat.cast_le (α := ENNReal).mpr (card_pair_matching_le view.clientMsg)
  have h40 : ((40 : ℕ) : ENNReal) = 40 := by norm_num
  rw [h40] at hle
  simpa only [eq_comm (a := true)] using hle

/-- Finite set of `r` suffixes present in simulator cache `st₁`. -/
private def cacheSuffixes (st₁ : List ((Unit × List Bool) × List Bool)) : Finset (List Bool) :=
  (st₁.filterMap fun e => e.1.2.tail?).toFinset

/-- Uncached lookup guarantee from `r ∉ cacheSuffixes st₁`. -/
private theorem lookup_eq_none_of_notMem_cacheSuffixes
    (st₁ : List ((Unit × List Bool) × List Bool)) (b : Bool) {r : List Bool}
    (hr : r ∉ cacheSuffixes st₁) : st₁.lookup ((), b :: r) = none := by
  induction st₁ with
  | nil => rfl
  | cons entry rest ih =>
    have hrest : r ∉ cacheSuffixes rest := fun hm => by
      apply hr
      rcases List.mem_filterMap.mp (List.mem_toFinset.mp hm) with ⟨e, he, htail⟩
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨e, List.mem_cons_of_mem _ he, htail⟩)
    rw [List.lookup_cons]
    cases hbeq : (((), b :: r) == entry.1)
    · exact ih hrest
    · exfalso
      apply hr
      have heq : ((), b :: r) = entry.1 := eq_of_beq hbeq
      refine List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨entry, List.mem_cons_self, ?_⟩)
      simp [← heq]

/-- Fixed-`st₁` union bound over uniform `r ← uniformList (n + 1)`. -/
private theorem uniformList_guess_le (n : ℕ) (view : DHPSIServerView2)
    (st₁ : List ((Unit × List Bool) × List Bool)) {Q : ℕ} (hlen : st₁.length ≤ Q) :
    ((BitString.uniformList (n + 1)).bind fun r =>
      (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
        (server2BrokenGuess ⟨n, d23, r, view, [], []⟩) st₁).map Prod.fst) true ≤
      (Q : ENNReal) * ((1 : ENNReal) / 2 ^ (n + 1)) + (40 : ENNReal) / 121 := by
  rw [PMF.bind_apply]
  have hpt : ∀ r : List Bool, BitString.uniformList (n + 1) r *
      ((ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
        (server2BrokenGuess ⟨n, d23, r, view, [], []⟩) st₁).map Prod.fst) true ≤
      (if r ∈ cacheSuffixes st₁ then BitString.uniformList (n + 1) r else 0) +
        BitString.uniformList (n + 1) r * ((40 : ENNReal) / 121) := by
    intro r
    by_cases hr : r ∈ cacheSuffixes st₁
    · simp only [hr, ↓reduceIte]
      exact le_add_right (mul_le_of_le_one_right (by positivity) (PMF.coe_le_one _ _))
    · have hx := lookup_eq_none_of_notMem_cacheSuffixes st₁ false hr
      have hy := lookup_eq_none_of_notMem_cacheSuffixes st₁ true hr
      simp only [hr, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_left (succProbability_guess_fresh_le n view hx hy)
        (by positivity)
  calc ∑' r, BitString.uniformList (n + 1) r * _
      ≤ ∑' r, ((if r ∈ cacheSuffixes st₁ then BitString.uniformList (n + 1) r else 0) +
          BitString.uniformList (n + 1) r * ((40 : ENNReal) / 121)) := tsum_le_tsum hpt
    _ = (∑' r, if r ∈ cacheSuffixes st₁ then BitString.uniformList (n + 1) r else 0) +
          ∑' r, BitString.uniformList (n + 1) r * ((40 : ENNReal) / 121) :=
        Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
    _ = (∑ r ∈ cacheSuffixes st₁, BitString.uniformList (n + 1) r) + (40 : ENNReal) / 121 := by
        rw [tsum_eq_sum (s := cacheSuffixes st₁) fun r hr => by simp [hr],
          Finset.sum_ite_mem, Finset.inter_self, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ (∑ _ ∈ cacheSuffixes st₁, ((1 : ENNReal) / 2 ^ (n + 1))) + (40 : ENNReal) / 121 :=
        add_le_add (Finset.sum_le_sum fun r _ => BitString.uniformList_apply_le (n + 1) r) le_rfl
    _ ≤ (Q : ENNReal) * ((1 : ENNReal) / 2 ^ (n + 1)) + (40 : ENNReal) / 121 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans hlen)

/-- Ideal-game acceptance probability against `server2BrokenEnv` is bounded by query budget over
`2 ^ (n + 1)` plus `40 / 121`. -/
private theorem succProbability_ideal_server2Broken_le
    {S : DHPSIServerSimInput2 schnorrDecodableGroups.Desc →
      FunctionOracleComp Unit DHPSIServerView2}
    {c d : ℕ} (hqb : ∀ n, (S ⟨n, d23, [], 2⟩).IsQueryBounded
      (c * ((encDHPSIServerSimInput2 schnorrDecodableGroups.encDesc
        ⟨n, d23, [], 2⟩).length + 1) ^ d)) (n : ℕ) :
    Game.succProbability
      (dhpsiServer2IdealGame schnorrDecodableGroups (fun _ => PMF.pure d23) S
        server2BrokenEnv n) ≤
      ((c * ((encDHPSIServerSimInput2 schnorrDecodableGroups.encDesc
        ⟨n, d23, [], 2⟩).length + 1) ^ d : ℕ) : ℝ≥0) / 2 ^ (n + 1) + (40 : ℝ≥0) / 121 := by
  let Q := c * ((encDHPSIServerSimInput2 schnorrDecodableGroups.encDesc
    ⟨n, d23, [], 2⟩).length + 1) ^ d
  have hid_eq : dhpsiServer2IdealGame schnorrDecodableGroups (fun _ => PMF.pure d23)
      S server2BrokenEnv n =
      (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
        (S ⟨n, d23, [], 2⟩) []).bind fun p =>
          (BitString.uniformList (n + 1)).bind fun r =>
            (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
              (server2BrokenGuess ⟨n, d23, r, p.1, [], []⟩) p.2).map Prod.fst := by
    simp only [dhpsiServer2IdealGame, PMF.pure_bind, server2BrokenEnv, server2BrokenChoose,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      BitString.eval_sampleList, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [dhpsiCanonWords_false_true]
    simp [dhpsiCanonWords, dhpsiCanonInter]
  rw [Game.succProbability, hid_eq, PMF.bind_apply]
  have htsum : ∑' p, (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
      (S ⟨n, d23, [], 2⟩) []) p *
      ((BitString.uniformList (n + 1)).bind fun r =>
        (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
          (server2BrokenGuess ⟨n, d23, r, p.1, [], []⟩) p.2).map Prod.fst) true ≤
      (Q : ENNReal) * ((1 : ENNReal) / 2 ^ (n + 1)) + (40 : ENNReal) / 121 := by
    calc ∑' p, (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
          (S ⟨n, d23, [], 2⟩) []) p *
          ((BitString.uniformList (n + 1)).bind fun r =>
            (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
              (server2BrokenGuess ⟨n, d23, r, p.1, [], []⟩) p.2).map Prod.fst) true
        ≤ ∑' p, (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
            (S ⟨n, d23, [], 2⟩) []) p *
            ((Q : ENNReal) * ((1 : ENNReal) / 2 ^ (n + 1)) + (40 : ENNReal) / 121) :=
          tsum_le_tsum fun p => by
            by_cases hp : p ∈ (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
                (S ⟨n, d23, [], 2⟩) []).support
            · have hlen : p.2.length ≤ Q := by
                simpa only [List.length_nil, zero_add] using
                  (Cslib.RandomOracle.memoize_cache_bounds_prob _ (S ⟨n, d23, [], 2⟩)
                    (fun _ => 0) Q 0 (hqb n)
                    (OracleComp.QueriesSatisfy.of_forall (by rintro (_ | _) <;> simp) _)
                    [] p.2 p.1 hp).1
              exact mul_le_mul_of_nonneg_left (uniformList_guess_le n p.1 p.2 hlen) (by positivity)
            · have hz : (ProbOracleComp.runWith (dhpsiROOracle schnorrDecodableGroups d23)
                  (S ⟨n, d23, [], 2⟩) []) p = 0 :=
                not_ne_iff.mp hp
              simp [hz]
      _ = (Q : ENNReal) * ((1 : ENNReal) / 2 ^ (n + 1)) + (40 : ENNReal) / 121 := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have haTop : (Q : ENNReal) * ((1 : ENNReal) / 2 ^ (n + 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have hbTop : (40 : ENNReal) / 121 ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hnn := ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨haTop, hbTop⟩) htsum
  rw [ENNReal.toNNReal_add haTop hbTop, ENNReal.toNNReal_mul, ENNReal.toNNReal_div,
    ENNReal.toNNReal_div, ENNReal.toNNReal_pow, ENNReal.toNNReal_one] at hnn
  have hq : (Q : ENNReal).toNNReal = Q := by simp
  have h2 : (2 : ENNReal).toNNReal = 2 := rfl
  have h40 : (40 : ENNReal).toNNReal = 40 := rfl
  have h121 : (121 : ENNReal).toNNReal = 121 := rfl
  rw [hq, h2, h40, h121] at hnn
  dsimp only [Q] at hnn
  simpa [div_eq_mul_inv] using hnn

/-- Unconditional non-vacuity: `DHPSIServer2Secure` fails on fixed `d23` against `server2BrokenEnv`.
-/
theorem not_dhpsiServer2Secure_const_d23 :
    ¬ DHPSIServer2Secure schnorrDecodableGroups (fun _ => PMF.pure d23) := by
  rintro ⟨S, hS, hadv⟩
  obtain ⟨c, d, hqb⟩ := hS.query_bounds
  let Q (n : ℕ) : ℕ :=
    c * ((encDHPSIServerSimInput2 schnorrDecodableGroups.encDesc ⟨n, d23, [], 2⟩).length + 1) ^ d
  have hlen : PolynomiallyBounded fun n =>
      (encDHPSIServerSimInput2 schnorrDecodableGroups.encDesc ⟨n, d23, [], 2⟩).length := by
    have hcomp : ComputableInPolyTime (fun n : ℕ =>
        (⟨n, d23, [], 2⟩ : DHPSIServerSimInput2 schnorrDecodableGroups.Desc))
        encUnary (encDHPSIServerSimInput2 schnorrDecodableGroups.encDesc) := by fun_prop
    obtain ⟨c₀, k₀, hle₀⟩ := hcomp.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨c₀, k₀, fun n => by simpa using hle₀ n⟩
  have hQpoly : PolynomiallyBounded Q := by dsimp only [Q]; fun_prop
  have hneg := hadv server2BrokenEnv server2BrokenEnv_isPPT
  have hloss : Negligible fun n => (Q n : ℝ≥0) / 2 ^ (n + 1) :=
    negligible_of_le hQpoly.negligible_div_two_pow fun n => by
      gcongr
      · norm_num
      · exact Nat.le_succ n
  have hsum := hneg.add hloss
  have hc : (81 : ℝ≥0) / 121 ≠ 0 := by norm_num
  refine not_negligible_const hc (negligible_of_le hsum fun n => ?_)
  have hreal := succProbability_real_server2Broken n
  have hi := succProbability_ideal_server2Broken_le (fun m => (hqb ⟨m, d23, [], 2⟩).1) n
  have hdiff : ((dhpsiServer2RealGame schnorrDecodableGroups (fun _ => PMF.pure d23)
      server2BrokenEnv n).succProbability : ℝ) -
      (dhpsiServer2IdealGame schnorrDecodableGroups (fun _ => PMF.pure d23)
        S server2BrokenEnv n).succProbability ≤
      ((dhpsiServer2RealGame schnorrDecodableGroups (fun _ => PMF.pure d23)
        server2BrokenEnv n).advantage
        (dhpsiServer2IdealGame schnorrDecodableGroups (fun _ => PMF.pure d23)
          S server2BrokenEnv n) : ℝ) := by
    rw [Game.coe_advantage]
    exact le_abs_self _
  rw [hreal, NNReal.coe_one] at hdiff
  rw [← NNReal.coe_le_coe]
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat]
  have hiR : ((dhpsiServer2IdealGame schnorrDecodableGroups (fun _ => PMF.pure d23)
      S server2BrokenEnv n).succProbability : ℝ) ≤
      ((Q n : ℝ) / 2 ^ (n + 1)) + 40 / 121 := by
    simpa [Q] using NNReal.coe_le_coe.mpr hi
  linarith

end CslibFrontierTests.Crypto.DHPSISecurity
