/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Protocols.BurmesterDesmedt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Burmester-Desmedt Two-Round Group Key Agreement: Word-Level Operations and Transcripts

Bridges the algebraic core in `CslibFrontier/Crypto/Protocols/BurmesterDesmedt.lean` to
`PrimeOrderGroupFamily` and `DecodablePrimeOrderGroupFamily`: defines cyclic list rotations
(`bdRotateLeft1`, `bdRotateRight1`), word-level round-1 shares (`bdWordRound1`), honest round-2
broadcasts from exponents (`bdWordRound2OfExps`), validated round-2 broadcasts (`bdWordRound2`),
group key computation (`bdWordGroupKey`), per-party key derivation (`bdWordDeriveKey`), PPT
single-session transcript samplers (`bdWordRealRun`, `bdWordIdealRun`), and both typed
(`BDPassiveInput`, `BDPassiveDistinguisher`) and word-level (`BDWordInput`,
`BDWordDistinguisher`) passive distinguisher interfaces.

## Main definitions

* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound1`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound2OfExps`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordGroupKey`: word-level Burmester-Desmedt
  protocol operations over any `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound2`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey`: validated word-level round-2 and
  per-party key derivation over a `DecodablePrimeOrderGroupFamily`, returning `Option` after
  enforcing `2 ≤ m`, `m % F.order d ≠ 0`, nonzero secret exponents, length matching, party-index
  bounds, canonical non-identity subgroup membership on every round-1 share, and canonical
  subgroup membership on every round-2 broadcast.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordSampleExps`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRealRun`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordIdealRun`: uniform strict-PPT real and ideal
  single-session transcript-key generators sampling nonzero party exponents via
  `sampleNonzeroExp`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.BDPassiveInput`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDPassiveDistinguisher`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDWordInput`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDWordDistinguisher`: typed and word-level passive
  distinguisher interfaces.

## Main results

* `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordRound1`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordRound2OfExps`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordRound2`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordGroupKey`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordDeriveKey`:
  polynomial-time certificates for the word-level algorithms.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound2_eq_none_iff`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound2_isElem_of_eq_some`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound2_encode`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound2_honest_eq_some`:
  rejection, canonical output validity, exact algebraic decoding, and honest alignment for
  `bdWordRound2`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_eq_none_iff`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_isElem_of_eq_some`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_encode`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_honest_eq_bdWordGroupKey`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.of_mem_support_bdWordSampleExps`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_mem_support_bdWordSampleExps`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.of_mem_support_bdWordRealRun`:
  rejection, canonical output validity, exact algebraic decoding on valid shares, and honest
  full-support completeness of `bdWordRound2` and `bdWordDeriveKey` bridged directly to
  `deriveKey_honest_eq_groupKey`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.isPPTOn_bdWordRealRun`: uniform strict-PPT certificate
  for the real transcript-key sampler.

## References

* M. Burmester and Y. Desmedt, *A Secure and Efficient Conference Key Distribution System*,
  EUROCRYPT 1994, LNCS 950, pp. 275-286 (protocol specification).
* J. Katz and M. Yung, *Scalable Protocols for Authenticated Group Key Exchange*,
  CRYPTO 2003, LNCS 2729, pp. 110-125 / *J. Cryptology* 20(1):85-113, 2007 (standard-model
  DDH security analysis of Burmester-Desmedt).
-/

public section

namespace Cslib.Crypto.Protocols.BurmesterDesmedt

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Cyclic rotations -/

/-- Cyclic left rotation by one position on lists. -/
@[expose] def bdRotateLeft1 {α : Type} (xs : List α) : List α :=
  match xs with
  | [] => []
  | hd :: tl => tl ++ [hd]

/-- Cyclic right rotation by one position on lists. -/
@[expose] def bdRotateRight1 {α : Type} : List α → List α
  | [] => []
  | hd :: tl => (hd :: tl).getLast (List.cons_ne_nil hd tl) :: (hd :: tl).take tl.length

@[simp] theorem bdRotateLeft1_length {α : Type} (xs : List α) :
    (bdRotateLeft1 xs).length = xs.length := by
  cases xs <;> simp [bdRotateLeft1]

@[simp] theorem bdRotateRight1_length {α : Type} (xs : List α) :
    (bdRotateRight1 xs).length = xs.length := by
  cases xs <;> simp [bdRotateRight1, List.length_take]

theorem bdRotateLeft1_getElem {α : Type} {xs : List α} (i : ℕ) (hi : i < xs.length) :
    (bdRotateLeft1 xs)[i]'(by simpa [bdRotateLeft1_length] using hi) =
      xs[(i + 1) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  cases xs with
  | nil => simp at hi
  | cons hd tl =>
    simp only [bdRotateLeft1, List.length_cons, List.getElem_append] at hi ⊢
    split_ifs with h
    · simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]
    · simp [show i = tl.length by omega]

theorem bdRotateRight1_getElem {α : Type} {xs : List α}
    (i : ℕ) (hi : i < xs.length) :
    (bdRotateRight1 xs)[i]'(by simpa [bdRotateRight1_length] using hi) =
      xs[(i + xs.length - 1) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  cases xs with
  | nil => simp at hi
  | cons hd tl =>
    cases i with
    | zero => simp [bdRotateRight1, List.getLast_eq_getElem]
    | succ j =>
      simp only [bdRotateRight1, List.length_cons, List.getElem_cons_succ,
        List.getElem_take] at hi ⊢
      congr 1
      rw [show j + 1 + (tl.length + 1) - 1 = j + (tl.length + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

private theorem bdRotateLeft1_eq_ite {α : Type} (fallback : α) (xs : List α) :
    bdRotateLeft1 xs = if xs.length == 0 then [] else xs.tail ++ [xs.getD 0 fallback] := by
  cases xs <;> simp [bdRotateLeft1]

private theorem bdRotateRight1_eq_ite {α : Type} (fallback : α) (xs : List α) :
    bdRotateRight1 xs =
      if xs.length == 0 then []
      else xs.getD (xs.length - 1) fallback :: xs.take (xs.length - 1) := by
  cases xs <;> simp [bdRotateRight1, List.getD_eq_getElem?_getD, List.getLast_eq_getElem]

private theorem computableInPolyTime_bdRotate_of_eq {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {xs : γ → List α} {rot : List α → List α}
    (hnil : rot [] = [])
    (hnonempty : ∀ _ : Nonempty α,
      ComputableInPolyTime (fun x => rot (xs x)) encIn (encList encA)) :
    ComputableInPolyTime (fun x => rot (xs x)) encIn (encList encA) :=
  (isEmpty_or_nonempty α).elim (fun hα =>
    (funext fun x => (xs x).casesOn hnil fun a _ => hα.elim a : (fun x => rot (xs x)) = fun _ => [])
      ▸ ComputableInPolyTime.const []) hnonempty

/-- `bdRotateLeft1` is computable in polynomial time for any element encoding. -/
@[fun_prop] theorem computableInPolyTime_bdRotateLeft1 {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {xs : γ → List α}
    (hxs : ComputableInPolyTime xs encIn (encList encA)) :
    ComputableInPolyTime (fun x => bdRotateLeft1 (xs x)) encIn (encList encA) :=
  computableInPolyTime_bdRotate_of_eq rfl fun ⟨fallback⟩ => by
    simp_rw [bdRotateLeft1_eq_ite fallback]
    realize_ppt

/-- `bdRotateRight1` is computable in polynomial time for any element encoding. -/
@[fun_prop] theorem computableInPolyTime_bdRotateRight1 {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {xs : γ → List α}
    (hxs : ComputableInPolyTime xs encIn (encList encA)) :
    ComputableInPolyTime (fun x => bdRotateRight1 (xs x)) encIn (encList encA) :=
  computableInPolyTime_bdRotate_of_eq rfl fun ⟨fallback⟩ => by
    simp_rw [bdRotateRight1_eq_ite fallback]
    realize_ppt

/-! ### Word-level round 1, round 2, and group key -/

section ProtocolWords

/-- Encoded round-1 public share `r • g` for scalar `r : ℕ`. -/
@[expose] def bdWordRound1Share (F : PrimeOrderGroupFamily) (d : F.Desc) (rVal : ℕ) :
    List Bool :=
  F.smul (d, rVal, F.encode d (F.generator d))

/-- Encoded list of round-1 shares from party exponent list `rs`. -/
@[expose] def bdWordRound1 (F : PrimeOrderGroupFamily) (d : F.Desc) (rs : List ℕ) :
    List (List Bool) :=
  rs.map (bdWordRound1Share F d)

/-- Honest word-level round-2 broadcasts computed directly from party secret exponents `rs`,
deriving `zs := bdWordRound1 F d rs` internally so the round-1 and exponent lists always align. -/
def bdWordRound2OfExps (F : PrimeOrderGroupFamily) (d : F.Desc) (rs : List ℕ) :
    List (List Bool) :=
  let zs := bdWordRound1 F d rs
  (rs.zip ((bdRotateRight1 zs).zip (bdRotateLeft1 zs))).map fun p =>
    let (rVal, (zPrevW, zNextW)) := p
    F.smul (d, rVal, F.wordSub d zNextW zPrevW)

/-- Encoded target group key `(∑ k, r_k * r_{k+1}) • g` computed from exponent list `rs`. -/
@[expose] def bdWordGroupKey (F : PrimeOrderGroupFamily) (d : F.Desc) (rs : List ℕ) :
    List Bool :=
  F.smul (d, PrimeOrderGroupFamily.dotProductNat (F.order d) rs (bdRotateLeft1 rs),
    F.encode d (F.generator d))

/-- `bdWordRound1` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordRound1 (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hrs : ComputableInPolyTime rs enc (encList encNat)) :
    ComputableInPolyTime (fun a => bdWordRound1 F (d a) (rs a)) enc (encList encBits) := by
  realize_ppt [bdWordRound1, bdWordRound1Share]

/-- `bdWordRound2OfExps` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordRound2OfExps (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hrs : ComputableInPolyTime rs enc (encList encNat)) :
    ComputableInPolyTime (fun a => bdWordRound2OfExps F (d a) (rs a)) enc (encList encBits) := by
  realize_ppt [bdWordRound2OfExps]

/-- `bdWordGroupKey` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordGroupKey (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hrs : ComputableInPolyTime rs enc (encList encNat)) :
    ComputableInPolyTime (fun a => bdWordGroupKey F (d a) (rs a)) enc encBits := by
  realize_ppt [bdWordGroupKey]

end ProtocolWords

/-! ### Bridging word-level round 1, round 2, and group key to `BurmesterDesmedt.lean` -/

section WordBridge

theorem bdWordRound1_ofFn (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (a : Fin m → ℕ) :
    let r : ZMod m → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdWordRound1 F d (List.ofFn a) =
      List.ofFn fun i : Fin m => F.encode d (round1Pub (F.generator d) r (i : ZMod m)) := by
  intro r
  refine List.ext_getElem (by simp [bdWordRound1]) fun i _ hi => ?_
  simp only [bdWordRound1, List.getElem_map, List.getElem_ofFn, bdWordRound1Share,
    F.smul_encode, round1Pub, r, ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using hi)]

theorem bdWordRound1_encode (F : PrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) :
    bdWordRound1 F d (List.ofFn fun i : Fin m => (r (i : ZMod m)).val) =
      List.ofFn fun i : Fin m => F.encode d (round1Pub (F.generator d) r (i : ZMod m)) := by
  refine List.ext_getElem (by simp [bdWordRound1]) fun i hi _ => ?_
  simp only [bdWordRound1, List.getElem_map, List.getElem_ofFn, bdWordRound1Share,
    F.smul_encode, ZMod.natCast_zmod_val, round1Pub]

/-- Honest round-2 broadcasts computed from a `Fin m`-indexed exponent vector match `round2OfPub`
applied to `round1Pub`. -/
theorem bdWordRound2OfExps_ofFn (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (a : Fin m → ℕ) :
    let r : ZMod m → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdWordRound2OfExps F d (List.ofFn a) =
      List.ofFn fun i : Fin m =>
        F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)) := by
  intro r
  refine List.ext_getElem (by simp [bdWordRound2OfExps, bdWordRound1]) fun i _ hi => ?_
  have him : i < m := by simpa using hi
  have hsucc : ((i : ZMod m) + 1).val = (i + 1) % m := by
    rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
  have hpred : ((i : ZMod m) - 1).val = (i + m - 1) % m := by
    rw [← ZMod.natCast_add_sub_one_mod_eq_sub m i, ZMod.val_natCast, Nat.mod_mod]
  simp only [bdWordRound2OfExps, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  rw [bdRotateRight1_getElem (xs := bdWordRound1 F d (List.ofFn a)) i
      (by simp [bdWordRound1, him]),
    bdRotateLeft1_getElem (xs := bdWordRound1 F d (List.ofFn a)) i
      (by simp [bdWordRound1, him])]
  simp only [bdWordRound1, List.getElem_map, List.getElem_ofFn, bdWordRound1Share,
    F.smul_encode, F.wordSub_encode, round1Pub, round2OfPub, List.length_map,
    List.length_ofFn, r, hsucc, hpred, ZMod.val_natCast, Nat.mod_eq_of_lt him]

/-- Honest round-2 broadcasts computed from canonical `ZMod (F.order d)` exponents match
`round2OfPub` applied to `round1Pub`. -/
theorem bdWordRound2OfExps_encode (F : PrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) :
    let rs := List.ofFn fun i : Fin m => (r (i : ZMod m)).val
    bdWordRound2OfExps F d rs =
      List.ofFn fun i : Fin m =>
        F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [bdWordRound2OfExps, bdWordRound1, bdRotateLeft1, bdRotateRight1]
  · have : NeZero m := ⟨hm.ne'⟩
    simpa only [ZMod.natCast_zmod_val] using
      bdWordRound2OfExps_ofFn F (m := m) d fun i => (r (i : ZMod m)).val

theorem bdWordGroupKey_ofFn (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (a : Fin m → ℕ) :
    let r : ZMod m → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdWordGroupKey F d (List.ofFn a) = F.encode d (groupKey (F.generator d) r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  intro r
  rw [bdWordGroupKey, F.smul_encode, PrimeOrderGroupFamily.dotProductNat_cast, groupKey]
  congr 2
  let g : Fin k.succ → ZMod (F.order d) := fun i : ZMod k.succ => r i * r (i + 1)
  refine (?_ : _ = ∑ i : Fin k.succ, g i).trans
    (Fintype.sum_equiv (Equiv.refl (Fin k.succ) : Fin k.succ ≃ ZMod k.succ) g _ fun _ => rfl)
  refine (congrArg List.sum ?_).trans (List.sum_ofFn ..)
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  have him : i < k.succ := by simpa using hi
  simp only [List.getElem_map, List.getElem_zip,
    bdRotateLeft1_getElem (xs := List.ofFn a) i (by simp [him]), List.length_ofFn,
    List.getElem_ofFn]
  dsimp only [g, r]
  congr 3
  refine Fin.ext ?_
  rw [Fin.val_mk, Fin.val_mk, ← ZMod.natCast_zmod_val (n := k.succ) ⟨i, him⟩,
    ← Nat.cast_one (R := ZMod k.succ), ← Nat.cast_add, ZMod.val_natCast]
  rfl

theorem bdWordGroupKey_encode (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) :
    let rs := List.ofFn fun i : Fin m => (r (i : ZMod m)).val
    bdWordGroupKey F d rs = F.encode d (groupKey (F.generator d) r) := by
  simpa only [ZMod.natCast_zmod_val] using
    bdWordGroupKey_ofFn F d (fun i : Fin m => (r (i : ZMod m)).val)

end WordBridge

/-! ### Decodable validation and per-party key derivation -/

section DecodableBridge

/-- Gated addition over a `DecodablePrimeOrderGroupFamily`: returns `F.add (d, acc, w)` when both
`acc` and `w` are canonical element encodings, otherwise leaves `acc` unchanged. -/
private def bdWordGatedAdd (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (acc w : List Bool) : List Bool :=
  if F.isElem (d, acc) && F.isElem (d, w) then F.add (d, acc, w) else acc

private theorem bdWordGatedAdd_isElem (F : DecodablePrimeOrderGroupFamily) {d : F.Desc}
    {acc w : List Bool} (hacc : F.isElem (d, acc) = true) :
    F.isElem (d, bdWordGatedAdd F d acc w) = true := by
  by_cases hw : F.isElem (d, w) = true
  · obtain ⟨x, _, hx⟩ := F.exists_decode_eq_some_of_isElem hacc
    obtain ⟨y, _, hy⟩ := F.exists_decode_eq_some_of_isElem hw
    simp [bdWordGatedAdd, ← hx, ← hy, F.add_encode]
  · simp [bdWordGatedAdd, hacc, hw]

private theorem bdWordGatedAdd_encode (F : DecodablePrimeOrderGroupFamily) {d : F.Desc}
    (x y : F.Carrier d) :
    bdWordGatedAdd F d (F.encode d x) (F.encode d y) = F.encode d (x + y) := by
  simp [bdWordGatedAdd, F.isElem_encode, F.add_encode]

private theorem computableInPolyTime_bdWordGatedAdd (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {acc w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hacc : ComputableInPolyTime acc enc encBits)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => bdWordGatedAdd F (d a) (acc a) (w a)) enc encBits := by
  realize_ppt [bdWordGatedAdd]

/-- Gated word-level sum of a list of encoded group elements. -/
private def bdWordGatedSum (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ws : List (List Bool)) : List Bool :=
  ws.foldl (bdWordGatedAdd F d) (F.encode d 0)

private theorem bdWordGatedSum_encode_ofFn (F : DecodablePrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (f : Fin m → F.Carrier d) :
    bdWordGatedSum F d (List.ofFn fun i => F.encode d (f i)) = F.encode d (∑ i : Fin m, f i) := by
  rw [bdWordGatedSum, show (fun i => F.encode d (f i)) = F.encode d ∘ f from rfl, ← List.map_ofFn,
    List.foldl_map, List.foldl_hom (F.encode d) (g₁ := (· + ·))
      (fun _ _ => bdWordGatedAdd_encode F _ _), ← List.sum_eq_foldl, List.sum_ofFn]

private theorem computableInPolyTime_bdWordGatedSum (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {ws : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hws : ComputableInPolyTime ws enc (encList encBits)) :
    ComputableInPolyTime (fun a => bdWordGatedSum F (d a) (ws a)) enc encBits := by
  refine (?_ : ComputableInPolyTime (fun p : F.Desc × List (List Bool) => bdWordGatedSum F p.1 p.2)
      (encProd F.encDesc (encList encBits)) encBits).comp (hd.prod hws)
  unfold bdWordGatedSum
  obtain ⟨c, k, hbound⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  refine ComputableInPolyTime.foldlWith_inv (by fun_prop) (by fun_prop)
    (PrimeOrderGroupFamily.computableInPolyTime_encode_zero (by fun_prop))
    (computableInPolyTime_bdWordGatedAdd F (enc := encProd (encProd F.encDesc encBits) encBits)
      (by fun_prop) (by fun_prop) (by fun_prop))
    (fun x acc => F.isElem (x.1, acc) = true) (fun x => by simp [F.isElem_encode])
    (fun _ _ _ _ hacc => bdWordGatedAdd_isElem F hacc)
    (PolyBounded.of_forall_le c k
      (u := fun x : F.Desc × List (List Bool) => c * ((F.encDesc x.1).length + 1) ^ k) fun x =>
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (by enc_len) 1) k))
    fun x _ hacc => let ⟨g, _, hg⟩ := F.exists_decode_eq_some_of_isElem hacc; hg ▸ hbound x.1 g

/-- Validated word-level round-2 broadcasts over a `DecodablePrimeOrderGroupFamily`: returns
`some xs` only after validating `2 ≤ zs.length`, `zs.length % F.order d ≠ 0`,
`rs.length = zs.length`, nonzero secret exponents `r % F.order d ≠ 0` for every `r ∈ rs`, and
canonical non-identity subgroup membership `F.isElem (d, z) && (z != F.encode d 0)` on every
round-1 share `z ∈ zs`. Returns `none` on empty or singleton sessions, order-divisible party
counts, length mismatches, zero exponents, or malformed or identity round-1 shares. -/
def bdWordRound2 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (rs : List ℕ)
    (zs : List (List Bool)) : Option (List (List Bool)) :=
  let m := zs.length
  let zeroW := F.encode d 0
  if decide (2 ≤ m) && (m % F.order d != 0) && (rs.length == m) &&
      rs.all (fun r => r % F.order d != 0) &&
      zs.all (fun z => F.isElem (d, z) && (z != zeroW)) then
    some <| (rs.zip ((bdRotateRight1 zs).zip (bdRotateLeft1 zs))).map fun p =>
      let (rVal, (zPrevW, zNextW)) := p
      F.smul (d, rVal, F.wordSub d zNextW zPrevW)
  else
    none

private theorem computableInPolyTime_all_nonIdElem (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {zs : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hzs : ComputableInPolyTime zs enc (encList encBits)) :
    ComputableInPolyTime
      (fun a => (zs a).all fun z => F.isElem (d a, z) && (z != F.encode (d a) 0)) enc encBool := by
  have hpred : ComputableInPolyTime
      (fun p : F.Desc × List Bool => F.isElem (p.1, p.2) && (p.2 != F.encode p.1 0))
      (encProd F.encDesc encBits) encBool := by
    have hisElem : ComputableInPolyTime F.isElem (encProd F.encDesc encBits) encBool :=
      F.computableInPolyTime_isElem
    realize_ppt
  exact ComputableInPolyTime.allWith hpred hd hzs

/-- `bdWordRound2` is computable in polynomial time under `encSilentOption (encList encBits)`. -/
@[fun_prop] theorem computableInPolyTime_bdWordRound2 (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rs : α → List ℕ}
    {zs : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hrs : ComputableInPolyTime rs enc (encList encNat))
    (hzs : ComputableInPolyTime zs enc (encList encBits)) :
    ComputableInPolyTime (fun a => bdWordRound2 F (d a) (rs a) (zs a))
      enc (encSilentOption (encList encBits)) := by
  have hzsAll := computableInPolyTime_all_nonIdElem F hd hzs
  have hrsAll : ComputableInPolyTime (fun a => (rs a).all fun r => r % F.order (d a) != 0)
      enc encBool :=
    ComputableInPolyTime.allWith
      (by realize_ppt : ComputableInPolyTime (fun p : F.Desc × ℕ => p.2 % F.order p.1 != 0)
        (encProd F.encDesc encNat) encBool)
      hd hrs
  have hguard : ComputableInPolyTime
      (fun a => decide (2 ≤ (zs a).length) && ((zs a).length % F.order (d a) != 0) &&
        ((rs a).length == (zs a).length) &&
        (rs a).all (fun r => r % F.order (d a) != 0) &&
        (zs a).all (fun z => F.isElem (d a, z) && (z != F.encode (d a) 0)))
      enc encBool := by
    realize_ppt
  have hbody : ComputableInPolyTime
      (fun a => some <| ((rs a).zip ((bdRotateRight1 (zs a)).zip (bdRotateLeft1 (zs a)))).map
        fun p => F.smul (d a, p.1, F.wordSub (d a) p.2.2 p.2.1))
      enc (encSilentOption (encList encBits)) :=
    (ComputableInPolyTime.optionSome (encList encBits)).comp (by realize_ppt)
  exact hguard.ite hbody (ComputableInPolyTime.const none)

/-- `bdWordRound2` rejects with `none` iff the party count is `< 2` or divisible by `F.order d`,
`rs` and `zs` have different lengths, any secret exponent vanishes modulo `F.order d`, or any
round-1 share fails canonical non-identity subgroup membership. -/
theorem bdWordRound2_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (rs : List ℕ) (zs : List (List Bool)) :
    bdWordRound2 F d rs zs = none ↔
      ¬ (2 ≤ zs.length ∧ zs.length % F.order d ≠ 0 ∧ rs.length = zs.length ∧
        (∀ r ∈ rs, r % F.order d ≠ 0) ∧
        (∀ z ∈ zs, F.isElem (d, z) = true ∧ z ≠ F.encode d 0)) := by
  simp only [bdWordRound2, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.all_eq_true, and_assoc]

/-- Whenever `bdWordRound2` returns `some xs`, `xs` has length `zs.length` and every entry is a
canonical group-element encoding. -/
theorem bdWordRound2_isElem_of_eq_some (F : DecodablePrimeOrderGroupFamily) {d : F.Desc}
    {rs : List ℕ} {zs xs : List (List Bool)}
    (h : bdWordRound2 F d rs zs = some xs) :
    xs.length = zs.length ∧ ∀ x ∈ xs, F.isElem (d, x) = true := by
  dsimp only [bdWordRound2] at h
  split_ifs at h with hcond
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.all_eq_true] at hcond
  rcases hcond with ⟨⟨⟨⟨_, _⟩, hlen⟩, _⟩, hzs⟩
  refine ⟨by simp [hlen], fun x hx => ?_⟩
  rcases List.mem_map.mp hx with ⟨⟨rVal, zPrevW, zNextW⟩, hmem, rfl⟩
  have hzPrev : zPrevW ∈ zs := by
    have h1 := List.of_mem_zip (List.of_mem_zip hmem).2 |>.1
    have hidx := List.mem_iff_getElem.mp h1
    rcases hidx with ⟨i, hi, rfl⟩
    rw [bdRotateRight1_length] at hi
    rw [bdRotateRight1_getElem i hi]
    exact List.getElem_mem _
  have hzNext : zNextW ∈ zs := by
    have h2 := List.of_mem_zip (List.of_mem_zip hmem).2 |>.2
    have hidx := List.mem_iff_getElem.mp h2
    rcases hidx with ⟨i, hi, rfl⟩
    rw [bdRotateLeft1_length] at hi
    rw [bdRotateLeft1_getElem i hi]
    exact List.getElem_mem _
  obtain ⟨gPrev, _, hgp⟩ := F.exists_decode_eq_some_of_isElem (hzs zPrevW hzPrev).1
  obtain ⟨gNext, _, hgn⟩ := F.exists_decode_eq_some_of_isElem (hzs zNextW hzNext).1
  rw [← hgp, ← hgn, F.wordSub_encode, F.smul_encode]
  exact F.isElem_encode d _

/-- Exact algebraic decoding of `bdWordRound2` on any valid nonzero exponent vector `r` and
non-identity round-1 share vector `z`. -/
theorem bdWordRound2_encode (F : DecodablePrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (hm : 2 ≤ m) (hmq : m % F.order d ≠ 0)
    (r : ZMod m → ZMod (F.order d)) (z : ZMod m → F.Carrier d)
    (hr : ∀ j : ZMod m, r j ≠ 0) (hz : ∀ j : ZMod m, z j ≠ 0) :
    let rs := List.ofFn fun j : Fin m => (r (j : ZMod m)).val
    let zs := List.ofFn fun j : Fin m => F.encode d (z (j : ZMod m))
    bdWordRound2 F d rs zs =
      some (List.ofFn fun j : Fin m => F.encode d (round2OfPub r z (j : ZMod m))) := by
  have : NeZero m := ⟨by omega⟩
  intro rs zs
  have hrsAll : ∀ a ∈ rs, a % F.order d ≠ 0 := by
    intro a ha
    rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
    exact fun h => hr _ ((ZMod.val_eq_zero _).mp h)
  have hzsAll : ∀ w ∈ zs, F.isElem (d, w) = true ∧ w ≠ F.encode d 0 := by
    intro w hw
    rcases List.mem_ofFn.mp hw with ⟨j, rfl⟩
    exact ⟨F.isElem_encode d _, fun h => hz _ (F.encode_injective d h)⟩
  have hguard : (decide (2 ≤ zs.length) && (zs.length % F.order d != 0) &&
      (rs.length == zs.length) &&
      rs.all (fun a => a % F.order d != 0) &&
      zs.all (fun w => F.isElem (d, w) && (w != F.encode d 0))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.all_eq_true,
      zs, rs, List.length_ofFn]
    exact ⟨⟨⟨⟨hm, hmq⟩, trivial⟩, hrsAll⟩, hzsAll⟩
  simp only [bdWordRound2, hguard, ↓reduceIte, Option.some.injEq]
  refine List.ext_getElem (by simp [rs, zs]) fun i _ hi => ?_
  have him : i < m := by simpa using hi
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  rw [bdRotateRight1_getElem (xs := zs) i (by simp [zs, him]),
    bdRotateLeft1_getElem (xs := zs) i (by simp [zs, him])]
  simp only [rs, zs, List.length_ofFn, List.getElem_ofFn, F.wordSub_encode, F.smul_encode,
    ZMod.natCast_zmod_val, round2OfPub]
  rw [ZMod.natCast_add_sub_one_mod_eq_sub m i, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

/-- On honest round-1 shares `bdWordRound1 F d rs` with `2 ≤ rs.length`,
`rs.length % F.order d ≠ 0`, and nonzero exponents `rs`, `bdWordRound2` accepts and matches
`bdWordRound2OfExps`. -/
theorem bdWordRound2_honest_eq_some (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {rs : List ℕ} (hm : 2 ≤ rs.length) (hmq : rs.length % F.order d ≠ 0)
    (hr : ∀ r ∈ rs, r % F.order d ≠ 0) :
    bdWordRound2 F d rs (bdWordRound1 F.toPrimeOrderGroupFamily d rs) =
      some (bdWordRound2OfExps F.toPrimeOrderGroupFamily d rs) := by
  have hzsAll : ∀ z ∈ bdWordRound1 F.toPrimeOrderGroupFamily d rs,
      F.isElem (d, z) = true ∧ z ≠ F.encode d 0 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨r, hrmem, rfl⟩
    have hr0 : (r : ZMod (F.order d)) ≠ 0 := by
      intro h0
      exact hr r hrmem (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff r (F.order d)).mp h0))
    rw [bdWordRound1Share, F.smul_encode]
    refine ⟨F.isElem_encode d _, fun h => ?_⟩
    exact smul_ne_zero hr0 (F.generator_ne_zero d) (F.encode_injective d h)
  have hguard : (decide (2 ≤ (bdWordRound1 F.toPrimeOrderGroupFamily d rs).length) &&
      ((bdWordRound1 F.toPrimeOrderGroupFamily d rs).length % F.order d != 0) &&
      (rs.length == (bdWordRound1 F.toPrimeOrderGroupFamily d rs).length) &&
      rs.all (fun a => a % F.order d != 0) &&
      (bdWordRound1 F.toPrimeOrderGroupFamily d rs).all
        (fun w => F.isElem (d, w) && (w != F.encode d 0))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.all_eq_true,
      bdWordRound1, List.length_map]
    exact ⟨⟨⟨⟨hm, hmq⟩, trivial⟩, hr⟩, hzsAll⟩
  simp only [bdWordRound2, bdWordRound2OfExps, hguard, ↓reduceIte]

/-- Word-level per-party key derivation for party `i` from local secret scalar `rVal` and word
lists `zs`, `xs`, returning `some kW` only after validating `2 ≤ zs.length`,
`zs.length % F.order d ≠ 0`, `rVal % F.order d ≠ 0`, `xs.length = zs.length`, `i < zs.length`,
canonical non-identity subgroup membership `F.isElem (d, z) && (z != F.encode d 0)` on every
round-1 share in `zs`, and canonical subgroup membership `F.isElem (d, x)` on every round-2
broadcast in `xs`. Returns `none` on any malformed or identity round-1 share, malformed round-2
share, degenerate session size (`m < 2` or `F.order d ∣ m`), zero secret scalar, length mismatch,
or out-of-range party index; computed in polynomial time and bridged directly to `deriveKey`. -/
def bdWordDeriveKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (rVal i : ℕ)
    (zs xs : List (List Bool)) : Option (List Bool) :=
  let m := zs.length
  let zeroW := F.encode d 0
  if decide (2 ≤ m) && (m % F.order d != 0) && (rVal % F.order d != 0) &&
      (xs.length == m) && decide (i < m) &&
      zs.all (fun z => F.isElem (d, z) && (z != zeroW)) &&
      xs.all (fun x => F.isElem (d, x)) then
    let zNext := zs.getD ((i + 1) % m) []
    let head := F.smul (d, m, F.smul (d, rVal, zNext))
    let xsTail := (xs.drop (i + 1) ++ xs.take i).reverse.zipIdx.map fun p =>
      F.smul (d, p.2 + 1, p.1)
    some (bdWordGatedAdd F d head (bdWordGatedSum F d xsTail))
  else
    none

/-- `bdWordDeriveKey` is computable in polynomial time (`i` in unary, `rVal` in binary). -/
@[fun_prop] theorem computableInPolyTime_bdWordDeriveKey (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {rVal i : α → ℕ} {zs xs : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime rVal enc encNat)
    (hi : ComputableInPolyTime i enc encUnary)
    (hzs : ComputableInPolyTime zs enc (encList encBits))
    (hxs : ComputableInPolyTime xs enc (encList encBits)) :
    ComputableInPolyTime (fun a => bdWordDeriveKey F (d a) (rVal a) (i a) (zs a) (xs a))
      enc (encSilentOption encBits) := by
  have hisElem : ComputableInPolyTime F.isElem (encProd F.encDesc encBits) encBool :=
    F.computableInPolyTime_isElem
  have hzsAll := computableInPolyTime_all_nonIdElem F hd hzs
  have hxsAll : ComputableInPolyTime (fun a => (xs a).all fun x => F.isElem (d a, x))
      enc encBool :=
    ComputableInPolyTime.allWith hisElem hd hxs
  have hguard : ComputableInPolyTime
      (fun a => decide (2 ≤ (zs a).length) && ((zs a).length % F.order (d a) != 0) &&
        (rVal a % F.order (d a) != 0) &&
        ((xs a).length == (zs a).length) && decide (i a < (zs a).length) &&
        (zs a).all (fun z => F.isElem (d a, z) && (z != F.encode (d a) 0)) &&
        (xs a).all (fun x => F.isElem (d a, x)))
      enc encBool := by
    realize_ppt
  have _ := (ComputableInPolyTime.zipIdx encBits).comp (by realize_ppt :
    ComputableInPolyTime (fun a => ((xs a).drop (i a + 1) ++ (xs a).take (i a)).reverse)
      enc (encList encBits))
  have hbody : ComputableInPolyTime
      (fun a => some (bdWordGatedAdd F (d a)
        (F.smul (d a, (zs a).length, F.smul (d a, rVal a,
          (zs a).getD ((i a + 1) % (zs a).length) [])))
        (bdWordGatedSum F (d a)
          (((xs a).drop (i a + 1) ++ (xs a).take (i a)).reverse.zipIdx.map fun p =>
            F.smul (d a, p.2 + 1, p.1)))))
      enc (encSilentOption encBits) :=
    (ComputableInPolyTime.optionSome encBits).comp
      (computableInPolyTime_bdWordGatedAdd F hd (by realize_ppt)
        (computableInPolyTime_bdWordGatedSum F hd (by realize_ppt)))
  exact hguard.ite hbody (ComputableInPolyTime.const none)

/-- `bdWordDeriveKey` rejects with `none` iff the party count is `< 2` or divisible by `F.order d`,
the secret scalar vanishes modulo `F.order d`, `zs` and `xs` have different lengths, `i` is out of
range, any word in `zs` fails canonical non-identity subgroup membership, or any word in `xs` fails
`F.isElem`. -/
theorem bdWordDeriveKey_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (rVal i : ℕ) (zs xs : List (List Bool)) :
    bdWordDeriveKey F d rVal i zs xs = none ↔
      ¬ (2 ≤ zs.length ∧ zs.length % F.order d ≠ 0 ∧ rVal % F.order d ≠ 0 ∧
        xs.length = zs.length ∧ i < zs.length ∧
        (∀ z ∈ zs, F.isElem (d, z) = true ∧ z ≠ F.encode d 0) ∧
        (∀ x ∈ xs, F.isElem (d, x) = true)) := by
  simp only [bdWordDeriveKey, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.all_eq_true, and_assoc]

/-- Whenever `bdWordDeriveKey` returns `some kW`, `kW` is a canonical group-element encoding. -/
theorem bdWordDeriveKey_isElem_of_eq_some (F : DecodablePrimeOrderGroupFamily) {d : F.Desc}
    {rVal i : ℕ} {zs xs : List (List Bool)} {kW : List Bool}
    (h : bdWordDeriveKey F d rVal i zs xs = some kW) :
    F.isElem (d, kW) = true := by
  dsimp only [bdWordDeriveKey] at h
  split_ifs at h with hcond
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    List.all_eq_true] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨hm, _⟩, _⟩, _⟩, _⟩, hzs⟩, _⟩
  have hidx : (i + 1) % zs.length < zs.length := Nat.mod_lt _ (by omega)
  have hzNext : zs.getD ((i + 1) % zs.length) [] = zs[(i + 1) % zs.length]'hidx := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  obtain ⟨g, _, hg⟩ := F.exists_decode_eq_some_of_isElem (hzs _ (List.getElem_mem hidx)).1
  refine bdWordGatedAdd_isElem F ?_
  rw [hzNext, ← hg, F.smul_encode, F.smul_encode]
  exact F.isElem_encode d _

/-- Exact algebraic decoding on any valid canonical shares: when `2 ≤ m`, `m % F.order d ≠ 0`,
party `i` holds a nonzero secret `r i ≠ 0`, `zs` encodes non-identity group elements `z`, and `xs`
encodes group elements `X`, `bdWordDeriveKey` accepts and returns
`some (F.encode d (deriveKey r z X i))` without skipping any term. -/
theorem bdWordDeriveKey_encode (F : DecodablePrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (hm : 2 ≤ m) (hmq : m % F.order d ≠ 0)
    (r : ZMod m → ZMod (F.order d)) (z X : ZMod m → F.Carrier d) (i : Fin m)
    (hr : r (i : ZMod m) ≠ 0) (hz : ∀ j : ZMod m, z j ≠ 0) :
    let zs := List.ofFn fun j : Fin m => F.encode d (z (j : ZMod m))
    let xs := List.ofFn fun j : Fin m => F.encode d (X (j : ZMod m))
    bdWordDeriveKey F d (r (i : ZMod m)).val i.val zs xs =
      some (F.encode d (deriveKey r z X (i : ZMod m))) := by
  intro zs xs
  let f : ℕ → F.Carrier d := fun k => ((k + 1 : ℕ) : ZMod (F.order d)) •
    X ((i : ZMod m) + ((m - 1 - k : ℕ) : ZMod m))
  have hlen : (xs.drop (i.val + 1) ++ xs.take i.val).length = m - 1 := by
    simp [xs]
    omega
  have hdrop : (xs.drop (i.val + 1) ++ xs.take i.val).reverse.zipIdx.map
      (fun p => F.smul (d, p.2 + 1, p.1)) =
      List.ofFn fun k : Fin (m - 1) => F.encode d (f k.val) := by
    refine List.ext_getElem
      (by rw [List.length_map, List.length_zipIdx, List.length_reverse, hlen, List.length_ofFn])
      fun k _ hk => ?_
    have hkm : k < m - 1 := by simpa using hk
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_reverse, hlen,
      List.getElem_append, List.getElem_drop, List.getElem_take, List.length_drop, Nat.zero_add]
    simp only [xs, List.length_ofFn, List.getElem_ofFn, f]
    split_ifs with h <;> rw [F.smul_encode]
    · congr 3
      rw [← Nat.cast_add, show i.val + 1 + (m - 1 - 1 - k) = i.val + (m - 1 - k) by omega]
    · congr 3
      rw [← Nat.cast_add, ← ZMod.natCast_mod, ← Nat.add_mod_right _ m,
        show m - 1 - 1 - k - (m - (i.val + 1)) + m = i.val + (m - 1 - k) by omega, ZMod.natCast_mod]
  have hguard : (decide (2 ≤ zs.length) && (zs.length % F.order d != 0) &&
      ((r (i : ZMod m)).val % F.order d != 0) &&
      (xs.length == zs.length) && decide (i.val < zs.length) &&
      zs.all (fun w => F.isElem (d, w) && (w != F.encode d 0)) &&
      xs.all (fun w => F.isElem (d, w))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.all_eq_true,
      zs, xs, List.length_ofFn, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    refine ⟨⟨⟨⟨⟨⟨hm, hmq⟩, fun h => hr ((ZMod.val_eq_zero _).mp h)⟩, trivial⟩, i.isLt⟩,
      fun w hw => ?_⟩, fun w hw => ?_⟩
    · rcases List.mem_ofFn.mp hw with ⟨j, rfl⟩
      exact ⟨F.isElem_encode d _, fun h => hz _ (F.encode_injective d h)⟩
    · rcases List.mem_ofFn.mp hw with ⟨j, rfl⟩
      exact F.isElem_encode d _
  simp only [bdWordDeriveKey, hguard, ↓reduceIte]
  rw [show zs.length = m by simp [zs], List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [zs, Nat.mod_lt _ i.pos]), Option.getD_some]
  simp only [zs, List.getElem_ofFn, ZMod.natCast_mod, hdrop,
    F.smul_encode, ZMod.natCast_zmod_val, bdWordGatedSum_encode_ofFn, bdWordGatedAdd_encode,
    deriveKey]
  rw [Nat.cast_add, Nat.cast_one]
  congr 3
  rw [Fin.sum_univ_eq_sum_range f, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  simp only [f, show m - 1 - 1 - j + 1 = m - 1 - j by omega,
    show m - 1 - (m - 1 - 1 - j) = j + 1 by omega]

/-- Completeness bridge: for any `2 ≤ m` with `m % F.order d ≠ 0`, any nonzero secret vector
`r : ZMod m → ZMod (F.order d)`, honest word lists `zs = bdWordRound1` and
`xs = bdWordRound2OfExps`, and every party `i : Fin m`, `bdWordDeriveKey` returns `some` of the
exact encoding of `groupKey (F.generator d) r` (matching `bdWordGroupKey`). -/
theorem bdWordDeriveKey_honest_eq_bdWordGroupKey (F : DecodablePrimeOrderGroupFamily)
    {m : ℕ} (d : F.Desc) (hm : 2 ≤ m) (hmq : m % F.order d ≠ 0)
    (r : ZMod m → ZMod (F.order d)) (hr : ∀ j : ZMod m, r j ≠ 0) (i : Fin m) :
    let rs := List.ofFn fun j : Fin m => (r (j : ZMod m)).val
    let zs := bdWordRound1 F.toPrimeOrderGroupFamily d rs
    let xs := bdWordRound2OfExps F.toPrimeOrderGroupFamily d rs
    bdWordDeriveKey F d (r (i : ZMod m)).val i.val zs xs =
      some (bdWordGroupKey F.toPrimeOrderGroupFamily d rs) := by
  have : NeZero m := ⟨by omega⟩
  intro rs zs xs
  rw [show zs = _ from bdWordRound1_encode F.toPrimeOrderGroupFamily d r,
    show xs = _ from bdWordRound2OfExps_encode F.toPrimeOrderGroupFamily d r,
    bdWordDeriveKey_encode F d hm hmq r (round1Pub (F.generator d) r)
      (round2OfPub r (round1Pub (F.generator d) r)) i (hr _)
      (fun j => smul_ne_zero (hr j) (F.generator_ne_zero d)),
    deriveKey_honest_eq_groupKey, bdWordGroupKey_encode]

end DecodableBridge

/-! ### Uniform strict-PPT word-level transcript generators and distinguishers -/

section SamplersAndInputs

/-- Sample `m` approximate random nonzero exponents via `F.sampleNonzeroExp n d`. -/
@[expose] noncomputable def bdWordSampleExps (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List ℕ) :=
  OracleComp.replicate m (F.sampleNonzeroExp n d)

/-- Word-level real transcript-and-key sampler `(round1Words, round2Words, groupKeyWord)`. -/
@[expose] noncomputable def bdWordRealRun (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List (List Bool) × List (List Bool) × List Bool) := do
  let rs ← bdWordSampleExps F m n d
  let zs := bdWordRound1 F d rs
  let xs := bdWordRound2OfExps F d rs
  let kW := bdWordGroupKey F d rs
  return (zs, xs, kW)

/-- Word-level ideal transcript-and-key sampler replacing the group key by an independent
approximately uniform element `kExp • g`. -/
@[expose] noncomputable def bdWordIdealRun (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List (List Bool) × List (List Bool) × List Bool) := do
  let rs ← bdWordSampleExps F m n d
  let kExp ← F.sampleExp n d
  let zs := bdWordRound1 F d rs
  let xs := bdWordRound2OfExps F d rs
  let kW := bdWordRound1Share F d kExp
  return (zs, xs, kW)

/-- Every exponent list in the support of `bdWordSampleExps F m n d` has length `m` and consists
exclusively of canonical nonzero exponents in `{1, ..., F.order d - 1}`. -/
theorem of_mem_support_bdWordSampleExps (F : PrimeOrderGroupFamily) (m n : ℕ) (d : F.Desc)
    {rs : List ℕ} (hrs : rs ∈ (ProbComp.eval (bdWordSampleExps F m n d)).support) :
    rs.length = m ∧ ∀ r ∈ rs, 1 ≤ r ∧ r < F.order d := by
  induction m generalizing rs with
  | zero =>
    supp_cases hrs [bdWordSampleExps, OracleComp.replicate_zero] with rfl
    simp
  | succ m ih =>
    supp_cases hrs [bdWordSampleExps, OracleComp.replicate_succ] with ⟨r, hr, rest, hrest, rfl⟩
    obtain ⟨hlen, hall⟩ := ih hrest
    refine ⟨by simp [hlen], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact F.mem_support_sampleNonzeroExp n d hr
    · exact hall x hmem

/-- Full-support honest completeness for `bdWordSampleExps`: for any `2 ≤ m` with
`m % F.order d ≠ 0` and any exponent list `rs` in the support of `bdWordSampleExps`,
`bdWordRound1` emits canonical non-identity shares, `bdWordRound2` accepts and matches
`bdWordRound2OfExps`, and every party `i : Fin m` derives `some (bdWordGroupKey ...)` via
`bdWordDeriveKey`. -/
theorem bdWordDeriveKey_mem_support_bdWordSampleExps (F : DecodablePrimeOrderGroupFamily)
    {m n : ℕ} (d : F.Desc) (hm : 2 ≤ m) (hmq : m % F.order d ≠ 0) {rs : List ℕ}
    (hrs : rs ∈ (ProbComp.eval (bdWordSampleExps F.toPrimeOrderGroupFamily m n d)).support) :
    let zs := bdWordRound1 F.toPrimeOrderGroupFamily d rs
    let xs := bdWordRound2OfExps F.toPrimeOrderGroupFamily d rs
    (∀ z ∈ zs, F.isElem (d, z) = true ∧ z ≠ F.encode d 0) ∧
    bdWordRound2 F d rs zs = some xs ∧
    ∀ i : Fin m,
      bdWordDeriveKey F d (rs.getD i.val 0) i.val zs xs =
        some (bdWordGroupKey F.toPrimeOrderGroupFamily d rs) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hlen, hall⟩ := of_mem_support_bdWordSampleExps F.toPrimeOrderGroupFamily m n d hrs
  let r : ZMod m → ZMod (F.order d) := fun j => (rs.getD j.val 0 : ZMod (F.order d))
  have hmod : ∀ a ∈ rs, a % F.order d ≠ 0 := fun a ha => by
    obtain ⟨h1, hlt⟩ := hall a ha
    rw [Nat.mod_eq_of_lt hlt]
    omega
  have hrNe : ∀ j : ZMod m, r j ≠ 0 := fun j => by
    have hj : j.val < rs.length := by simpa [hlen] using ZMod.val_lt j
    have hmem : rs.getD j.val 0 ∈ rs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    intro h0
    exact hmod _ hmem (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have hrsEq : (List.ofFn fun j : Fin m => (r (j : ZMod m)).val) = rs := by
    refine List.ext_getElem (by simp [hlen]) fun j hj _ => ?_
    have hjm : j < m := by simpa using hj
    have hjr : j < rs.length := by omega
    have hlt : rs[j] < F.order d := (hall _ (List.getElem_mem hjr)).2
    simp only [List.getElem_ofFn, r, ZMod.val_natCast, Nat.mod_eq_of_lt hjm,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some,
      Nat.mod_eq_of_lt hlt]
  refine ⟨fun z hz => ?_,
    bdWordRound2_honest_eq_some F d (hlen ▸ hm) (hlen ▸ hmq) hmod, fun i => ?_⟩
  · rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
    rw [bdWordRound1Share, F.smul_encode]
    refine ⟨F.isElem_encode d _, fun heq => ?_⟩
    have ha0 : (a : ZMod (F.order d)) ≠ 0 := fun h0 =>
      hmod a ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    exact smul_ne_zero ha0 (F.generator_ne_zero d) (F.encode_injective d heq)
  · have hhon := bdWordDeriveKey_honest_eq_bdWordGroupKey F d hm hmq r hrNe i
    have hiVal : (r (i : ZMod m)).val = rs.getD i.val 0 := by
      have hir : i.val < rs.length := by omega
      have hlt : rs[i.val] < F.order d := (hall _ (List.getElem_mem hir)).2
      simp only [r, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hir, Option.getD_some, Nat.mod_eq_of_lt hlt]
    simpa only [hrsEq, hiVal] using hhon

/-- Full-support completeness for `bdWordRealRun`: every transcript-key tuple `(zs, xs, kW)` in
the support of `bdWordRealRun` has canonical non-identity round-1 shares `zs`, canonical round-2
broadcasts `xs` accepted by `bdWordRound2`, canonical group key `kW`, and derives `some kW` at
every party `i : Fin m` via `bdWordDeriveKey` whenever `2 ≤ m` and `m % F.order d ≠ 0`. -/
theorem of_mem_support_bdWordRealRun (F : DecodablePrimeOrderGroupFamily)
    {m n : ℕ} (d : F.Desc) (hm : 2 ≤ m) (hmq : m % F.order d ≠ 0)
    {zs xs : List (List Bool)} {kW : List Bool}
    (ht : (zs, xs, kW) ∈ (ProbComp.eval (bdWordRealRun F.toPrimeOrderGroupFamily m n d)).support) :
    ∃ rs ∈ (ProbComp.eval (bdWordSampleExps F.toPrimeOrderGroupFamily m n d)).support,
      zs = bdWordRound1 F.toPrimeOrderGroupFamily d rs ∧
      bdWordRound2 F d rs zs = some xs ∧
      kW = bdWordGroupKey F.toPrimeOrderGroupFamily d rs ∧
      (∀ z ∈ zs, F.isElem (d, z) = true ∧ z ≠ F.encode d 0) ∧
      (∀ x ∈ xs, F.isElem (d, x) = true) ∧
      F.isElem (d, kW) = true ∧
      ∀ i : Fin m, bdWordDeriveKey F d (rs.getD i.val 0) i.val zs xs = some kW := by
  supp_cases ht [bdWordRealRun] with ⟨rs, hrs, rfl, rfl, rfl⟩
  obtain ⟨hzs, hr2, hder⟩ := bdWordDeriveKey_mem_support_bdWordSampleExps F d hm hmq hrs
  have hxs := (bdWordRound2_isElem_of_eq_some F hr2).2
  have hk := bdWordDeriveKey_isElem_of_eq_some F (hder ⟨0, by omega⟩)
  exact ⟨rs, hrs, rfl, hr2, rfl, hzs, hxs, hk, hder⟩

/-- Named encoding of `(round1Words, round2Words, candidateKeyWord)` in that order via
right-nested `encProd`: the `encList encBits` framing of `round1Words` (each bitstring element
delimited by `encList`), framed by `encProd`, followed by the `encList encBits` framing of
`round2Words`, framed by `encProd`, followed by the unframed `encBits` word
`candidateKeyWord`. -/
abbrev encBDWordTuple : (List (List Bool) × List (List Bool) × List Bool) ↪ List Bool :=
  encProd (encList encBits) (encProd (encList encBits) encBits)

/-- `bdWordSampleExps` is uniform strict PPT when `m` is unary polynomial-time computable. -/
theorem isPPTOn_bdWordSampleExps (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {d : α → F.Desc}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc (encList encNat) fun a => bdWordSampleExps F (m a) (n a) (d a) :=
  IsPPTOn.replicate (F.isPPTOn_sampleNonzeroExp hn hd) hm

/-- `bdWordRealRun` is uniform strict PPT when `m` is unary polynomial-time computable. -/
theorem isPPTOn_bdWordRealRun (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {d : α → F.Desc}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encBDWordTuple fun a => bdWordRealRun F (m a) (n a) (d a) := by
  have _ := isPPTOn_bdWordSampleExps F hm hn hd
  realize_ppt [bdWordRealRun]

/-- Word-level passive challenge input `(secParam, groupParameters, round1Words, round2Words,
candidateKeyWord)`. -/
structure BDWordInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public group parameters `d`. -/
  groupParameters : F.Desc
  /-- Round-1 public shares as encoded element words. -/
  round1Words : List (List Bool)
  /-- Round-2 broadcasts as encoded element words. -/
  round2Words : List (List Bool)
  /-- Candidate group key (either real or uniform) as an encoded element word. -/
  candidateKeyWord : List Bool

/-- Word-level encoding of `BDWordInput`. -/
enc_structure encBDWordInput (F : PrimeOrderGroupFamily) : BDWordInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  round1Words : (encList encBits),
  round2Words : (encList encBits),
  candidateKeyWord : encBits

/-- A word-level passive Burmester–Desmedt distinguisher. -/
abbrev BDWordDistinguisher (F : PrimeOrderGroupFamily) : Type :=
  ℕ → F.Desc → List (List Bool) → List (List Bool) → List Bool → ProbComp Bool

/-- Uniform strict-PPT efficiency for word-level passive Burmester–Desmedt distinguishers. -/
@[expose] def BDWordDistinguisher.IsPPT {F : PrimeOrderGroupFamily} (A : BDWordDistinguisher F) :
    Prop :=
  IsPPTOn (encBDWordInput F) encBool fun x =>
    A x.secParam x.groupParameters x.round1Words x.round2Words x.candidateKeyWord

/-- Composing a PPT word-level distinguisher with computed arguments stays uniform strict PPT. -/
theorem BDWordDistinguisher.IsPPT.comp {F : PrimeOrderGroupFamily} {A : BDWordDistinguisher F}
    (hA : A.IsPPT) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {zs xs : α → List (List Bool)} {kW : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hzs : ComputableInPolyTime zs enc (encList encBits))
    (hxs : ComputableInPolyTime xs enc (encList encBits))
    (hk : ComputableInPolyTime kW enc encBits) :
    IsPPTOn enc encBool fun a => A (n a) (d a) (zs a) (xs a) (kW a) :=
  IsPPTOn.preprocess hA (encBDWordInput_mk_polyTime F hn hd hzs hxs hk)

/-- Typed passive challenge input containing decoded `F.Carrier d` group elements. -/
structure BDPassiveInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public group parameters `d`. -/
  groupParameters : F.Desc
  /-- Round-1 public shares. -/
  round1Shares : List (F.Carrier groupParameters)
  /-- Round-2 broadcasts. -/
  round2Shares : List (F.Carrier groupParameters)
  /-- Candidate group key. -/
  candidateKey : F.Carrier groupParameters

/-- Encoding of `BDPassiveInput` via `F.encode`. -/
enc_structure encBDPassiveInput (F : PrimeOrderGroupFamily) : BDPassiveInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  round1Shares : (encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩) using
    ((encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩).injective),
  round2Shares : (encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩) using
    ((encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩).injective),
  candidateKey : (F.encode groupParameters) using (F.encode_injective groupParameters)

/-- A typed passive Burmester–Desmedt distinguisher over `F.Carrier d`. -/
abbrev BDPassiveDistinguisher (F : PrimeOrderGroupFamily) : Type :=
  ℕ → (d : F.Desc) → List (F.Carrier d) → List (F.Carrier d) → F.Carrier d → ProbComp Bool

/-- Uniform strict-PPT efficiency for typed passive Burmester–Desmedt distinguishers. -/
@[expose] def BDPassiveDistinguisher.IsPPT {F : PrimeOrderGroupFamily}
    (A : BDPassiveDistinguisher F) : Prop :=
  IsPPTOn (encBDPassiveInput F) encBool fun x =>
    A x.secParam x.groupParameters x.round1Shares x.round2Shares x.candidateKey

end SamplersAndInputs

end Cslib.Crypto.Protocols.BurmesterDesmedt
