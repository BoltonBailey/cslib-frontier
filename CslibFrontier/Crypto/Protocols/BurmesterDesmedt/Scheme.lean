/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Protocols.BurmesterDesmedt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Burmester–Desmedt Two-Round Group Key Agreement: Word-Level Operations and Transcripts

Bridges the algebraic core in `CslibFrontier/Crypto/Protocols/BurmesterDesmedt.lean` to
`PrimeOrderGroupFamily` and `DecodablePrimeOrderGroupFamily`: defines cyclic list rotations
(`bdRotateLeft1`, `bdRotateRight1`), word-level round-1 shares (`bdWordRound1`), round-2 broadcasts
(`bdWordRound2`), group key computation (`bdWordGroupKey`), per-party key derivation
(`bdWordDeriveKey`), PPT single-session transcript samplers (`bdWordRealRun`, `bdWordIdealRun`),
and both typed (`BDPassiveInput`, `BDPassiveDistinguisher`) and word-level (`BDWordInput`,
`BDWordDistinguisher`) passive distinguisher interfaces.

## Main definitions

* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound1`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound2`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordGroupKey`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey`: word-level Burmester-Desmedt
  protocol operations (with `bdWordDeriveKey` returning `Option (List Bool)` after upfront length,
  index, and canonical subgroup-membership validation).
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRealRun`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordIdealRun`: uniform strict-PPT real and ideal
  single-session transcript-key generators using `sampleExp`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.BDPassiveInput`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDPassiveDistinguisher`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDWordInput`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDWordDistinguisher`: typed and word-level passive
  distinguisher interfaces.

## Main results

* `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordRound1`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordRound2`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordGroupKey`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordDeriveKey`:
  polynomial-time certificates for the word-level algorithms.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_eq_none_iff`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_isElem_of_eq_some`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_encode`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_honest_eq_bdWordGroupKey`:
  rejection, canonical output validity, exact algebraic decoding on valid shares, and honest
  completeness of `bdWordDeriveKey` bridged directly to `deriveKey_honest_eq_groupKey`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.isPPTOn_bdWordRealRun`: uniform strict-PPT certificate
  for the real transcript-key sampler.

## References

* M. Burmester and Y. Desmedt, *A Secure and Efficient Conference Key Distribution System*,
  EUROCRYPT 1994, LNCS 950, pp. 275–286 (protocol specification).
* J. Katz and M. Yung, *Scalable Protocols for Authenticated Group Key Exchange*,
  CRYPTO 2003, LNCS 2729, pp. 110–125 / *J. Cryptology* 20(1):85–113, 2007 (standard-model
  DDH security analysis of Burmester–Desmedt).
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

/-- Encoded round-2 broadcast `r • (zNext - zPrev)`. -/
private def bdWordRound2Share (F : PrimeOrderGroupFamily) (d : F.Desc) (rVal : ℕ)
    (zPrevW zNextW : List Bool) : List Bool :=
  F.smul (d, rVal, F.wordSub d zNextW zPrevW)

/-- Encoded list of round-2 broadcasts from party exponent list `rs` and round-1 shares `zs`. -/
def bdWordRound2 (F : PrimeOrderGroupFamily) (d : F.Desc) (rs : List ℕ)
    (zs : List (List Bool)) : List (List Bool) :=
  (rs.zip ((bdRotateRight1 zs).zip (bdRotateLeft1 zs))).map fun p =>
    let (rVal, (zPrevW, zNextW)) := p
    bdWordRound2Share F d rVal zPrevW zNextW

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

/-- `bdWordRound2` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordRound2 (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rs : α → List ℕ}
    {zs : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hrs : ComputableInPolyTime rs enc (encList encNat))
    (hzs : ComputableInPolyTime zs enc (encList encBits)) :
    ComputableInPolyTime (fun a => bdWordRound2 F (d a) (rs a) (zs a)) enc (encList encBits) := by
  realize_ppt [bdWordRound2, bdWordRound2Share]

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

theorem bdWordRound2_ofFn (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (a : Fin m → ℕ) :
    let rs := List.ofFn a
    let r : ZMod m → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdWordRound2 F d rs (bdWordRound1 F d rs) =
      List.ofFn fun i : Fin m =>
        F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)) := by
  intro rs r
  refine List.ext_getElem (by simp [bdWordRound2, bdWordRound1, rs]) fun i _ hi => ?_
  have him : i < m := by simpa using hi
  have hsucc : ((i : ZMod m) + 1).val = (i + 1) % m := by
    rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
  have hpred : ((i : ZMod m) - 1).val = (i + m - 1) % m := by
    rw [← ZMod.natCast_add_sub_one_mod_eq_sub m i, ZMod.val_natCast, Nat.mod_mod]
  simp only [bdWordRound2, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  rw [bdRotateRight1_getElem (xs := bdWordRound1 F d rs) i (by simp [bdWordRound1, rs, him]),
    bdRotateLeft1_getElem (xs := bdWordRound1 F d rs) i (by simp [bdWordRound1, rs, him])]
  simp only [bdWordRound1, List.getElem_map, List.getElem_ofFn, bdWordRound1Share,
    bdWordRound2Share, F.smul_encode, F.wordSub_encode, round1Pub, round2OfPub, List.length_map,
    List.length_ofFn, rs, r, hsucc, hpred, ZMod.val_natCast, Nat.mod_eq_of_lt him]

theorem bdWordRound2_encode (F : PrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) :
    let rs := List.ofFn fun i : Fin m => (r (i : ZMod m)).val
    let zs := bdWordRound1 F d rs
    bdWordRound2 F d rs zs =
      List.ofFn fun i : Fin m =>
        F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [bdWordRound2, bdWordRound1, bdRotateLeft1, bdRotateRight1]
  · have : NeZero m := ⟨hm.ne'⟩
    simpa only [ZMod.natCast_zmod_val] using
      bdWordRound2_ofFn F (m := m) d fun i => (r (i : ZMod m)).val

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

/-- Word-level per-party key derivation for party `i` from local secret scalar `rVal` and word
lists `zs`, `xs`, returning `some kW` only after validating `0 < zs.length`,
`xs.length = zs.length`, `i < zs.length`, and canonical subgroup membership `F.isElem (d, ·)` on
every round-1 share in `zs` and round-2 broadcast in `xs`. Returns `none` on any malformed share,
length mismatch, or out-of-range party index; computed in polynomial time and bridged directly to
`deriveKey`. -/
def bdWordDeriveKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (rVal i : ℕ)
    (zs xs : List (List Bool)) : Option (List Bool) :=
  let m := zs.length
  if decide (0 < m) && (xs.length == m) && decide (i < m) &&
      zs.all (fun z => F.isElem (d, z)) && xs.all (fun x => F.isElem (d, x)) then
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
  have hzsAll : ComputableInPolyTime (fun a => (zs a).all fun z => F.isElem (d a, z))
      enc encBool :=
    ComputableInPolyTime.allWith hisElem hd hzs
  have hxsAll : ComputableInPolyTime (fun a => (xs a).all fun x => F.isElem (d a, x))
      enc encBool :=
    ComputableInPolyTime.allWith hisElem hd hxs
  have hguard : ComputableInPolyTime
      (fun a => decide (0 < (zs a).length) && ((xs a).length == (zs a).length) &&
        decide (i a < (zs a).length) &&
        (zs a).all (fun z => F.isElem (d a, z)) && (xs a).all (fun x => F.isElem (d a, x)))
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

/-- `bdWordDeriveKey` rejects with `none` iff the session is empty, `zs` and `xs` have different
lengths, `i` is out of range, or any word in `zs` or `xs` fails `F.isElem`. -/
theorem bdWordDeriveKey_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (rVal i : ℕ) (zs xs : List (List Bool)) :
    bdWordDeriveKey F d rVal i zs xs = none ↔
      ¬ (0 < zs.length ∧ xs.length = zs.length ∧ i < zs.length ∧
        (∀ z ∈ zs, F.isElem (d, z) = true) ∧ (∀ x ∈ xs, F.isElem (d, x) = true)) := by
  simp only [bdWordDeriveKey, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true, and_assoc]

/-- Whenever `bdWordDeriveKey` returns `some kW`, `kW` is a canonical group-element encoding. -/
theorem bdWordDeriveKey_isElem_of_eq_some (F : DecodablePrimeOrderGroupFamily) {d : F.Desc}
    {rVal i : ℕ} {zs xs : List (List Bool)} {kW : List Bool}
    (h : bdWordDeriveKey F d rVal i zs xs = some kW) :
    F.isElem (d, kW) = true := by
  dsimp only [bdWordDeriveKey] at h
  split_ifs at h with hcond
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcond
  rcases hcond with ⟨⟨⟨⟨hm, _⟩, _⟩, hzs⟩, _⟩
  have hidx : (i + 1) % zs.length < zs.length := Nat.mod_lt _ hm
  have hzNext : zs.getD ((i + 1) % zs.length) [] = zs[(i + 1) % zs.length]'hidx := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  obtain ⟨g, _, hg⟩ := F.exists_decode_eq_some_of_isElem (hzs _ (List.getElem_mem hidx))
  refine bdWordGatedAdd_isElem F ?_
  rw [hzNext, ← hg, F.smul_encode, F.smul_encode]
  exact F.isElem_encode d _

/-- Exact algebraic decoding on any valid canonical shares: when `zs` and `xs` encode group-element
vectors `z, X : ZMod m → F.Carrier d`, `bdWordDeriveKey` accepts every party `i : Fin m` and
returns `some (F.encode d (deriveKey r z X i))` without skipping any term. -/
theorem bdWordDeriveKey_encode (F : DecodablePrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) (z X : ZMod m → F.Carrier d) (i : Fin m) :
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
  have hguard : (decide (0 < zs.length) && (xs.length == zs.length) && decide (i.val < zs.length) &&
      zs.all (fun w => F.isElem (d, w)) && xs.all (fun w => F.isElem (d, w))) = true := by
    simp [zs, xs, i.pos, i.isLt]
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

/-- Completeness bridge: for any `m ≥ 1`, any `r : ZMod m → ZMod (F.order d)`, honest word lists
`zs = bdWordRound1` and `xs = bdWordRound2`, and every party `i : Fin m`, `bdWordDeriveKey`
returns `some` of the exact encoding of `groupKey (F.generator d) r` (matching
`bdWordGroupKey`). -/
theorem bdWordDeriveKey_honest_eq_bdWordGroupKey (F : DecodablePrimeOrderGroupFamily)
    {m : ℕ} [NeZero m] (d : F.Desc) (r : ZMod m → ZMod (F.order d)) (i : Fin m) :
    let rs := List.ofFn fun j : Fin m => (r (j : ZMod m)).val
    let zs := bdWordRound1 F.toPrimeOrderGroupFamily d rs
    let xs := bdWordRound2 F.toPrimeOrderGroupFamily d rs zs
    bdWordDeriveKey F d (r (i : ZMod m)).val i.val zs xs =
      some (bdWordGroupKey F.toPrimeOrderGroupFamily d rs) := by
  intro rs zs xs
  rw [show zs = _ from bdWordRound1_encode F.toPrimeOrderGroupFamily d r,
    show xs = _ from bdWordRound2_encode F.toPrimeOrderGroupFamily d r,
    bdWordDeriveKey_encode, deriveKey_honest_eq_groupKey, bdWordGroupKey_encode]

end DecodableBridge

/-! ### Uniform strict-PPT word-level transcript generators and distinguishers -/

section SamplersAndInputs

/-- Sample `m` approximate random exponents via `F.sampleExp n d`. -/
@[expose] noncomputable def bdWordSampleExps (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List ℕ) :=
  OracleComp.replicate m (F.sampleExp n d)

/-- Word-level real transcript-and-key sampler `(round1Words, round2Words, groupKeyWord)`. -/
@[expose] noncomputable def bdWordRealRun (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List (List Bool) × List (List Bool) × List Bool) := do
  let rs ← bdWordSampleExps F m n d
  let zs := bdWordRound1 F d rs
  let xs := bdWordRound2 F d rs zs
  let kW := bdWordGroupKey F d rs
  return (zs, xs, kW)

/-- Word-level ideal transcript-and-key sampler replacing the group key by an independent
approximately uniform element `kExp • g`. -/
@[expose] noncomputable def bdWordIdealRun (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List (List Bool) × List (List Bool) × List Bool) := do
  let rs ← bdWordSampleExps F m n d
  let kExp ← F.sampleExp n d
  let zs := bdWordRound1 F d rs
  let xs := bdWordRound2 F d rs zs
  let kW := bdWordRound1Share F d kExp
  return (zs, xs, kW)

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
  IsPPTOn.replicate (F.isPPTOn_sampleExp hn hd) hm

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
