/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Protocol
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import CslibFrontier.Foundations.Data.BitString.WordCount
import Mathlib.Tactic.Ring

/-!
# Bit-string codecs and uniform fiber counting for the decoupled `IP[2]` protocol

Defines polynomial-bounded bit-length formulas (`coinLen`, `msg1Len`, `msg2Len`) and total
bit-string serialization/deserialization codecs between structured protocol coins/messages
(`Coins`, `Msg1`, `Msg2`) and raw `List Bool` words, together with the exact uniform fiber-counting
lemma `card_filter_unpackCoins` for zero-padded random tapes.

All definitions and theorems in this module are original formalizations.

## Main definitions

* `Cslib.Complexity.PrivateCoinCollapse.coinLen`, `optWidth`, `msg1Len`, `msg2Len`:
  bit-lengths of serialized coins, optional active records, `Msg1`, and `Msg2`.
* `Cslib.Complexity.PrivateCoinCollapse.unpackCoins`, `packCoinsList`: bit-level coin codecs.
* `Cslib.Complexity.PrivateCoinCollapse.serializeMsg1`, `deserializeMsg1`,
  `serializeMsg2`, `deserializeMsg2`: transcript message codecs.

## Main results

* `Cslib.Complexity.PrivateCoinCollapse.card_coins_eq_two_pow`:
  `Fintype.card (Coins q m P) = 2 ^ coinLen q m P`.
* `Cslib.Complexity.PrivateCoinCollapse.card_filter_unpackCoins`: exact uniform fiber scaling on
  padded coin tapes `BitString ρ`.
* `Cslib.Complexity.PrivateCoinCollapse.deserializeMsg1_serializeMsg1`,
  `Cslib.Complexity.PrivateCoinCollapse.deserializeMsg2_serializeMsg2`: left-inverse laws on
  padded transcripts.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString

/-! ### List/Fin helpers -/

private lemma clog_two_succ_pos_pow {v B : ℕ} (hv : v ≤ B) : v < 2 ^ Nat.clog 2 (B + 1) :=
  lt_of_le_of_lt hv (lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.le_pow_clog Nat.one_lt_two _))

/-- Most-significant-first `w`-bit encoding of `v : ℕ`. -/
@[expose] def binPadEncode (w v : ℕ) : List Bool := (lowBits w v).reverse

@[simp] lemma length_binPadEncode (w v : ℕ) : (binPadEncode w v).length = w := by
  simp [binPadEncode]

lemma binaryValue_binPadEncode {w v : ℕ} (hv : v < 2 ^ w) :
    binaryValue (binPadEncode w v) = v := by
  dsimp [binPadEncode]
  rw [← binaryWord_reverse_eq_lowBits hv, List.reverse_reverse, binaryValue_binaryWord]

private lemma length_flatMap_const_fin {n w : ℕ} (f : Fin n → List Bool)
    (hf : ∀ i, (f i).length = w) :
    ((List.range n).flatMap fun k => if hk : k < n then f ⟨k, hk⟩ else []).length = n * w := by
  have hc : ∀ k ∈ List.range n, (if hk : k < n then f ⟨k, hk⟩ else []).length = w := by
    intro k hk; simp [List.mem_range.mp hk, hf]
  simp [List.length_flatMap, List.map_congr_left hc, List.map_const']

lemma card_filter_fin_eq_countP_range (n : ℕ) (p : Fin n → Bool) :
    #(Finset.univ.filter fun k : Fin n => p k = true) =
      (List.range n).countP fun k => if hk : k < n then p ⟨k, hk⟩ else false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.card_filter, Fin.sum_univ_castSucc, List.range_succ, List.countP_append,
      List.countP_singleton]
    have hih := ih fun k => p k.castSucc
    rw [Finset.card_filter] at hih
    have heq : ((List.range n).countP fun k =>
        if hk : k < n then p (Fin.castSucc ⟨k, hk⟩) else false) =
        ((List.range n).countP fun k => if hk : k < n + 1 then p ⟨k, hk⟩ else false) := by
      refine List.countP_congr fun k hk => ?_
      have hkn := List.mem_range.mp hk
      have hk1 : k < n + 1 := Nat.lt_succ_of_lt hkn
      simp only [hkn, hk1, ↓reduceDIte]; rfl
    rw [← heq, ← hih]
    cases hlast : p (Fin.last n)
    · simp only [Fin.last] at hlast
      simp [hlast]
    · simp only [Fin.last] at hlast
      simp [hlast]

lemma foldl_range_add_eq_sum_fin_of (n : ℕ) (f : ℕ → ℕ) (g : Fin n → ℕ)
    (h : ∀ k (hk : k < n), f k = g ⟨k, hk⟩) :
    (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k : Fin n, g k := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Fin.sum_univ_castSucc, h n (Nat.lt_succ_self n)]
    have hih := ih f (fun k => g k.castSucc) fun k hk => by
      simpa [Fin.castSucc] using h k (Nat.lt_succ_of_lt hk)
    rw [hih]; rfl

private lemma lt_mul_of_fin {na q : ℕ} (a : Fin na) (i : Fin q) : a.val * q + i.val < na * q := by
  have := Nat.mul_le_mul_right q (by omega : a.val + 1 ≤ na)
  rw [Nat.add_mul, Nat.one_mul] at this; omega

private lemma div_lt_of_fin_mul {na q : ℕ} (a : Fin na) (i : Fin q) :
    (a.val * q + i.val) / q < na :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q na]; exact lt_mul_of_fin a i)

private lemma fun_div_mod_add_fin {na q : ℕ} {α : Type*} (hq : 0 < q)
    (f : Fin na → Fin q → α) (a : Fin na) (i : Fin q)
    (hd : (a.val * q + i.val) / q < na := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt i.isLt, Nat.add_zero]; exact a.isLt) :
    f ⟨(a.val * q + i.val) / q, hd⟩ ⟨(a.val * q + i.val) % q, Nat.mod_lt _ hq⟩ = f a i := by
  have hdiv : (a.val * q + i.val) / q = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have hmod : (a.val * q + i.val) % q = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

lemma ofFn_ofList_prefix_pad (L B : ℕ) (w : List Bool) (hw : w.length = L) (hLB : L ≤ B) :
    ∃ pad : List Bool, List.ofFn (BitString.ofList B w) = w ++ pad := by
  refine ⟨List.replicate (B - L) false, ?_⟩
  rw [BitString.ofFn_ofList_eq_take]
  refine List.ext_getElem (by simp [hw, hLB]) fun i hi _ => ?_
  by_cases hiL : i < L
  · simp [List.getElem_take, List.getElem_append_left, hw, hiL]
  · rw [List.getElem_take, List.getElem_append_right (by omega),
      List.getElem_append_right (by omega)]
    simp

/-! ### Coins bit-length and packing/unpacking codecs -/

/-- Exact packed bit-length of `Coins q m P`. -/
@[expose] def coinLen (q m P : ℕ) : ℕ :=
  paramNpi q P * (paramKi q P + m) + paramKj q +
    paramNA q * (m + q * (paramWH q m + paramWu q m)) +
    paramNB q * (paramKi q P + m + paramWH q m)

/-- Unpack histogram sample `k`'s query index coin bits. -/
@[expose] def unpackPiIdx (q m P : ℕ) (w : List Bool) (k : ℕ) : BitString (paramKi q P) :=
  BitString.ofList (paramKi q P) ((listRow (paramKi q P + m) k w).take (paramKi q P))

/-- Unpack histogram sample `k`'s random coin bits. -/
@[expose] def unpackPiRand (q m P : ℕ) (w : List Bool) (k : ℕ) : BitString m :=
  BitString.ofList m ((listRow (paramKi q P + m) k w).drop (paramKi q P))

/-- Unpack the band-offset coin bits `jCoin`. -/
@[expose] def unpackJCoin (q m P : ℕ) (w : List Bool) : BitString (paramKj q) :=
  BitString.ofList (paramKj q) ((w.drop (paramNpi q P * (paramKi q P + m))).take (paramKj q))

/-- Unpack the Batch A tail slice from packed coin tape `w`. -/
@[expose] def unpackABase (q m P : ℕ) (w : List Bool) : List Bool :=
  w.drop (paramNpi q P * (paramKi q P + m) + paramKj q)

/-- Unpack Batch A trial `a`'s bit block. -/
@[expose] def unpackARow (q m P : ℕ) (w : List Bool) (a : ℕ) : List Bool :=
  listRow (m + q * (paramWH q m + paramWu q m)) a (unpackABase q m P w)

/-- Unpack Batch A trial `a`'s randomness `r^(a)`. -/
@[expose] def unpackARand (q m P : ℕ) (w : List Bool) (a : ℕ) : BitString m :=
  BitString.ofList m ((unpackARow q m P w a).take m)

/-- Unpack Batch A trial `a`, coordinate `i`'s hash seed bits. -/
@[expose] def unpackAH (q m P : ℕ) (w : List Bool) (a i : ℕ) : BitString (paramWH q m) :=
  BitString.ofList (paramWH q m)
    ((listRow (paramWH q m + paramWu q m) i ((unpackARow q m P w a).drop m)).take (paramWH q m))

/-- Unpack Batch A trial `a`, coordinate `i`'s hash target bits. -/
@[expose] def unpackAU (q m P : ℕ) (w : List Bool) (a i : ℕ) : BitString (paramWu q m) :=
  BitString.ofList (paramWu q m)
    ((listRow (paramWH q m + paramWu q m) i ((unpackARow q m P w a).drop m)).drop (paramWH q m))

/-- Unpack the Batch B tail slice from packed coin tape `w`. -/
@[expose] def unpackBBase (q m P : ℕ) (w : List Bool) : List Bool :=
  w.drop (paramNpi q P * (paramKi q P + m) + paramKj q +
    paramNA q * (m + q * (paramWH q m + paramWu q m)))

/-- Unpack Batch B trial `b`'s bit block. -/
@[expose] def unpackBRow (q m P : ℕ) (w : List Bool) (b : ℕ) : List Bool :=
  listRow (paramKi q P + m + paramWH q m) b (unpackBBase q m P w)

/-- Unpack Batch B trial `b`'s index coin bits. -/
@[expose] def unpackBIdx (q m P : ℕ) (w : List Bool) (b : ℕ) : BitString (paramKi q P) :=
  BitString.ofList (paramKi q P) ((unpackBRow q m P w b).take (paramKi q P))

/-- Unpack Batch B trial `b`'s randomness `r_b`. -/
@[expose] def unpackBRand (q m P : ℕ) (w : List Bool) (b : ℕ) : BitString m :=
  BitString.ofList m (((unpackBRow q m P w b).drop (paramKi q P)).take m)

/-- Unpack Batch B trial `b`'s hash seed `H_b`. -/
@[expose] def unpackBSeed (q m P : ℕ) (w : List Bool) (b : ℕ) : BitString (paramWH q m) :=
  BitString.ofList (paramWH q m) ((unpackBRow q m P w b).drop (paramKi q P + m))

/-- Decode `Coins q m P` from a raw bit string `w`. -/
@[expose] def unpackCoins (q m P : ℕ) (w : List Bool) : Coins q m P where
  piTrials k := ⟨unpackPiIdx q m P w k.val, unpackPiRand q m P w k.val⟩
  jCoin := unpackJCoin q m P w
  aTrials a :=
    ⟨unpackARand q m P w a.val, fun i => unpackAH q m P w a.val i.val,
      fun i => unpackAU q m P w a.val i.val⟩
  bTrials b :=
    ⟨unpackBIdx q m P w b.val, unpackBRand q m P w b.val, unpackBSeed q m P w b.val⟩

private def packPiTrial {q m P : ℕ} (t : PiTrialCoins q m P) : List Bool :=
  List.ofFn t.idx ++ List.ofFn t.rand

private lemma length_packPiTrial {q m P : ℕ} (t : PiTrialCoins q m P) :
    (packPiTrial t).length = paramKi q P + m := by simp [packPiTrial]

private def packAHU {q m : ℕ} (ac : ATrialCoins q m) (i : Fin q) : List Bool :=
  List.ofFn (ac.hashSeeds i) ++ List.ofFn (ac.hashTargets i)

private lemma length_packAHU {q m : ℕ} (ac : ATrialCoins q m) (i : Fin q) :
    (packAHU ac i).length = paramWH q m + paramWu q m := by simp [packAHU]

private def packATrial {q m : ℕ} (ac : ATrialCoins q m) : List Bool :=
  List.ofFn ac.rand ++ ((List.range q).flatMap fun i =>
    if hi : i < q then packAHU ac ⟨i, hi⟩ else [])

private lemma length_packATrial {q m : ℕ} (ac : ATrialCoins q m) :
    (packATrial ac).length = m + q * (paramWH q m + paramWu q m) := by
  have hlen := length_flatMap_const_fin (fun i => packAHU ac i) (fun i => length_packAHU ac i)
  simp [packATrial, hlen]

private def packBTrial {q m P : ℕ} (bc : BTrialCoins q m P) : List Bool :=
  List.ofFn bc.idx ++ List.ofFn bc.rand ++ List.ofFn bc.hashSeed

private lemma length_packBTrial {q m P : ℕ} (bc : BTrialCoins q m P) :
    (packBTrial bc).length = paramKi q P + m + paramWH q m := by
  simp [packBTrial, Nat.add_assoc]

private def packPiSec (q m P : ℕ) (c : Coins q m P) : List Bool :=
  (List.range (paramNpi q P)).flatMap fun k =>
    if hk : k < paramNpi q P then packPiTrial (c.piTrials ⟨k, hk⟩) else []

private def packASec (q m P : ℕ) (c : Coins q m P) : List Bool :=
  (List.range (paramNA q)).flatMap fun a =>
    if ha : a < paramNA q then packATrial (c.aTrials ⟨a, ha⟩) else []

private def packBSec (q m P : ℕ) (c : Coins q m P) : List Bool :=
  (List.range (paramNB q)).flatMap fun b =>
    if hb : b < paramNB q then packBTrial (c.bTrials ⟨b, hb⟩) else []

private def packCoinsList (q m P : ℕ) (c : Coins q m P) : List Bool :=
  packPiSec q m P c ++ List.ofFn c.jCoin ++ packASec q m P c ++ packBSec q m P c

private lemma length_packPiSec (q m P : ℕ) (c : Coins q m P) :
    (packPiSec q m P c).length = paramNpi q P * (paramKi q P + m) :=
  length_flatMap_const_fin (fun k => packPiTrial (c.piTrials k)) fun _ => length_packPiTrial _

private lemma length_packASec (q m P : ℕ) (c : Coins q m P) :
    (packASec q m P c).length = paramNA q * (m + q * (paramWH q m + paramWu q m)) :=
  length_flatMap_const_fin (fun a => packATrial (c.aTrials a)) fun _ => length_packATrial _

private lemma length_packBSec (q m P : ℕ) (c : Coins q m P) :
    (packBSec q m P c).length = paramNB q * (paramKi q P + m + paramWH q m) :=
  length_flatMap_const_fin (fun b => packBTrial (c.bTrials b)) fun _ => length_packBTrial _

private lemma length_packCoinsList (q m P : ℕ) (c : Coins q m P) :
    (packCoinsList q m P c).length = coinLen q m P := by
  dsimp only [packCoinsList, coinLen]
  rw [List.length_append, List.length_append, List.length_append,
    length_packPiSec, List.length_ofFn, length_packASec, length_packBSec]

private lemma row_packPiSec {q m P : ℕ} (c : Coins q m P) (rest : List Bool)
    (k : Fin (paramNpi q P)) :
    listRow (paramKi q P + m) k.val (packCoinsList q m P c ++ rest) =
      packPiTrial (c.piTrials k) := by
  have hrow := listRow_flatMap_append (width := paramKi q P + m)
    (fun k' => if hk' : k' < paramNpi q P then packPiTrial (c.piTrials ⟨k', hk'⟩) else [])
    (List.range (paramNpi q P)) (fun k' hk' => by simp [List.mem_range.mp hk', length_packPiTrial])
    (List.ofFn c.jCoin ++ packASec q m P c ++ packBSec q m P c ++ rest) k.val (by simp)
  simpa only [packCoinsList, packPiSec, List.append_assoc, List.getElem_range, k.isLt,
    ↓reduceDIte] using hrow

private lemma drop_packCoins_aBase {q m P : ℕ} (c : Coins q m P) (rest : List Bool) :
    unpackABase q m P (packCoinsList q m P c ++ rest) =
      packASec q m P c ++ packBSec q m P c ++ rest := by
  dsimp only [unpackABase, packCoinsList]
  simp only [List.append_assoc]
  rw [← List.drop_drop, List.drop_left' (length_packPiSec q m P c),
    List.drop_left' (List.length_ofFn (f := c.jCoin))]

private lemma drop_packCoins_bBase {q m P : ℕ} (c : Coins q m P) (rest : List Bool) :
    unpackBBase q m P (packCoinsList q m P c ++ rest) = packBSec q m P c ++ rest := by
  dsimp only [unpackBBase, packCoinsList]
  simp only [List.append_assoc]
  rw [← List.drop_drop, ← List.drop_drop, List.drop_left' (length_packPiSec q m P c),
    List.drop_left' (List.length_ofFn (f := c.jCoin)), List.drop_left' (length_packASec q m P c)]

private lemma row_packASec {q m P : ℕ} (c : Coins q m P) (rest : List Bool) (a : Fin (paramNA q)) :
    unpackARow q m P (packCoinsList q m P c ++ rest) a.val = packATrial (c.aTrials a) := by
  dsimp only [unpackARow]; rw [drop_packCoins_aBase, List.append_assoc]
  have hrow := listRow_flatMap_append (width := m + q * (paramWH q m + paramWu q m))
    (fun a' => if ha' : a' < paramNA q then packATrial (c.aTrials ⟨a', ha'⟩) else [])
    (List.range (paramNA q)) (fun a' ha' => by simp [List.mem_range.mp ha', length_packATrial])
    (packBSec q m P c ++ rest) a.val (by simp)
  simpa only [packASec, List.getElem_range, a.isLt, ↓reduceDIte] using hrow

private lemma row_packBSec {q m P : ℕ} (c : Coins q m P) (rest : List Bool) (b : Fin (paramNB q)) :
    unpackBRow q m P (packCoinsList q m P c ++ rest) b.val = packBTrial (c.bTrials b) := by
  dsimp only [unpackBRow]; rw [drop_packCoins_bBase]
  have hrow := listRow_flatMap_append (width := paramKi q P + m + paramWH q m)
    (fun b' => if hb' : b' < paramNB q then packBTrial (c.bTrials ⟨b', hb'⟩) else [])
    (List.range (paramNB q)) (fun b' hb' => by simp [List.mem_range.mp hb', length_packBTrial])
    rest b.val (by simp)
  simpa only [packBSec, List.getElem_range, b.isLt, ↓reduceDIte] using hrow

private lemma unpackCoins_packCoinsList (q m P : ℕ) (c : Coins q m P) (rest : List Bool) :
    unpackCoins q m P (packCoinsList q m P c ++ rest) = c := by
  have hrowAHU (a : Fin (paramNA q)) (i : Fin q) :
      listRow (paramWH q m + paramWu q m) i.val
          ((unpackARow q m P (packCoinsList q m P c ++ rest) a.val).drop m) =
        packAHU (c.aTrials a) i := by
    rw [row_packASec]; dsimp only [packATrial]
    rw [List.drop_left' List.length_ofFn]
    have hrow := listRow_flatMap_append (width := paramWH q m + paramWu q m)
      (fun i' => if hi' : i' < q then packAHU (c.aTrials a) ⟨i', hi'⟩ else [])
      (List.range q) (fun i' hi' => by simp [List.mem_range.mp hi', length_packAHU])
      [] i.val (by simp)
    simpa only [List.append_nil, List.getElem_range, i.isLt, ↓reduceDIte] using hrow
  apply Coins.ext
  · funext k; apply PiTrialCoins.ext
    · simp only [unpackCoins, unpackPiIdx, row_packPiSec, packPiTrial,
        List.take_left' List.length_ofFn, BitString.ofList_ofFn]
    · simp only [unpackCoins, unpackPiRand, row_packPiSec, packPiTrial,
        List.drop_left' List.length_ofFn, BitString.ofList_ofFn]
  · dsimp only [unpackCoins, unpackJCoin, packCoinsList]
    simp only [List.append_assoc]
    rw [List.drop_left' (length_packPiSec q m P c),
      List.take_left' (List.length_ofFn (f := c.jCoin)), BitString.ofList_ofFn]
  · funext a; apply ATrialCoins.ext
    · simp only [unpackCoins, unpackARand, row_packASec, packATrial,
        List.take_left' List.length_ofFn, BitString.ofList_ofFn]
    · funext i; simp only [unpackCoins, unpackAH, hrowAHU, packAHU,
        List.take_left' List.length_ofFn, BitString.ofList_ofFn]
    · funext i; simp only [unpackCoins, unpackAU, hrowAHU, packAHU,
        List.drop_left' List.length_ofFn, BitString.ofList_ofFn]
  · funext b; apply BTrialCoins.ext
    · simp only [unpackCoins, unpackBIdx, row_packBSec, packBTrial, List.append_assoc,
        List.take_left' List.length_ofFn, BitString.ofList_ofFn]
    · simp only [unpackCoins, unpackBRand, row_packBSec, packBTrial, List.append_assoc,
        List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn, BitString.ofList_ofFn]
    · simp only [unpackCoins, unpackBSeed, row_packBSec, packBTrial, List.append_assoc,
        ← List.drop_drop, List.drop_left' List.length_ofFn, BitString.ofList_ofFn]

private lemma card_aTrialCoins (q m : ℕ) :
    Fintype.card (ATrialCoins q m) = 2 ^ (m + q * (paramWH q m + paramWu q m)) := by
  let e : ATrialCoins q m ≃
      BitString m × (Fin q → BitString (paramWH q m)) × (Fin q → BitString (paramWu q m)) :=
    { toFun := fun ac => (ac.rand, ac.hashSeeds, ac.hashTargets)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1; ring

/-- Exact cardinality `2 ^ coinLen q m P` of the structured coin space. -/
lemma card_coins_eq_two_pow (q m P : ℕ) :
    Fintype.card (Coins q m P) = 2 ^ coinLen q m P := by
  let e : Coins q m P ≃
      (Fin (paramNpi q P) → PiTrialCoins q m P) × BitString (paramKj q) ×
        (Fin (paramNA q) → ATrialCoins q m) × (Fin (paramNB q) → BTrialCoins q m P) :=
    { toFun := fun c => (c.piTrials, c.jCoin, c.aTrials, c.bTrials)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, card_piTrialCoins, card_aTrialCoins,
    card_bTrialCoins, ← pow_mul, ← pow_add]
  congr 1; dsimp only [coinLen]; ring

private lemma unpackCoins_append_of_le (q m P : ℕ) {u rest : List Bool}
    (hle : coinLen q m P ≤ u.length) :
    unpackCoins q m P (u ++ rest) = unpackCoins q m P u := by
  have hpi (k : Fin (paramNpi q P)) : (k.val + 1) * (paramKi q P + m) ≤ u.length := by
    have := Nat.mul_le_mul_right (paramKi q P + m) (by omega : k.val + 1 ≤ paramNpi q P)
    dsimp only [coinLen] at hle; omega
  have hj : paramNpi q P * (paramKi q P + m) ≤ u.length := by dsimp only [coinLen] at hle; omega
  have hj2 : paramKj q ≤ (u.drop (paramNpi q P * (paramKi q P + m))).length := by
    rw [List.length_drop]; dsimp only [coinLen] at hle; omega
  have hA1 : paramNpi q P * (paramKi q P + m) + paramKj q ≤ u.length := by
    dsimp only [coinLen] at hle; omega
  have hA2 (a : Fin (paramNA q)) : (a.val + 1) * (m + q * (paramWH q m + paramWu q m)) ≤
      (u.drop (paramNpi q P * (paramKi q P + m) + paramKj q)).length := by
    rw [List.length_drop]
    have := Nat.mul_le_mul_right (m + q * (paramWH q m + paramWu q m))
      (by omega : a.val + 1 ≤ paramNA q)
    dsimp only [coinLen] at hle; omega
  have hB1 : paramNpi q P * (paramKi q P + m) + paramKj q +
      paramNA q * (m + q * (paramWH q m + paramWu q m)) ≤ u.length := by
    dsimp only [coinLen] at hle; omega
  have hB2 (b : Fin (paramNB q)) : (b.val + 1) * (paramKi q P + m + paramWH q m) ≤
      (u.drop (paramNpi q P * (paramKi q P + m) + paramKj q +
        paramNA q * (m + q * (paramWH q m + paramWu q m)))).length := by
    rw [List.length_drop]
    have := Nat.mul_le_mul_right (paramKi q P + m + paramWH q m)
      (by omega : b.val + 1 ≤ paramNB q)
    dsimp only [coinLen] at hle; omega
  have listRow_app {width row : ℕ} {v rest' : List Bool}
      (hle' : (row + 1) * width ≤ v.length) :
      listRow width row (v ++ rest') = listRow width row v := by
    have h1 : row * width ≤ v.length := by rw [Nat.add_mul, Nat.one_mul] at hle'; omega
    have h2 : width ≤ (v.drop (row * width)).length := by
      simp only [List.length_drop]; rw [Nat.add_mul, Nat.one_mul] at hle'; omega
    simp only [listRow, List.drop_append_of_le_length h1, List.append_assoc,
      List.take_append_of_le_length h2]
  apply Coins.ext
  · funext k; apply PiTrialCoins.ext <;>
      simp [unpackCoins, unpackPiIdx, unpackPiRand, listRow_app (hpi k)]
  · simp [unpackCoins, unpackJCoin, List.drop_append_of_le_length hj,
      List.take_append_of_le_length hj2]
  · funext a; apply ATrialCoins.ext
    · simp [unpackCoins, unpackARand, unpackARow, unpackABase, List.drop_append_of_le_length hA1,
        listRow_app (hA2 a)]
    · funext i; simp [unpackCoins, unpackAH, unpackARow, unpackABase,
        List.drop_append_of_le_length hA1, listRow_app (hA2 a)]
    · funext i; simp [unpackCoins, unpackAU, unpackARow, unpackABase,
        List.drop_append_of_le_length hA1, listRow_app (hA2 a)]
  · funext b; apply BTrialCoins.ext <;>
      simp [unpackCoins, unpackBIdx, unpackBRand, unpackBSeed, unpackBRow, unpackBBase,
        List.drop_append_of_le_length hB1, listRow_app (hB2 b)]

private noncomputable def coinsEquiv (q m P : ℕ) : BitString (coinLen q m P) ≃ Coins q m P := by
  have hsurj : Function.Surjective (fun w : BitString (coinLen q m P) =>
      unpackCoins q m P (List.ofFn w)) := by
    intro c
    refine ⟨BitString.ofList (coinLen q m P) (packCoinsList q m P c), ?_⟩
    dsimp only
    rw [BitString.ofFn_ofList (length_packCoinsList q m P c)]
    simpa only [List.append_nil] using unpackCoins_packCoinsList q m P c []
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hsurj, by simp [card_coins_eq_two_pow]⟩)

/-- Uniform fiber scaling on padded coin strings `BitString ρ`. -/
lemma card_filter_unpackCoins {q m P ρ : ℕ} (hρ : coinLen q m P ≤ ρ)
    (pred : Coins q m P → Bool) :
    #{w : BitString ρ | pred (unpackCoins q m P (List.ofFn w)) = true} =
      2 ^ (ρ - coinLen q m P) * #{c : Coins q m P | pred c = true} := by
  let e : BitString ρ ≃ BitString (coinLen q m P) × BitString (ρ - coinLen q m P) :=
    { toFun := fun w => (takeBits hρ w, fun j => w ⟨coinLen q m P + j.val, by omega⟩)
      invFun := fun p i =>
        if hi : i.val < coinLen q m P then p.1 ⟨i.val, hi⟩
        else p.2 ⟨i.val - coinLen q m P, by omega⟩
      left_inv := fun w => funext fun i => by
        dsimp only [takeBits]
        split_ifs with hi
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun p => Prod.ext
        (funext fun x => by dsimp only [takeBits]; simp [x.isLt])
        (funext fun x => by
          dsimp only; split_ifs with hi
          · omega
          · exact congrArg p.2 (Fin.ext (by dsimp only; omega))) }
  let e₂ := Equiv.prodCongr (coinsEquiv q m P) (Equiv.refl (BitString (ρ - coinLen q m P)))
  have heq (w : BitString ρ) :
      unpackCoins q m P (List.ofFn w) = unpackCoins q m P (List.ofFn (e w).1) := by
    have htake : List.ofFn (e w).1 = (List.ofFn w).take (coinLen q m P) := by
      refine List.ext_getElem (by simp [hρ]) fun i _ _ => by simp [e, takeBits]
    have hsplit : List.ofFn w = List.ofFn (e w).1 ++ (List.ofFn w).drop (coinLen q m P) := by
      rw [htake, List.take_append_drop]
    rw [hsplit, unpackCoins_append_of_le q m P (by simp)]
  have hcard : #{w : BitString ρ | pred (unpackCoins q m P (List.ofFn w)) = true} =
      #{p : Coins q m P × BitString (ρ - coinLen q m P) | pred p.1 = true} := by
    refine Finset.card_equiv (e.trans e₂) fun w => ?_
    simp [e₂, coinsEquiv, heq w]
  rw [hcard, show Finset.univ.filter (fun p : Coins q m P × BitString (ρ - coinLen q m P) =>
      pred p.1 = true) =
      (Finset.univ.filter fun c : Coins q m P => pred c = true) ×ˢ Finset.univ from by
    ext ⟨_, _⟩; simp [Finset.mem_product]]
  simp [Finset.card_product, Nat.mul_comm]

/-! ### Message 1 and Message 2 codecs -/

/-- Fixed bit-width of one serialized optional active record. -/
@[expose] def optWidth (q m Ymax Smax : ℕ) : ℕ :=
  1 + Nat.clog 2 (Ymax + 1) + Ymax + Nat.clog 2 (Smax + 1) + paramWH q m + paramWu q m

/-- Exact serialized bit-length of `Msg1`. -/
@[expose] def msg1Len (q m P Ymax Smax : ℕ) : ℕ :=
  P * Nat.clog 2 (paramNpi q P + 1) + Nat.clog 2 (paramR q) +
    (paramNA q * q + paramNB q) * optWidth q m Ymax Smax

/-- Exact serialized bit-length of `Msg2`. -/
@[expose] def msg2Len (q m : ℕ) : ℕ :=
  paramNA q * q + (paramNA q * q + paramNB q) * (Nat.clog 2 q + m)

/-- Encode an optional active `(query, hashSeed, hashTarget)` triple at fixed width `optWidth`. -/
@[expose] def encodeOpt (q m Ymax Smax : ℕ)
    (v : Option ((List Bool × ℕ) × List Bool × List Bool)) : List Bool :=
  let kw := Nat.clog 2 (Ymax + 1); let ks := Nat.clog 2 (Smax + 1)
  match v with
  | none => List.replicate (optWidth q m Ymax Smax) false
  | some ((y, s), Hb, ub) =>
    [true] ++ binPadEncode kw y.length ++ (y ++ List.replicate (Ymax - y.length) false) ++
      binPadEncode ks s ++ (Hb ++ List.replicate (paramWH q m - Hb.length) false) ++
      (ub ++ List.replicate (paramWu q m - ub.length) false)

private lemma length_encodeOpt (q m Ymax Smax : ℕ)
    (v : Option ((List Bool × ℕ) × List Bool × List Bool))
    (h : ∀ y s Hb ub, v = some ((y, s), Hb, ub) →
      y.length ≤ Ymax ∧ Hb.length ≤ paramWH q m ∧ ub.length ≤ paramWu q m) :
    (encodeOpt q m Ymax Smax v).length = optWidth q m Ymax Smax := by
  cases v with
  | none => simp [encodeOpt]
  | some p =>
    rcases p with ⟨⟨y, s⟩, Hb, ub⟩
    obtain ⟨hy, hh, hu⟩ := h y s Hb ub rfl
    simp only [encodeOpt, optWidth, List.length_append, List.length_singleton,
      length_binPadEncode, List.length_replicate]
    omega

private def decodeOpt (spec : InstanceSpec) (Ymax Smax : ℕ)
    (piHat : Fin spec.P → ℕ) (j : Fin (paramR spec.q)) (w : List Bool) :
    Option ((List Bool × ℕ) × List Bool × List Bool) :=
  let kw := Nat.clog 2 (Ymax + 1); let ks := Nat.clog 2 (Smax + 1)
  if !w.headD false then none
  else
    let w1 := w.drop 1
    let ylen := min Ymax (binaryValue (w1.take kw))
    let w2 := w1.drop kw
    let y := (w2.take Ymax).take ylen
    let w3 := w2.drop Ymax
    let s := binaryValue (w3.take ks)
    let w4 := w3.drop ks
    let L := ellNatOfHat spec piHat j (spec.tagOf (y, s))
    let Hb := (w4.take (paramWH spec.q spec.m)).take (L + paramMtot spec.q spec.m - 1)
    let ub := ((w4.drop (paramWH spec.q spec.m)).take (paramWu spec.q spec.m)).take L
    some ((y, s), Hb, ub)

private lemma headD_replicate_false_pos (n : ℕ) (hn : 0 < n) :
    (List.replicate n false).headD false = false := by
  cases n with
  | zero => omega
  | succ n => simp [List.replicate_succ]

private lemma decodeOpt_encodeOpt (spec : InstanceSpec) (Ymax Smax : ℕ)
    (piHat : Fin spec.P → ℕ) (j : Fin (paramR spec.q))
    (v : Option ((List Bool × ℕ) × List Bool × List Bool))
    (h : ∀ y s Hb ub, v = some ((y, s), Hb, ub) →
      y.length ≤ Ymax ∧ s ≤ Smax ∧
      Hb.length = ellNatOfHat spec piHat j (spec.tagOf (y, s)) + paramMtot spec.q spec.m - 1 ∧
      Hb.length ≤ paramWH spec.q spec.m ∧
      ub.length = ellNatOfHat spec piHat j (spec.tagOf (y, s)) ∧
      ub.length ≤ paramWu spec.q spec.m) :
    decodeOpt spec Ymax Smax piHat j (encodeOpt spec.q spec.m Ymax Smax v) = v := by
  cases v with
  | none =>
    dsimp only [encodeOpt, decodeOpt]
    rw [headD_replicate_false_pos (optWidth spec.q spec.m Ymax Smax) (by dsimp [optWidth]; omega)]
    rfl
  | some p =>
    rcases p with ⟨⟨y, s⟩, Hb, ub⟩
    obtain ⟨hy, hs, hHlen, hHle, hulen, hule⟩ := h y s Hb ub rfl
    set kw := Nat.clog 2 (Ymax + 1); set ks := Nat.clog 2 (Smax + 1)
    set yPad := y ++ List.replicate (Ymax - y.length) false
    set hPad := Hb ++ List.replicate (paramWH spec.q spec.m - Hb.length) false
    set uPad := ub ++ List.replicate (paramWu spec.q spec.m - ub.length) false
    have hyP : yPad.length = Ymax := by simp [yPad]; omega
    have hhP : hPad.length = paramWH spec.q spec.m := by simp [hPad]; omega
    have huP : uPad.length = paramWu spec.q spec.m := by simp [uPad]; omega
    dsimp only [encodeOpt, decodeOpt]
    simp only [List.headD_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show List.drop 1 (true :: (binPadEncode (Nat.clog 2 (Ymax + 1)) y.length ++
        (y ++ (List.replicate (Ymax - y.length) false ++ (binPadEncode (Nat.clog 2 (Smax + 1)) s ++
          (Hb ++ (List.replicate (paramWH spec.q spec.m - Hb.length) false ++
            (ub ++ List.replicate (paramWu spec.q spec.m - ub.length) false)))))))) =
      binPadEncode (Nat.clog 2 (Ymax + 1)) y.length ++
        (y ++ (List.replicate (Ymax - y.length) false ++ (binPadEncode (Nat.clog 2 (Smax + 1)) s ++
          (Hb ++ (List.replicate (paramWH spec.q spec.m - Hb.length) false ++
            (ub ++ List.replicate (paramWu spec.q spec.m - ub.length) false)))))) from rfl]
    rw [List.take_left' (length_binPadEncode (Nat.clog 2 (Ymax + 1)) _),
      binaryValue_binPadEncode (clog_two_succ_pos_pow hy), Nat.min_eq_right hy,
      List.drop_left' (length_binPadEncode (Nat.clog 2 (Ymax + 1)) _),
      ← List.append_assoc y _ _, show y ++ List.replicate (Ymax - y.length) false = yPad from rfl,
      List.take_left' hyP, List.take_left' rfl, List.drop_left' hyP,
      List.take_left' (length_binPadEncode (Nat.clog 2 (Smax + 1)) _),
      binaryValue_binPadEncode (clog_two_succ_pos_pow hs),
      List.drop_left' (length_binPadEncode (Nat.clog 2 (Smax + 1)) _),
      ← List.append_assoc Hb _ _,
      show Hb ++ List.replicate (paramWH spec.q spec.m - Hb.length) false = hPad from rfl,
      List.take_left' hhP, List.drop_left' hhP,
      show ub ++ List.replicate (paramWu spec.q spec.m - ub.length) false = uPad from rfl,
      List.take_of_length_le huP.le, ← hHlen, ← hulen]
    simp [hPad, uPad]

/-- Serialize `Msg1` into a fixed-length bit list. -/
@[expose] def serializeMsg1 (spec : InstanceSpec) (Ymax Smax : ℕ)
    (msg : Msg1 spec.q spec.m spec.P) : List Bool :=
  let kpi := Nat.clog 2 (paramNpi spec.q spec.P + 1); let kj := Nat.clog 2 (paramR spec.q)
  ((List.range spec.P).flatMap fun t =>
    if ht : t < spec.P then binPadEncode kpi (msg.piHatNums ⟨t, ht⟩) else []) ++
  binPadEncode kj msg.j.val ++
  ((List.range (paramNA spec.q * spec.q)).flatMap fun idx =>
    if h : idx / spec.q < paramNA spec.q then
      encodeOpt spec.q spec.m Ymax Smax
        (msg.aActive ⟨idx / spec.q, h⟩ ⟨idx % spec.q, Nat.mod_lt _ spec.hq⟩)
    else []) ++
  ((List.range (paramNB spec.q)).flatMap fun b =>
    if hb : b < paramNB spec.q then
      encodeOpt spec.q spec.m Ymax Smax (msg.bActive ⟨b, hb⟩)
    else [])

/-- Deserialize `Msg1` from a transcript prefix. -/
def deserializeMsg1 (spec : InstanceSpec) (Ymax Smax : ℕ) (w : List Bool) :
    Msg1 spec.q spec.m spec.P :=
  let kpi := Nat.clog 2 (paramNpi spec.q spec.P + 1); let kj := Nat.clog 2 (paramR spec.q)
  let ow := optWidth spec.q spec.m Ymax Smax
  let piHatNums : Fin spec.P → ℕ := fun t => binaryValue (listRow kpi t.val w)
  let w1 := w.drop (spec.P * kpi)
  let jVal := binaryValue (w1.take kj)
  let j : Fin (paramR spec.q) :=
    if hj : jVal < paramR spec.q then ⟨jVal, hj⟩ else ⟨0, paramR_pos spec.hq⟩
  let wA := w1.drop kj
  let wB := wA.drop (paramNA spec.q * spec.q * ow)
  { piHatNums := piHatNums
    j := j
    aActive := fun a i =>
      decodeOpt spec Ymax Smax piHatNums j (listRow ow (a.val * spec.q + i.val) wA)
    bActive := fun b =>
      decodeOpt spec Ymax Smax piHatNums j (listRow ow b.val wB) }

private lemma msg1_aActive_bounds (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) (a' : Fin (paramNA spec.q)) (i : Fin spec.q) :
    let msg := msg1OfCoins spec c
    ∀ y s Hb ub, msg.aActive a' i = some ((y, s), Hb, ub) →
      y.length ≤ Ymax ∧ s ≤ Smax ∧
      Hb.length = ellNatOfHat spec msg.piHatNums msg.j (spec.tagOf (y, s)) +
        paramMtot spec.q spec.m - 1 ∧ Hb.length ≤ paramWH spec.q spec.m ∧
      ub.length = ellNatOfHat spec msg.piHatNums msg.j (spec.tagOf (y, s)) ∧
      ub.length ≤ paramWu spec.q spec.m := by
  intro msg y s Hb ub heq
  dsimp only [msg, msg1OfCoins] at heq; split_ifs at heq
  simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨hys, rfl, rfl⟩
  have hq_y := hY i (c.aTrials a').rand; have hq_s := hS i (c.aTrials a').rand
  rw [hys] at hq_y hq_s
  refine ⟨hq_y, hq_s, ?_, ?_, ?_, ?_⟩
  · dsimp only [msg, msg1OfCoins]; simp [List.length_ofFn, hys, ellNat]
  · simpa [hys, ellNat] using ellNat_seed_le_WH spec c.piTrials _ _
  · dsimp only [msg, msg1OfCoins]; simp [List.length_ofFn, hys, ellNat]
  · simpa [hys, ellNat] using ellNat_le_Wu spec c.piTrials _ _

private lemma msg1_bActive_bounds (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) (b : Fin (paramNB spec.q)) :
    let msg := msg1OfCoins spec c
    ∀ y s Hb ub, msg.bActive b = some ((y, s), Hb, ub) →
      y.length ≤ Ymax ∧ s ≤ Smax ∧
      Hb.length = ellNatOfHat spec msg.piHatNums msg.j (spec.tagOf (y, s)) +
        paramMtot spec.q spec.m - 1 ∧ Hb.length ≤ paramWH spec.q spec.m ∧
      ub.length = ellNatOfHat spec msg.piHatNums msg.j (spec.tagOf (y, s)) ∧
      ub.length ≤ paramWu spec.q spec.m := by
  intro msg y s Hb ub heq
  dsimp only [msg, msg1OfCoins] at heq; split_ifs at heq
  simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨hys, rfl, rfl⟩
  have hq_y := hY (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand
  have hq_s := hS (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand
  rw [hys] at hq_y hq_s
  refine ⟨hq_y, hq_s, ?_, ?_, ?_, ?_⟩
  · dsimp only [msg, msg1OfCoins]; simp [List.length_ofFn, hys, ellNat]
  · simpa [hys, ellNat] using ellNat_seed_le_WH spec c.piTrials _ _
  · dsimp only [msg, msg1OfCoins]; simp [List.length_ofFn, hys, ellNat]
  · simpa [hys, ellNat] using ellNat_le_Wu spec c.piTrials _ _

private lemma length_msg1PiSec (spec : InstanceSpec) (msg : Msg1 spec.q spec.m spec.P) :
    ((List.range spec.P).flatMap fun t =>
      if ht : t < spec.P then
        binPadEncode (Nat.clog 2 (paramNpi spec.q spec.P + 1)) (msg.piHatNums ⟨t, ht⟩)
      else []).length = spec.P * Nat.clog 2 (paramNpi spec.q spec.P + 1) :=
  length_flatMap_const_fin
    (fun t => binPadEncode (Nat.clog 2 (paramNpi spec.q spec.P + 1)) (msg.piHatNums t))
    fun _ => length_binPadEncode _ _

private lemma length_msg1ASec (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) :
    let msg := msg1OfCoins spec c
    ((List.range (paramNA spec.q * spec.q)).flatMap fun idx =>
      if h : idx / spec.q < paramNA spec.q then
        encodeOpt spec.q spec.m Ymax Smax
          (msg.aActive ⟨idx / spec.q, h⟩ ⟨idx % spec.q, Nat.mod_lt _ spec.hq⟩)
      else []).length = paramNA spec.q * spec.q * optWidth spec.q spec.m Ymax Smax := by
  have hc : ∀ idx ∈ List.range (paramNA spec.q * spec.q),
      (if h : idx / spec.q < paramNA spec.q then
        encodeOpt spec.q spec.m Ymax Smax ((msg1OfCoins spec c).aActive ⟨idx / spec.q, h⟩
          ⟨idx % spec.q, Nat.mod_lt _ spec.hq⟩) else []).length =
        optWidth spec.q spec.m Ymax Smax := by
    intro idx hidx
    have hd : idx / spec.q < paramNA spec.q :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hidx)
    simp only [hd, ↓reduceDIte]
    exact length_encodeOpt _ _ _ _ _ fun y s Hb ub hp => by
      have hv := msg1_aActive_bounds spec hY hS c ⟨idx / spec.q, hd⟩
        ⟨idx % spec.q, Nat.mod_lt _ spec.hq⟩ y s Hb ub hp
      exact ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2.2⟩
  simp [List.length_flatMap, List.map_congr_left hc, List.map_const']

private lemma length_msg1BSec (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) :
    let msg := msg1OfCoins spec c
    ((List.range (paramNB spec.q)).flatMap fun b =>
      if hb : b < paramNB spec.q then
        encodeOpt spec.q spec.m Ymax Smax (msg.bActive ⟨b, hb⟩)
      else []).length = paramNB spec.q * optWidth spec.q spec.m Ymax Smax := by
  refine length_flatMap_const_fin
    (fun b => encodeOpt spec.q spec.m Ymax Smax ((msg1OfCoins spec c).bActive b))
    fun b => length_encodeOpt _ _ _ _ _ fun y s Hb ub hp => ?_
  have hv := msg1_bActive_bounds spec hY hS c b y s Hb ub hp
  exact ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2.2⟩

/-- Exact length of `serializeMsg1`. -/
lemma length_serializeMsg1 (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) :
    (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c)).length =
      msg1Len spec.q spec.m spec.P Ymax Smax := by
  dsimp only [serializeMsg1, msg1Len]
  rw [List.length_append, List.length_append, List.length_append, length_msg1PiSec,
    length_binPadEncode, length_msg1ASec spec hY hS c, length_msg1BSec spec hY hS c]
  ring

private lemma deserializeMsg1_piHat_j (spec : InstanceSpec) (Ymax Smax : ℕ)
    (c : Coins spec.q spec.m spec.P) (rest : List Bool) :
    let msg := msg1OfCoins spec c
    (deserializeMsg1 spec Ymax Smax (serializeMsg1 spec Ymax Smax msg ++ rest)).piHatNums =
      msg.piHatNums ∧
    (deserializeMsg1 spec Ymax Smax (serializeMsg1 spec Ymax Smax msg ++ rest)).j = msg.j := by
  set msg := msg1OfCoins spec c
  set kpi := Nat.clog 2 (paramNpi spec.q spec.P + 1); set kj := Nat.clog 2 (paramR spec.q)
  constructor
  · funext t; dsimp only [deserializeMsg1, serializeMsg1]; simp only [List.append_assoc]
    rw [listRow_flatMap_append (width := kpi) _ (List.range spec.P)
      (fun t' ht' => by dsimp only [kpi]; simp [List.mem_range.mp ht']) _ t.val (by simp)]
    simp only [List.getElem_range, t.isLt, ↓reduceDIte]
    exact binaryValue_binPadEncode (clog_two_succ_pos_pow (piHatNum_le_Npi spec c.piTrials t))
  · have hval : binaryValue (((serializeMsg1 spec Ymax Smax msg ++ rest).drop (spec.P * kpi)).take
        kj) = msg.j.val := by
      dsimp only [serializeMsg1]; simp only [List.append_assoc]
      rw [List.drop_left' (length_msg1PiSec spec msg), List.take_left' (length_binPadEncode kj _)]
      exact binaryValue_binPadEncode (lt_of_lt_of_le msg.j.isLt (Nat.le_pow_clog Nat.one_lt_two _))
    dsimp only [deserializeMsg1]
    change (if hj : binaryValue (((serializeMsg1 spec Ymax Smax msg ++ rest).drop
        (spec.P * kpi)).take kj) < paramR spec.q then _ else _) = msg.j
    simp only [hval, msg.j.isLt, ↓reduceDIte]
    exact Fin.ext hval

private lemma deserializeMsg1_aActive (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) (rest : List Bool) :
    let msg := msg1OfCoins spec c
    (deserializeMsg1 spec Ymax Smax (serializeMsg1 spec Ymax Smax msg ++ rest)).aActive =
      msg.aActive := by
  set msg := msg1OfCoins spec c
  set kpi := Nat.clog 2 (paramNpi spec.q spec.P + 1); set kj := Nat.clog 2 (paramR spec.q)
  set ow := optWidth spec.q spec.m Ymax Smax
  obtain ⟨hpi_eq, hj_eq⟩ := deserializeMsg1_piHat_j spec Ymax Smax c rest
  have hdropA : ((serializeMsg1 spec Ymax Smax msg ++ rest).drop (spec.P * kpi)).drop kj =
      ((List.range (paramNA spec.q * spec.q)).flatMap fun idx =>
        if h : idx / spec.q < paramNA spec.q then
          encodeOpt spec.q spec.m Ymax Smax
            (msg.aActive ⟨idx / spec.q, h⟩ ⟨idx % spec.q, Nat.mod_lt _ spec.hq⟩) else []) ++
      (((List.range (paramNB spec.q)).flatMap fun b =>
        if hb : b < paramNB spec.q then
          encodeOpt spec.q spec.m Ymax Smax (msg.bActive ⟨b, hb⟩) else []) ++ rest) := by
    dsimp only [serializeMsg1]; simp only [List.append_assoc]
    rw [List.drop_left' (length_msg1PiSec spec msg), List.drop_left' (length_binPadEncode kj _)]
  funext a' i; dsimp only [deserializeMsg1]
  rw [show (fun t : Fin spec.P => binaryValue (listRow kpi t.val
      (serializeMsg1 spec Ymax Smax msg ++ rest))) = msg.piHatNums from hpi_eq]
  rw [show (let jVal := binaryValue (((serializeMsg1 spec Ymax Smax msg ++ rest).drop
      (spec.P * kpi)).take kj)
    (if hj : jVal < paramR spec.q then ⟨jVal, hj⟩ else ⟨0, paramR_pos spec.hq⟩)) = msg.j from
    hj_eq]
  rw [hdropA]
  have hidx := lt_mul_of_fin a' i
  rw [listRow_flatMap_append (width := ow) _ (List.range (paramNA spec.q * spec.q))
    (fun idx hidx' => by
      have hd : idx / spec.q < paramNA spec.q :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hidx')
      simp only [hd, ↓reduceDIte]
      exact length_encodeOpt _ _ _ _ _ fun y s Hb ub hp => by
        have hv := msg1_aActive_bounds spec hY hS c ⟨idx / spec.q, hd⟩
          ⟨idx % spec.q, Nat.mod_lt _ spec.hq⟩ y s Hb ub hp
        exact ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2.2⟩)
    _ (a'.val * spec.q + i.val) (by simpa using hidx)]
  have hd := div_lt_of_fin_mul a' i
  have harg := fun_div_mod_add_fin spec.hq msg.aActive a' i hd
  simp only [List.getElem_range, hd, ↓reduceDIte, harg]
  exact decodeOpt_encodeOpt spec Ymax Smax _ _ _ fun y s Hb ub hp =>
    msg1_aActive_bounds spec hY hS c a' i y s Hb ub hp

private lemma deserializeMsg1_bActive (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) (rest : List Bool) :
    let msg := msg1OfCoins spec c
    (deserializeMsg1 spec Ymax Smax (serializeMsg1 spec Ymax Smax msg ++ rest)).bActive =
      msg.bActive := by
  set msg := msg1OfCoins spec c
  set kpi := Nat.clog 2 (paramNpi spec.q spec.P + 1); set kj := Nat.clog 2 (paramR spec.q)
  set ow := optWidth spec.q spec.m Ymax Smax
  obtain ⟨hpi_eq, hj_eq⟩ := deserializeMsg1_piHat_j spec Ymax Smax c rest
  have hdropB : (((serializeMsg1 spec Ymax Smax msg ++ rest).drop (spec.P * kpi)).drop kj).drop
      (paramNA spec.q * spec.q * ow) =
      ((List.range (paramNB spec.q)).flatMap fun b =>
        if hb : b < paramNB spec.q then
          encodeOpt spec.q spec.m Ymax Smax (msg.bActive ⟨b, hb⟩) else []) ++ rest := by
    dsimp only [serializeMsg1]; simp only [List.append_assoc]
    rw [List.drop_left' (length_msg1PiSec spec msg), List.drop_left' (length_binPadEncode kj _),
      List.drop_left' (length_msg1ASec spec hY hS c)]
  funext b; dsimp only [deserializeMsg1]
  rw [show (fun t : Fin spec.P => binaryValue (listRow kpi t.val
      (serializeMsg1 spec Ymax Smax msg ++ rest))) = msg.piHatNums from hpi_eq]
  rw [show (let jVal := binaryValue (((serializeMsg1 spec Ymax Smax msg ++ rest).drop
      (spec.P * kpi)).take kj)
    (if hj : jVal < paramR spec.q then ⟨jVal, hj⟩ else ⟨0, paramR_pos spec.hq⟩)) = msg.j from
    hj_eq]
  rw [hdropB]
  rw [listRow_flatMap_append (width := ow) _ (List.range (paramNB spec.q))
    (fun b' hb' => by
      have hlt := List.mem_range.mp hb'; simp only [hlt, ↓reduceDIte]
      exact length_encodeOpt _ _ _ _ _ fun y s Hb ub hp => by
        have hv := msg1_bActive_bounds spec hY hS c ⟨b', hlt⟩ y s Hb ub hp
        exact ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2.2⟩)
    rest b.val (by simp)]
  simp only [List.getElem_range, b.isLt, ↓reduceDIte]
  exact decodeOpt_encodeOpt spec Ymax Smax _ _ _ fun y s Hb ub hp =>
    msg1_bActive_bounds spec hY hS c b y s Hb ub hp

/-- Left-inverse property of `deserializeMsg1` on padded `serializeMsg1` transcripts. -/
lemma deserializeMsg1_serializeMsg1 (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) (rest : List Bool) :
    deserializeMsg1 spec Ymax Smax (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c) ++ rest) =
      msg1OfCoins spec c := by
  have ⟨hpi, hj⟩ := deserializeMsg1_piHat_j spec Ymax Smax c rest
  have ha := deserializeMsg1_aActive spec hY hS c rest
  have hb := deserializeMsg1_bActive spec hY hS c rest
  cases hdes : deserializeMsg1 spec Ymax Smax
      (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c) ++ rest)
  cases hmsg : msg1OfCoins spec c
  dsimp only at ha hb
  rw [hdes, hmsg] at hpi hj ha hb
  simpa [Msg1.mk.injEq] using And.intro hpi (And.intro hj (And.intro ha hb))

/-- Serialize `Msg2` into a bit list of length `msg2Len q m`. -/
def serializeMsg2 (q m : ℕ) (hq : 0 < q) (m2 : Msg2 q m) : List Bool :=
  ((List.range (paramNA q * q)).map fun idx =>
    if h : idx / q < paramNA q then m2.aHat ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩ else false) ++
  ((List.range (paramNA q * q)).flatMap fun idx =>
    if h : idx / q < paramNA q then
      let p := m2.aWit ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩
      binPadEncode (Nat.clog 2 q) p.1.val ++ List.ofFn p.2
    else []) ++
  ((List.range (paramNB q)).flatMap fun b =>
    if hb : b < paramNB q then
      let p := m2.bGuess ⟨b, hb⟩; binPadEncode (Nat.clog 2 q) p.1.val ++ List.ofFn p.2
    else [])

private lemma length_msg2WSec (q m : ℕ) (hq : 0 < q) (m2 : Msg2 q m) :
    ((List.range (paramNA q * q)).flatMap fun idx =>
      if h : idx / q < paramNA q then
        let p := m2.aWit ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩
        binPadEncode (Nat.clog 2 q) p.1.val ++ List.ofFn p.2
      else []).length = paramNA q * q * (Nat.clog 2 q + m) := by
  have hc : ∀ idx ∈ List.range (paramNA q * q),
      (if h : idx / q < paramNA q then
        let p := m2.aWit ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩
        binPadEncode (Nat.clog 2 q) p.1.val ++ List.ofFn p.2 else []).length =
      Nat.clog 2 q + m := by
    intro idx hidx
    have hd : idx / q < paramNA q :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hidx)
    simp [hd]
  rw [List.length_flatMap, List.map_congr_left hc]
  simp

private lemma length_msg2BSec (q m : ℕ) (m2 : Msg2 q m) :
    ((List.range (paramNB q)).flatMap fun b =>
      if hb : b < paramNB q then
        let p := m2.bGuess ⟨b, hb⟩; binPadEncode (Nat.clog 2 q) p.1.val ++ List.ofFn p.2
      else []).length = paramNB q * (Nat.clog 2 q + m) :=
  length_flatMap_const_fin
    (fun b => binPadEncode (Nat.clog 2 q) (m2.bGuess b).1.val ++ List.ofFn (m2.bGuess b).2)
    fun _ => by simp

/-- Exact length of `serializeMsg2`. -/
lemma length_serializeMsg2 {q m : ℕ} (hq : 0 < q) (m2 : Msg2 q m) :
    (serializeMsg2 q m hq m2).length = msg2Len q m := by
  dsimp only [serializeMsg2, msg2Len]
  rw [List.length_append, List.length_append,
    show ((List.range (paramNA q * q)).map _).length = paramNA q * q from by simp,
    length_msg2WSec q m hq m2, length_msg2BSec]
  ring

/-- Deserialize `Msg2` from a bit list. -/
@[expose] def deserializeMsg2 (q m : ℕ) (hq : 0 < q) (w : List Bool) : Msg2 q m :=
  let kq := Nat.clog 2 q; let na := paramNA q
  let wWit := w.drop (na * q)
  let wB := wWit.drop (na * q * (kq + m))
  { aHat := fun a i => w.getD (a.val * q + i.val) false
    aWit := fun a i =>
      let row := listRow (kq + m) (a.val * q + i.val) wWit
      let iv := min (2 * q) (binaryValue (row.take kq))
      (if h : iv < q then ⟨iv, h⟩ else ⟨0, hq⟩, BitString.ofList m (row.drop kq))
    bGuess := fun b =>
      let row := listRow (kq + m) b.val wB
      let iv := min (2 * q) (binaryValue (row.take kq))
      (if h : iv < q then ⟨iv, h⟩ else ⟨0, hq⟩, BitString.ofList m (row.drop kq)) }

private lemma deserializeMsg2_aWit (q m : ℕ) (hq : 0 < q) (m2 : Msg2 q m) (rest : List Bool)
    (a : Fin (paramNA q)) (i : Fin q) :
    (deserializeMsg2 q m hq (serializeMsg2 q m hq m2 ++ rest)).aWit a i = m2.aWit a i := by
  set kq := Nat.clog 2 q
  have hdropW : (serializeMsg2 q m hq m2 ++ rest).drop (paramNA q * q) =
      ((List.range (paramNA q * q)).flatMap fun idx =>
        if h : idx / q < paramNA q then
          let p := m2.aWit ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩
          binPadEncode kq p.1.val ++ List.ofFn p.2 else []) ++
      (((List.range (paramNB q)).flatMap fun b =>
        if hb : b < paramNB q then
          let p := m2.bGuess ⟨b, hb⟩; binPadEncode kq p.1.val ++ List.ofFn p.2
        else []) ++ rest) := by
    dsimp only [serializeMsg2]; simp only [List.append_assoc]
    exact List.drop_left' (by simp : ((List.range (paramNA q * q)).map _).length = paramNA q * q)
  dsimp only [deserializeMsg2]; rw [hdropW]
  have hidx := lt_mul_of_fin a i
  have hd := div_lt_of_fin_mul a i
  have harg := fun_div_mod_add_fin hq m2.aWit a i hd
  have hrow : listRow (kq + m) (a.val * q + i.val) (((List.range (paramNA q * q)).flatMap fun idx =>
      if h : idx / q < paramNA q then
        let p := m2.aWit ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩
        binPadEncode kq p.1.val ++ List.ofFn p.2 else []) ++
      (((List.range (paramNB q)).flatMap fun b =>
        if hb : b < paramNB q then
          let p := m2.bGuess ⟨b, hb⟩; binPadEncode kq p.1.val ++ List.ofFn p.2 else []) ++
        rest)) =
      binPadEncode kq (m2.aWit a i).1.val ++ List.ofFn (m2.aWit a i).2 := by
    rw [listRow_flatMap_append (width := kq + m) _ (List.range (paramNA q * q))
      (fun idx hidx' => by
        have hd' : idx / q < paramNA q :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hidx')
        simp [hd'])
      (((List.range (paramNB q)).flatMap fun b =>
        if hb : b < paramNB q then
          let p := m2.bGuess ⟨b, hb⟩; binPadEncode kq p.1.val ++ List.ofFn p.2 else []) ++ rest)
      (a.val * q + i.val) (by simpa using hidx)]
    simp only [List.getElem_range, hd, ↓reduceDIte, harg]
  rw [hrow]
  have hlen1 : (binPadEncode kq (m2.aWit a i).1.val).length = kq := length_binPadEncode _ _
  rw [List.take_left' hlen1, List.drop_left' hlen1,
    binaryValue_binPadEncode ((m2.aWit a i).1.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two q)),
    Nat.min_eq_right (by omega), BitString.ofList_ofFn]
  simp [(m2.aWit a i).1.isLt]

/-- Left-inverse property of `deserializeMsg2` on padded `serializeMsg2` strings. -/
lemma deserializeMsg2_serializeMsg2 (q m : ℕ) (hq : 0 < q) (m2 : Msg2 q m) (rest : List Bool) :
    deserializeMsg2 q m hq (serializeMsg2 q m hq m2 ++ rest) = m2 := by
  set kq := Nat.clog 2 q
  have hdropB : ((serializeMsg2 q m hq m2 ++ rest).drop (paramNA q * q)).drop
      (paramNA q * q * (kq + m)) =
      ((List.range (paramNB q)).flatMap fun b =>
        if hb : b < paramNB q then
          let p := m2.bGuess ⟨b, hb⟩; binPadEncode kq p.1.val ++ List.ofFn p.2
        else []) ++ rest := by
    dsimp only [serializeMsg2]; simp only [List.append_assoc]
    rw [List.drop_left' (by simp : ((List.range (paramNA q * q)).map _).length = paramNA q * q),
      List.drop_left' (length_msg2WSec q m hq m2)]
  cases hdes : deserializeMsg2 q m hq (serializeMsg2 q m hq m2 ++ rest)
  have h1 : (deserializeMsg2 q m hq (serializeMsg2 q m hq m2 ++ rest)).aHat = m2.aHat := by
    funext a i; dsimp only [deserializeMsg2, serializeMsg2]; simp only [List.append_assoc]
    have hidx : a.val * q + i.val < ((List.range (paramNA q * q)).map fun idx =>
        if h : idx / q < paramNA q then
          m2.aHat ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩ else false).length := by
      simpa only [List.length_map, List.length_range] using lt_mul_of_fin a i
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
    have hd := div_lt_of_fin_mul a i
    have harg := fun_div_mod_add_fin hq m2.aHat a i hd
    simp only [List.getElem?_map, List.getElem?_range (by simpa using hidx),
      Option.map_some, Option.getD_some, hd, ↓reduceDIte, harg]
  have h2 : (deserializeMsg2 q m hq (serializeMsg2 q m hq m2 ++ rest)).aWit = m2.aWit :=
    funext fun a => funext fun i => deserializeMsg2_aWit q m hq m2 rest a i
  have h3 : (deserializeMsg2 q m hq (serializeMsg2 q m hq m2 ++ rest)).bGuess = m2.bGuess := by
    funext b; dsimp only [deserializeMsg2]; rw [hdropB]
    have hrow : listRow (kq + m) b.val (((List.range (paramNB q)).flatMap fun b' =>
        if hb : b' < paramNB q then
          let p := m2.bGuess ⟨b', hb⟩; binPadEncode kq p.1.val ++ List.ofFn p.2
        else []) ++ rest) =
        binPadEncode kq (m2.bGuess b).1.val ++ List.ofFn (m2.bGuess b).2 := by
      rw [listRow_flatMap_append (width := kq + m) _ (List.range (paramNB q))
        (fun b' hb' => by simp [List.mem_range.mp hb']) rest b.val (by simp)]
      simp [b.isLt]
    rw [hrow]
    have hlen1 : (binPadEncode kq (m2.bGuess b).1.val).length = kq := length_binPadEncode _ _
    rw [List.take_left' hlen1, List.drop_left' hlen1,
      binaryValue_binPadEncode ((m2.bGuess b).1.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two q)),
      Nat.min_eq_right (by omega), BitString.ofList_ofFn]
    simp [(m2.bGuess b).1.isLt]
  cases m2; rw [hdes] at h1 h2 h3
  simpa [Msg2.mk.injEq] using And.intro h1 (And.intro h2 h3)

end Cslib.Complexity.PrivateCoinCollapse
