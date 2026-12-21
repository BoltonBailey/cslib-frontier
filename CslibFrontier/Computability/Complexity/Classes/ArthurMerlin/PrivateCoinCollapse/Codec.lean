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

/-- Most-significant-first `w`-bit encoding of `v : ℕ`. -/
@[expose] def binPadEncode (w v : ℕ) : List Bool := (lowBits w v).reverse

@[simp] lemma length_binPadEncode (w v : ℕ) : (binPadEncode w v).length = w := by
  simp [binPadEncode]

lemma binaryValue_binPadEncode {w v : ℕ} (hv : v < 2 ^ w) :
    binaryValue (binPadEncode w v) = v := by
  dsimp only [binPadEncode]
  rw [← binaryWord_reverse_eq_lowBits hv, List.reverse_reverse, binaryValue_binaryWord]

lemma card_filter_fin_eq_countP_range (n : ℕ) (p : Fin n → Bool) :
    #(Finset.univ.filter fun k : Fin n => p k = true) =
      (List.range n).countP fun k => if hk : k < n then p ⟨k, hk⟩ else false := by
  rw [show List.range n = (List.finRange n).map Fin.val from
      List.ext_getElem (by simp) fun _ _ _ => by simp,
    List.countP_map, List.countP_congr (q := p) fun k _ => by simp [k.isLt],
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

lemma foldl_range_add_eq_sum_fin_of (n : ℕ) (f : ℕ → ℕ) (g : Fin n → ℕ)
    (h : ∀ k (hk : k < n), f k = g ⟨k, hk⟩) :
    (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k : Fin n, g k := by
  rw [← List.sum_ofFn,
    show List.ofFn g = (List.range n).map f from
      List.ext_getElem (by simp) fun i hi _ => by simp [h i (by simpa using hi)],
    List.sum_eq_foldl, List.foldl_map]

lemma ofFn_ofList_prefix_pad (L B : ℕ) (w : List Bool) (hw : w.length = L) (hLB : L ≤ B) :
    ∃ pad : List Bool, List.ofFn (BitString.ofList B w) = w ++ pad := by
  refine ⟨List.replicate (B - L) false, ?_⟩
  rw [BitString.ofFn_ofList_eq_take, List.take_append, hw, List.take_of_length_le (by omega),
    List.take_replicate, Nat.min_eq_left (by omega)]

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

private def packCoinsList (q m P : ℕ) (c : Coins q m P) : List Bool :=
  (List.ofFn fun k => List.ofFn (c.piTrials k).idx ++ List.ofFn (c.piTrials k).rand).flatten ++
  List.ofFn c.jCoin ++
  (List.ofFn fun a => List.ofFn (c.aTrials a).rand ++
    (List.ofFn fun i => List.ofFn ((c.aTrials a).hashSeeds i) ++
      List.ofFn ((c.aTrials a).hashTargets i)).flatten).flatten ++
  (List.ofFn fun b => List.ofFn (c.bTrials b).idx ++ List.ofFn (c.bTrials b).rand ++
    List.ofFn (c.bTrials b).hashSeed).flatten

private lemma length_packCoinsList (q m P : ℕ) (c : Coins q m P) :
    (packCoinsList q m P c).length = coinLen q m P := by
  simp only [packCoinsList, coinLen, List.length_append, List.length_flatten,
    List.map_ofFn, List.sum_ofFn, List.length_ofFn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Function.comp_def]

private lemma unpackCoins_packCoinsList (q m P : ℕ) (c : Coins q m P) :
    unpackCoins q m P (packCoinsList q m P c) = c := by
  have hrow {n w : ℕ} (f : Fin n → List Bool) (hf : ∀ i, (f i).length = w)
      (rest : List Bool) (i : Fin n) :
      listRow w i.val ((List.ofFn f).flatten ++ rest) = f i := by
    simpa [List.flatMap_id] using listRow_flatMap_append id (List.ofFn f)
      (by simpa [List.mem_ofFn] using fun _ => hf _) rest i.val (by simp)
  have hlen {n w : ℕ} (f : Fin n → List Bool) (hf : ∀ i, (f i).length = w) :
      (List.ofFn f).flatten.length = n * w := by
    simp [List.length_flatten, List.map_ofFn, List.sum_ofFn, hf]
  have hpiLen : (List.ofFn fun k => List.ofFn (c.piTrials k).idx ++
      List.ofFn (c.piTrials k).rand).flatten.length = paramNpi q P * (paramKi q P + m) :=
    hlen _ fun _ => by simp
  let fA (a : Fin (paramNA q)) := List.ofFn (c.aTrials a).rand ++
    (List.ofFn fun i => List.ofFn ((c.aTrials a).hashSeeds i) ++
      List.ofFn ((c.aTrials a).hashTargets i)).flatten
  have hfAlen (a : Fin (paramNA q)) : (fA a).length = m + q * (paramWH q m + paramWu q m) := by
    simp [fA, hlen (w := paramWH q m + paramWu q m) (fun i =>
      List.ofFn ((c.aTrials a).hashSeeds i) ++ List.ofFn ((c.aTrials a).hashTargets i))
      fun _ => by simp]
  have hA (a : Fin (paramNA q)) : unpackARow q m P (packCoinsList q m P c) a.val = fA a := by
    simp only [unpackARow, unpackABase, packCoinsList, List.append_assoc, ← List.drop_drop,
      List.drop_left' hpiLen, List.drop_left' List.length_ofFn]
    exact hrow fA hfAlen _ a
  have hB (b : Fin (paramNB q)) :
      unpackBRow q m P (packCoinsList q m P c) b.val =
        List.ofFn (c.bTrials b).idx ++ List.ofFn (c.bTrials b).rand ++
          List.ofFn (c.bTrials b).hashSeed := by
    simp only [unpackBRow, unpackBBase, packCoinsList, List.append_assoc, ← List.drop_drop,
      List.drop_left' hpiLen, List.drop_left' List.length_ofFn]
    rw [List.drop_left' (hlen fA hfAlen)]
    simpa using hrow _ (fun _ => by simp [Nat.add_assoc]) [] b
  apply Coins.ext
  · funext k
    apply PiTrialCoins.ext <;> simp [unpackCoins, unpackPiIdx, unpackPiRand,
      show listRow (paramKi q P + m) k.val (packCoinsList q m P c) =
        List.ofFn (c.piTrials k).idx ++ List.ofFn (c.piTrials k).rand from by
        simpa only [packCoinsList, List.append_assoc] using hrow _ (fun _ => by simp) _ k,
      List.take_left', List.drop_left']
  · simp [unpackCoins, unpackJCoin, packCoinsList, List.append_assoc,
      List.drop_left' hpiLen, List.take_left']
  · funext a
    have hAHU (i : Fin q) := hrow (w := paramWH q m + paramWu q m) (fun i =>
      List.ofFn ((c.aTrials a).hashSeeds i) ++ List.ofFn ((c.aTrials a).hashTargets i))
      (fun _ => by simp) [] i
    apply ATrialCoins.ext <;> funext i <;>
      simp [unpackCoins, unpackARand, unpackAH, unpackAU, hA, fA, by simpa using hAHU,
        List.take_left', List.drop_left']
  · funext b
    apply BTrialCoins.ext <;>
      simp [unpackCoins, unpackBIdx, unpackBRand, unpackBSeed, hB, List.append_assoc,
        ← List.drop_drop, List.take_left', List.drop_left']

/-- Exact cardinality `2 ^ coinLen q m P` of the structured coin space. -/
lemma card_coins_eq_two_pow (q m P : ℕ) :
    Fintype.card (Coins q m P) = 2 ^ coinLen q m P := by
  have hA : Fintype.card (ATrialCoins q m) = 2 ^ (m + q * (paramWH q m + paramWu q m)) := by
    rw [Fintype.card_congr ⟨fun ac : ATrialCoins q m => (ac.rand, ac.hashSeeds, ac.hashTargets),
      fun ⟨r, hs, ht⟩ => ⟨r, hs, ht⟩, fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    exact congrArg (2 ^ ·) (by ring)
  rw [Fintype.card_congr ⟨fun c : Coins q m P => (c.piTrials, c.jCoin, c.aTrials, c.bTrials),
    fun ⟨pi, jc, aT, bT⟩ => ⟨pi, jc, aT, bT⟩, fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    card_piTrialCoins, hA, card_bTrialCoins, coinLen, ← pow_mul, ← pow_add]
  exact congrArg (2 ^ ·) (by ring)

private lemma unpackCoins_append_of_le (q m P : ℕ) {u rest : List Bool}
    (hle : coinLen q m P ≤ u.length) :
    unpackCoins q m P (u ++ rest) = unpackCoins q m P u := by
  dsimp only [coinLen] at hle
  have hrow {off n w : ℕ} (h : off + n * w ≤ u.length) (r : Fin n) :
      listRow w r.val ((u ++ rest).drop off) = listRow w r.val (u.drop off) := by
    have hr : r.val * w + w ≤ n * w := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right w r.isLt
    have hdrop : r.val * w ≤ (u.drop off).length :=
      List.length_drop ▸ Nat.le_sub_of_add_le' (by omega)
    have hw : w ≤ ((u.drop off).drop (r.val * w)).length := by
      rw [List.length_drop, List.length_drop]
      omega
    simp only [listRow, List.drop_append_of_le_length (by omega : off ≤ u.length),
      List.drop_append_of_le_length hdrop, List.append_assoc, List.take_append_of_le_length hw]
  have hpi (k : Fin (paramNpi q P)) := hrow (off := 0) (w := paramKi q P + m) (by omega) k
  have hA (a : Fin (paramNA q)) : unpackARow q m P (u ++ rest) a.val = unpackARow q m P u a.val :=
    hrow (by omega) a
  have hB (b : Fin (paramNB q)) : unpackBRow q m P (u ++ rest) b.val = unpackBRow q m P u b.val :=
    hrow (by omega) b
  simp only [List.drop_zero] at hpi
  apply Coins.ext
  · funext k
    apply PiTrialCoins.ext <;> simp [unpackCoins, unpackPiIdx, unpackPiRand, hpi]
  · dsimp only [unpackCoins, unpackJCoin]
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (List.length_drop ▸ Nat.le_sub_of_add_le' (by omega))]
  · funext a
    apply ATrialCoins.ext <;> funext i <;>
      simp [unpackCoins, unpackARand, unpackAH, unpackAU, hA]
  · funext b
    apply BTrialCoins.ext <;> simp [unpackCoins, unpackBIdx, unpackBRand, unpackBSeed, hB]

private noncomputable def coinsEquiv (q m P : ℕ) : BitString (coinLen q m P) ≃ Coins q m P :=
  Equiv.ofBijective (fun w => unpackCoins q m P (List.ofFn w))
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun c => ⟨BitString.ofList (coinLen q m P) (packCoinsList q m P c), by
          dsimp only
          rw [BitString.ofFn_ofList (length_packCoinsList q m P c), unpackCoins_packCoinsList]⟩,
        by simp [card_coins_eq_two_pow]⟩)

/-- Uniform fiber scaling on padded coin strings `BitString ρ`. -/
lemma card_filter_unpackCoins {q m P ρ : ℕ} (hρ : coinLen q m P ≤ ρ)
    (pred : Coins q m P → Bool) :
    #{w : BitString ρ | pred (unpackCoins q m P (List.ofFn w)) = true} =
      2 ^ (ρ - coinLen q m P) * #{c : Coins q m P | pred c = true} := by
  have htake (w : BitString ρ) :
      unpackCoins q m P (List.ofFn w) =
        unpackCoins q m P ((List.ofFn w).take (coinLen q m P)) := by
    conv_lhs => rw [← List.take_append_drop (coinLen q m P) (List.ofFn w)]
    exact unpackCoins_append_of_le q m P (by simp [hρ])
  simp_rw [htake]
  rw [BitString.card_filter_take hρ (fun u => pred (unpackCoins q m P u) = true)]
  congr 1
  exact Finset.card_equiv (coinsEquiv q m P) fun w => by simp [coinsEquiv]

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

private def OptBounds (spec : InstanceSpec) (Ymax Smax : ℕ)
    (piHat : Fin spec.P → ℕ) (j : Fin (paramR spec.q))
    (v : Option ((List Bool × ℕ) × List Bool × List Bool)) : Prop :=
  ∀ y s Hb ub, v = some ((y, s), Hb, ub) →
    y.length ≤ Ymax ∧ s ≤ Smax ∧
    Hb.length = ellNatOfHat spec piHat j (spec.tagOf (y, s)) + paramMtot spec.q spec.m - 1 ∧
    Hb.length ≤ paramWH spec.q spec.m ∧
    ub.length = ellNatOfHat spec piHat j (spec.tagOf (y, s)) ∧
    ub.length ≤ paramWu spec.q spec.m

private lemma length_encodeOpt {spec : InstanceSpec} {Ymax Smax : ℕ}
    {piHat : Fin spec.P → ℕ} {j : Fin (paramR spec.q)}
    {v : Option ((List Bool × ℕ) × List Bool × List Bool)}
    (h : OptBounds spec Ymax Smax piHat j v) :
    (encodeOpt spec.q spec.m Ymax Smax v).length = optWidth spec.q spec.m Ymax Smax := by
  rcases v with _ | ⟨⟨y, s⟩, Hb, ub⟩
  · simp [encodeOpt]
  · obtain ⟨hy, _, _, hh, _, hu⟩ := h y s Hb ub rfl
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

private lemma decodeOpt_encodeOpt {spec : InstanceSpec} {Ymax Smax : ℕ}
    {piHat : Fin spec.P → ℕ} {j : Fin (paramR spec.q)}
    {v : Option ((List Bool × ℕ) × List Bool × List Bool)}
    (h : OptBounds spec Ymax Smax piHat j v) :
    decodeOpt spec Ymax Smax piHat j (encodeOpt spec.q spec.m Ymax Smax v) = v := by
  rcases v with _ | ⟨⟨y, s⟩, Hb, ub⟩
  · simp only [encodeOpt, decodeOpt, List.headD_eq_head?_getD, List.head?_replicate]
    split_ifs <;> simp_all
  · obtain ⟨hy, hs, hHlen, hHle, hulen, hule⟩ := h y s Hb ub rfl
    dsimp only [encodeOpt, decodeOpt]
    set yPad := y ++ List.replicate (Ymax - y.length) false
    set hPad := Hb ++ List.replicate (paramWH spec.q spec.m - Hb.length) false
    set uPad := ub ++ List.replicate (paramWu spec.q spec.m - ub.length) false
    have hyP : yPad.length = Ymax := by simp [yPad, Nat.add_sub_of_le hy]
    have hhP : hPad.length = paramWH spec.q spec.m := by simp [hPad, Nat.add_sub_of_le hHle]
    have huP : uPad.length = paramWu spec.q spec.m := by simp [uPad, Nat.add_sub_of_le hule]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.headD_cons,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
    rw [List.take_left' (length_binPadEncode _ _),
      binaryValue_binPadEncode ((Nat.lt_succ_of_le hy).trans_le (Nat.le_pow_clog Nat.one_lt_two _)),
      Nat.min_eq_right hy, List.drop_left' (length_binPadEncode _ _),
      List.take_left' hyP, List.take_left' rfl, List.drop_left' hyP,
      List.take_left' (length_binPadEncode _ _),
      binaryValue_binPadEncode ((Nat.lt_succ_of_le hs).trans_le (Nat.le_pow_clog Nat.one_lt_two _)),
      List.drop_left' (length_binPadEncode _ _), List.take_left' hhP, List.drop_left' hhP,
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

private lemma optBounds_active_ite (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) (i : Fin spec.q) (r : BitString spec.m)
    (H : BitString (ellNat spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.tagOf (spec.Q i r)) + paramMtot spec.q spec.m - 1))
    (u : BitString (ellNat spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.tagOf (spec.Q i r)))) :
    let msg := msg1OfCoins spec c
    OptBounds spec Ymax Smax msg.piHatNums msg.j
      (if isActive spec c.piTrials msg.j (spec.Q i r) then
        some (spec.Q i r, List.ofFn H, List.ofFn u)
      else none) := by
  intro msg y s Hb ub heq
  split_ifs at heq
  obtain ⟨hys, rfl, rfl⟩ : spec.Q i r = (y, s) ∧ List.ofFn H = Hb ∧ List.ofFn u = ub := by
    simpa using heq
  refine ⟨by simpa [hys] using hY i r, by simpa [hys] using hS i r,
    List.length_ofFn.trans
      (congrArg (fun x => ellNat spec c.piTrials _ (spec.tagOf x) + _ - 1) hys),
    by simpa only [List.length_ofFn] using ellNat_seed_le_WH spec c.piTrials _ _,
    List.length_ofFn.trans (congrArg (fun x => ellNat spec c.piTrials _ (spec.tagOf x)) hys),
    by simpa only [List.length_ofFn] using ellNat_le_Wu spec c.piTrials _ _⟩

private lemma paramNA_idx_div_mod {q : ℕ} (hq : 0 < q) (a : Fin (paramNA q)) (i : Fin q) :
    a.val * q + i.val < paramNA q * q ∧ (a.val * q + i.val) / q = a.val ∧
      (a.val * q + i.val) % q = i.val := by
  have hlt := Nat.mul_le_mul_right q a.isLt
  rw [Nat.succ_mul] at hlt
  exact ⟨by omega,
    by rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt i.isLt, Nat.add_zero],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]⟩

private lemma length_range_paramNA_mul {q w : ℕ} (hq : 0 < q)
    (f : Fin (paramNA q) → Fin q → List Bool) (hf : ∀ a i, (f a i).length = w) :
    ((List.range (paramNA q * q)).flatMap fun idx =>
      if h : idx / q < paramNA q then f ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩ else []).length =
      paramNA q * q * w := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => w) fun idx hidx => by
    have hd : idx / q < paramNA q :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm (paramNA q) q ▸ List.mem_range.mp hidx)
    simp [hd, hf]]
  simp

private lemma listRow_range_paramNA_mul {q w : ℕ} (hq : 0 < q)
    (f : Fin (paramNA q) → Fin q → List Bool) (hf : ∀ a i, (f a i).length = w)
    (rest : List Bool) (a : Fin (paramNA q)) (i : Fin q) :
    listRow w (a.val * q + i.val)
      (((List.range (paramNA q * q)).flatMap fun idx =>
        if h : idx / q < paramNA q then f ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩ else []) ++
        rest) = f a i := by
  obtain ⟨hidx, hdiv, hmod⟩ := paramNA_idx_div_mod hq a i
  have hd : (a.val * q + i.val) / q < paramNA q := hdiv.symm ▸ a.isLt
  rw [listRow_flatMap_append (width := w) _ (List.range (paramNA q * q))
    (fun idx hidx' => by
      have hd' : idx / q < paramNA q :=
        Nat.div_lt_of_lt_mul (Nat.mul_comm (paramNA q) q ▸ List.mem_range.mp hidx')
      simp [hd', hf])
    rest (a.val * q + i.val) (by simpa using hidx)]
  simp only [List.getElem_range, hd, ↓reduceDIte]
  congr 1 <;> exact Fin.ext (by assumption)

private lemma length_range_paramNB {q w : ℕ} (f : Fin (paramNB q) → List Bool)
    (hf : ∀ b, (f b).length = w) :
    ((List.range (paramNB q)).flatMap fun b =>
      if hb : b < paramNB q then f ⟨b, hb⟩ else []).length =
      paramNB q * w := by
  rw [List.length_flatMap,
    List.map_congr_left (g := fun _ => w) fun b hb => by simp [List.mem_range.mp hb, hf]]
  simp

private lemma listRow_range_paramNB {q w : ℕ} (f : Fin (paramNB q) → List Bool)
    (hf : ∀ b, (f b).length = w) (rest : List Bool) (b : Fin (paramNB q)) :
    listRow w b.val (((List.range (paramNB q)).flatMap fun b' =>
        if hb : b' < paramNB q then f ⟨b', hb⟩ else []) ++ rest) = f b := by
  rw [listRow_flatMap_append (width := w) _ (List.range (paramNB q))
    (fun b' hb' => by simp [List.mem_range.mp hb', hf]) rest b.val (by simp)]
  simp [b.isLt]

private lemma length_msg1PiSec (spec : InstanceSpec) (msg : Msg1 spec.q spec.m spec.P) :
    ((List.range spec.P).flatMap fun t =>
      if ht : t < spec.P then
        binPadEncode (Nat.clog 2 (paramNpi spec.q spec.P + 1)) (msg.piHatNums ⟨t, ht⟩)
      else []).length = spec.P * Nat.clog 2 (paramNpi spec.q spec.P + 1) := by
  rw [List.length_flatMap,
    List.map_congr_left (g := fun _ => Nat.clog 2 (paramNpi spec.q spec.P + 1))
      fun t ht => by simp [List.mem_range.mp ht]]
  simp

/-- Exact length of `serializeMsg1`. -/
lemma length_serializeMsg1 (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) :
    (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c)).length =
      msg1Len spec.q spec.m spec.P Ymax Smax := by
  dsimp only [serializeMsg1, msg1Len]
  rw [List.length_append, List.length_append, List.length_append, length_msg1PiSec,
    length_binPadEncode,
    length_range_paramNA_mul spec.hq (fun a i =>
      encodeOpt spec.q spec.m Ymax Smax ((msg1OfCoins spec c).aActive a i))
      (fun _ _ => length_encodeOpt (optBounds_active_ite spec hY hS c _ _ _ _)),
    length_range_paramNB
      (fun b => encodeOpt spec.q spec.m Ymax Smax ((msg1OfCoins spec c).bActive b))
      (fun _ => length_encodeOpt (optBounds_active_ite spec hY hS c _ _ _ _))]
  ring

/-- Left-inverse property of `deserializeMsg1` on padded `serializeMsg1` transcripts. -/
lemma deserializeMsg1_serializeMsg1 (spec : InstanceSpec) {Ymax Smax : ℕ}
    (hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax) (hS : ∀ i r, (spec.Q i r).2 ≤ Smax)
    (c : Coins spec.q spec.m spec.P) (rest : List Bool) :
    deserializeMsg1 spec Ymax Smax (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c) ++ rest) =
      msg1OfCoins spec c := by
  let kpi := Nat.clog 2 (paramNpi spec.q spec.P + 1)
  let kj := Nat.clog 2 (paramR spec.q)
  let ow := optWidth spec.q spec.m Ymax Smax
  have hpi : (fun t : Fin spec.P =>
      binaryValue (listRow kpi t.val
        (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c) ++ rest))) =
      (msg1OfCoins spec c).piHatNums := funext fun t => by
    simp only [serializeMsg1, List.append_assoc]
    rw [listRow_flatMap_append (width := kpi) _ (List.range spec.P)
      (fun t' ht' => by simp [List.mem_range.mp ht', kpi]) _ t.val (by simp)]
    simp only [List.getElem_range, t.isLt, ↓reduceDIte, msg1OfCoins]
    exact binaryValue_binPadEncode
      ((Nat.lt_succ_of_le (piHatNum_le_Npi spec c.piTrials ⟨t.val, t.isLt⟩)).trans_le
        (Nat.le_pow_clog Nat.one_lt_two _))
  have hjVal : binaryValue (((serializeMsg1 spec Ymax Smax (msg1OfCoins spec c) ++ rest).drop
      (spec.P * kpi)).take kj) = (msg1OfCoins spec c).j.val := by
    dsimp only [serializeMsg1]
    simp only [List.append_assoc]
    rw [List.drop_left' (length_msg1PiSec spec _), List.take_left' (length_binPadEncode kj _)]
    exact binaryValue_binPadEncode ((msg1OfCoins spec c).j.isLt.trans_le
      (Nat.le_pow_clog Nat.one_lt_two _))
  have hALen := length_range_paramNA_mul spec.hq (fun a i =>
    encodeOpt spec.q spec.m Ymax Smax ((msg1OfCoins spec c).aActive a i))
    (fun _ _ => length_encodeOpt (optBounds_active_ite spec hY hS c _ _ _ _))
  dsimp only [deserializeMsg1]
  dsimp only [kpi, kj, ow] at hpi hjVal
  simp only [hpi, hjVal, (msg1OfCoins spec c).j.isLt, ↓reduceDIte, Fin.eta]
  refine congrArg₂ (Msg1.mk (msg1OfCoins spec c).piHatNums (msg1OfCoins spec c).j)
    (funext fun a' => funext fun i => ?_) (funext fun b => ?_)
  · dsimp only [serializeMsg1]
    simp only [List.append_assoc]
    rw [List.drop_left' (length_msg1PiSec spec _), List.drop_left' (length_binPadEncode kj _),
      listRow_range_paramNA_mul spec.hq (fun a i =>
        encodeOpt spec.q spec.m Ymax Smax ((msg1OfCoins spec c).aActive a i))
        (fun _ _ => length_encodeOpt (optBounds_active_ite spec hY hS c _ _ _ _))]
    exact decodeOpt_encodeOpt (optBounds_active_ite spec hY hS c _ _ _ _)
  · dsimp only [serializeMsg1]
    simp only [List.append_assoc]
    rw [List.drop_left' (length_msg1PiSec spec _), List.drop_left' (length_binPadEncode kj _),
      List.drop_left' hALen,
      listRow_range_paramNB (fun b' =>
        encodeOpt spec.q spec.m Ymax Smax ((msg1OfCoins spec c).bActive b'))
        (fun _ => length_encodeOpt (optBounds_active_ite spec hY hS c _ _ _ _))]
    exact decodeOpt_encodeOpt (optBounds_active_ite spec hY hS c _ _ _ _)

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

/-- Exact length of `serializeMsg2`. -/
lemma length_serializeMsg2 {q m : ℕ} (hq : 0 < q) (m2 : Msg2 q m) :
    (serializeMsg2 q m hq m2).length = msg2Len q m := by
  dsimp only [serializeMsg2, msg2Len]
  rw [List.length_append, List.length_append, List.length_map, List.length_range,
    length_range_paramNA_mul (w := Nat.clog 2 q + m) hq (fun a i =>
      binPadEncode (Nat.clog 2 q) (m2.aWit a i).1.val ++ List.ofFn (m2.aWit a i).2)
      (fun _ _ => by simp),
    length_range_paramNB (w := Nat.clog 2 q + m) (fun b =>
      binPadEncode (Nat.clog 2 q) (m2.bGuess b).1.val ++ List.ofFn (m2.bGuess b).2)
      (fun _ => by simp)]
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

/-- Left-inverse property of `deserializeMsg2` on padded `serializeMsg2` strings. -/
lemma deserializeMsg2_serializeMsg2 (q m : ℕ) (hq : 0 < q) (m2 : Msg2 q m) (rest : List Bool) :
    deserializeMsg2 q m hq (serializeMsg2 q m hq m2 ++ rest) = m2 := by
  have hdec (p : Fin q × BitString m) :
      let row := binPadEncode (Nat.clog 2 q) p.1.val ++ List.ofFn p.2
      let iv := min (2 * q) (binaryValue (row.take (Nat.clog 2 q)))
      ((if h : iv < q then ⟨iv, h⟩ else ⟨0, hq⟩), BitString.ofList m (row.drop (Nat.clog 2 q))) =
        p := by
    dsimp only
    rw [List.take_left' (length_binPadEncode _ _), List.drop_left' (length_binPadEncode _ _),
      binaryValue_binPadEncode (p.1.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two q)),
      Nat.min_eq_right (by omega), BitString.ofList_ofFn]
    simp [p.1.isLt]
  cases m2 with | mk aHat aWit bGuess =>
  have hHatLen : ((List.range (paramNA q * q)).map fun idx =>
      if h : idx / q < paramNA q then
        aHat ⟨idx / q, h⟩ ⟨idx % q, Nat.mod_lt _ hq⟩ else false).length = paramNA q * q := by simp
  dsimp only [deserializeMsg2, serializeMsg2]
  congr 1
  · funext a i
    obtain ⟨hidx, hdiv, hmod⟩ := paramNA_idx_div_mod hq a i
    have hd : (a.val * q + i.val) / q < paramNA q := hdiv.symm ▸ a.isLt
    simp only [List.append_assoc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hidx),
      List.getElem?_map, List.getElem?_range hidx]
    simp only [Option.map_some, Option.getD_some, hd, ↓reduceDIte]
    congr 1 <;> exact Fin.ext (by assumption)
  · funext a i
    simp only [List.append_assoc, List.drop_left' hHatLen,
      listRow_range_paramNA_mul (w := Nat.clog 2 q + m) hq (fun a i =>
        binPadEncode (Nat.clog 2 q) (aWit a i).1.val ++ List.ofFn (aWit a i).2)
        (fun _ _ => by simp)]
    exact hdec (aWit a i)
  · funext b
    simp only [List.append_assoc, List.drop_left' hHatLen,
      List.drop_left' (length_range_paramNA_mul (w := Nat.clog 2 q + m) hq (fun a i =>
        binPadEncode (Nat.clog 2 q) (aWit a i).1.val ++ List.ofFn (aWit a i).2)
        (fun _ _ => by simp)),
      listRow_range_paramNB (w := Nat.clog 2 q + m) (fun b' =>
        binPadEncode (Nat.clog 2 q) (bGuess b').1.val ++ List.ofFn (bGuess b').2)
        (fun _ => by simp)]
    exact hdec (bGuess b)

end Cslib.Complexity.PrivateCoinCollapse
