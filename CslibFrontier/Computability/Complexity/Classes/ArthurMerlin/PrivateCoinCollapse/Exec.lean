/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Codec

import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# Executable list-level verifier functions for the decoupled `IP[2]` protocol

Defines `Cslib.Complexity.PrivateCoinCollapse.SpecFamilyData` (the raw reduction parameters
independent of machine encodings) together with the raw bit-list protocol realizations `execMsg`
and `execDec`, and proves exact agreement with `serializeMsg1 (msg1OfCoins spec c)` and
`verifierAccepts spec c (deserializeMsg2 _ _ _ m2)` on padded coin tapes.

All definitions and theorems in this module are original formalizations.

## Main definitions

* `Cslib.Complexity.PrivateCoinCollapse.SpecFamilyData`, `SpecFamilyData.spec`.
* `Cslib.Complexity.PrivateCoinCollapse.MsgCtx`, `mkMsgCtx`, `execMsg`, `execDec`.

## Main results

* `Cslib.Complexity.PrivateCoinCollapse.execMsg_eq_serializeMsg1`: `execMsg` produces
  `serializeMsg1 (msg1OfCoins spec c)`.
* `Cslib.Complexity.PrivateCoinCollapse.execDec_eq_verifierAccepts`: `execDec` equals
  `verifierAccepts` on the deserialized prover reply.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString

/-- Raw per-instance reduction data parameterized by an abstract size function `sizeOf : α → ℕ`.
-/
structure SpecFamilyData (α : Type) (sizeOf : α → ℕ) where
  /-- Number of queries `q(n)` per sample. -/
  q : ℕ → ℕ
  /-- Random-coin length `m(n)`. -/
  m : ℕ → ℕ
  /-- Number of tag buckets `P(n)`. -/
  P : ℕ → ℕ
  /-- Maximum query string length `yMax(n)`. -/
  yMax : ℕ → ℕ
  /-- Maximum query complexity parameter `sMax(n)`. -/
  sMax : ℕ → ℕ
  q_pos : ∀ n, 0 < q n
  P_pos : ∀ n, 0 < P n
  /-- Deterministic query generator `(a, i, r) ↦ (y_i, s_i)`. -/
  Q : α × ℕ × List Bool → List Bool × ℕ
  /-- Post-query reduction predicate `(a, r, answers) ↦ Bool`. -/
  F : α × List Bool × List Bool → Bool
  /-- Tag bucket assignment `(a, y, s) ↦ t`. -/
  tagOf : α × (List Bool × ℕ) → ℕ
  /-- Non-trivial query predicate `(a, y, s) ↦ Bool`. -/
  isNonTrivial : α × (List Bool × ℕ) → Bool
  /-- Deterministic small-query oracle answer `(a, y, s) ↦ Bool`. -/
  smallAns : α × (List Bool × ℕ) → Bool
  /-- Counting bound exponent `bWeight(a, t)` per tag bucket. -/
  bWeight : α × ℕ → ℕ
  tagOf_lt : ∀ a ys, tagOf (a, ys) < P (sizeOf a)
  Q_y_len_le : ∀ a (i : Fin (q (sizeOf a))) (r : BitString (m (sizeOf a))),
    (Q (a, i.val, List.ofFn r)).1.length ≤ yMax (sizeOf a)
  Q_s_le : ∀ a (i : Fin (q (sizeOf a))) (r : BitString (m (sizeOf a))),
    (Q (a, i.val, List.ofFn r)).2 ≤ sMax (sizeOf a)

/-- The concrete `InstanceSpec` induced by `dat` at input `a : α`. -/
@[expose] def SpecFamilyData.spec {α : Type} {sizeOf : α → ℕ}
    (dat : SpecFamilyData α sizeOf) (a : α) : InstanceSpec where
  q := dat.q (sizeOf a)
  m := dat.m (sizeOf a)
  P := dat.P (sizeOf a)
  hq := dat.q_pos (sizeOf a)
  hP := dat.P_pos (sizeOf a)
  Q i r := dat.Q (a, i.val, List.ofFn r)
  F r ans := dat.F (a, List.ofFn r, List.ofFn ans)
  tagOf ys := ⟨dat.tagOf (a, ys), dat.tagOf_lt a ys⟩
  isNonTrivial ys := dat.isNonTrivial (a, ys)
  smallAns ys := dat.smallAns (a, ys)
  bWeight t := dat.bWeight (a, t.val)

/-! ### List-level Toeplitz multiplication, index reduction, and histogram lookup -/

/-- Executable list-based binary Toeplitz matrix-vector product. -/
@[expose] def toeplitzMulList (L M : ℕ) (aBits wBits : List Bool) : List Bool :=
  (List.range L).map fun i =>
    ((List.range M).map fun j =>
      aBits.getD (i + (M - 1 - j)) false && wBits.getD j false).foldl xor false

private lemma toeplitzMulList_eq_ofFn {L M : ℕ} (a : BitString (L + M - 1)) (w : BitString M) :
    toeplitzMulList L M (List.ofFn a) (List.ofFn w) = List.ofFn (toeplitzMul a w) := by
  dsimp only [toeplitzMulList]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, toeplitzMul_apply,
    Matrix.mulVec, dotProduct_eq_foldl]
  congr 1
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [List.length_map, List.length_range] at hk
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Matrix.toeplitz_apply, List.getD_eq_getElem?_getD]
  have h1 : i + (M - 1 - k) < (List.ofFn a).length := by simp only [List.length_ofFn]; omega
  have h2 : k < (List.ofFn w).length := by simp only [List.length_ofFn]; exact hk
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  simp only [Option.getD_some, List.getElem_ofFn]

/-- Executable modular index extraction bounded by `M`. -/
@[expose] def execModIdx (M : ℕ) (vBits : List Bool) : ℕ :=
  min M (binaryValue vBits % M)

private lemma execModIdx_eq {K M : ℕ} (hM : 0 < M) (v : BitString K) :
    execModIdx M (List.ofFn v) = (modIdx hM v).val := by
  simp [execModIdx, modIdx, Nat.min_eq_right (Nat.mod_lt _ hM).le]

/-- Executable empirical histogram count for tag bucket `t`. -/
@[expose] def execPiHat {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) (cBits : List Bool) (t : ℕ) : ℕ :=
  let n := sizeOf a
  let q := dat.q n; let m := dat.m n; let P := dat.P n
  let ki := paramKi q P; let npi := paramNpi q P
  (List.range npi).countP fun k =>
    let row := listRow (ki + m) k cBits
    let i := execModIdx q (row.take ki)
    let r := row.drop ki
    let ys := dat.Q (a, i, r)
    dat.isNonTrivial (a, ys) && decide (dat.tagOf (a, ys) = t)

private lemma execPiHat_eq {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) (w : List Bool) (t : Fin (dat.spec a).P) :
    execPiHat dat a w t.val = piHatNum (dat.spec a)
      (unpackCoins (dat.spec a).q (dat.spec a).m (dat.spec a).P w).piTrials t := by
  let spec := dat.spec a
  let pred : Fin (paramNpi spec.q spec.P) → Bool := fun k =>
    let row := listRow (paramKi spec.q spec.P + spec.m) k.val w
    let i := modIdx (dat.q_pos (sizeOf a))
      (BitString.ofList (paramKi spec.q spec.P) (row.take (paramKi spec.q spec.P)))
    let r := List.ofFn (BitString.ofList spec.m (row.drop (paramKi spec.q spec.P)))
    let ys := dat.Q (a, i.val, r)
    dat.isNonTrivial (a, ys) && decide (dat.tagOf (a, ys) = t.val)
  have hcard : (Finset.univ.filter fun k : Fin (paramNpi spec.q spec.P) => pred k = true).card =
      piHatNum spec (unpackCoins spec.q spec.m spec.P w).piTrials t := by
    dsimp only [piHatNum, SpecFamilyData.spec, unpackCoins, unpackPiIdx, unpackPiRand]
    refine Finset.card_bij (fun k _ => k) (fun k hk => ?_) (fun _ _ _ _ h => h) (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred, Bool.and_eq_true,
        decide_eq_true_eq] at hk ⊢
      exact ⟨hk.1, Fin.ext hk.2⟩
    · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk.1, congrArg Fin.val hk.2⟩
  rw [← hcard, card_filter_fin_eq_countP_range]; dsimp only [execPiHat]
  refine List.countP_congr fun k hk => ?_
  have hkn := List.mem_range.mp hk
  have htake : (listRow (paramKi spec.q spec.P + spec.m) k w).take (paramKi spec.q spec.P) =
      List.ofFn (BitString.ofList (paramKi spec.q spec.P)
        ((listRow (paramKi spec.q spec.P + spec.m) k w).take (paramKi spec.q spec.P))) :=
    (BitString.ofFn_ofList (by simp [length_listRow])).symm
  have hdrop : (listRow (paramKi spec.q spec.P + spec.m) k w).drop (paramKi spec.q spec.P) =
      List.ofFn (BitString.ofList spec.m
        ((listRow (paramKi spec.q spec.P + spec.m) k w).drop (paramKi spec.q spec.P))) :=
    (BitString.ofFn_ofList (by simp [length_listRow])).symm
  simp only [pred]
  have hkn' : k < paramNpi spec.q spec.P := hkn
  simp only [hkn', ↓reduceDIte]
  conv_lhs =>
    rw [show dat.q (sizeOf a) = spec.q from rfl, show dat.m (sizeOf a) = spec.m from rfl,
      show dat.P (sizeOf a) = spec.P from rfl, htake, hdrop, execModIdx_eq spec.hq]
  rfl

/-- Executable table of empirical histogram counts across all tag buckets. -/
@[expose] def execPiHatTable {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) (cBits : List Bool) : List ℕ :=
  (List.range (dat.P (sizeOf a))).map (execPiHat dat a cBits)

private lemma execPiHatTable_getD {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) (w : List Bool) (t : Fin (dat.spec a).P) :
    (execPiHatTable dat a w).getD t.val 0 = piHatNum (dat.spec a)
      (unpackCoins (dat.spec a).q (dat.spec a).m (dat.spec a).P w).piTrials t := by
  dsimp only [execPiHatTable]
  have ht : t.val < dat.P (sizeOf a) := t.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  exact execPiHat_eq dat a w t

/-- Executable log-size term computed from an empirical tag histogram count. -/
@[expose] def execLogTermFromCount (q m P piHatT : ℕ) : ℕ :=
  let npi := paramNpi q P
  let piTilde := max (5000 * q * P * piHatT) npi
  Nat.log 2 (piTilde * 2 ^ m / (5000 * P * npi))

/-- Executable active hash output length `ℓ` for query `ys` and band offset `j`. -/
@[expose] def execEllNat {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) (piHatTable : List ℕ) (j : ℕ) (ys : List Bool × ℕ) : ℕ :=
  let n := sizeOf a
  let q := dat.q n; let m := dat.m n; let P := dat.P n
  let t := dat.tagOf (a, ys)
  let lt := execLogTermFromCount q m P (piHatTable.getD t 0)
  lt - (dat.bWeight (a, t) + (2 * j + 1) * paramB q + 2)

/-- Executable active-band predicate for query `ys` and band offset `j`. -/
@[expose] def execIsActive {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) (piHatTable : List ℕ) (j : ℕ) (ys : List Bool × ℕ) : Bool :=
  let n := sizeOf a
  let q := dat.q n; let m := dat.m n; let P := dat.P n
  let t := dat.tagOf (a, ys)
  let lt := execLogTermFromCount q m P (piHatTable.getD t 0)
  dat.isNonTrivial (a, ys) && decide (dat.bWeight (a, t) + (2 * j + 1) * paramB q + 3 ≤ lt)

private lemma execLogTerm_piHatTable_eq {α : Type} {sizeOf : α → ℕ}
    (dat : SpecFamilyData α sizeOf) (a : α) (w : List Bool) (ys : List Bool × ℕ) :
    execLogTermFromCount (dat.q (sizeOf a)) (dat.m (sizeOf a)) (dat.P (sizeOf a))
        ((execPiHatTable dat a w).getD (dat.tagOf (a, ys)) 0) =
      logTermOfHat (dat.spec a) (piHatNum (dat.spec a)
        (unpackCoins (dat.spec a).q (dat.spec a).m (dat.spec a).P w).piTrials)
        ((dat.spec a).tagOf ys) := by
  have hget := execPiHatTable_getD dat a w ⟨dat.tagOf (a, ys), dat.tagOf_lt a ys⟩
  rw [show (dat.spec a).tagOf ys = ⟨dat.tagOf (a, ys), dat.tagOf_lt a ys⟩ from rfl, hget]
  rfl

private lemma execEllNat_eq_aux (L B jv P : ℕ) :
    L - (B + (2 * jv + 1) * P + 2) =
      ((L : ℤ) - B - (2 * (jv : ℤ) + 1) * P - 2).toNat := by
  have hcast : ((B + (2 * jv + 1) * P + 2 : ℕ) : ℤ) =
      (B : ℤ) + (2 * (jv : ℤ) + 1) * (P : ℤ) + 2 := by
    push_cast; ring
  omega

private lemma execIsActive_eq_aux (L B jv P : ℕ) :
    B + (2 * jv + 1) * P + 3 ≤ L ↔
      (1 : ℤ) ≤ (L : ℤ) - B - (2 * (jv : ℤ) + 1) * P - 2 := by
  have hcast : ((B + (2 * jv + 1) * P + 3 : ℕ) : ℤ) =
      (B : ℤ) + (2 * (jv : ℤ) + 1) * (P : ℤ) + 3 := by
    push_cast; ring
  omega

private lemma execEllNat_eq {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) (w : List Bool) (ys : List Bool × ℕ) :
    let spec := dat.spec a; let c := unpackCoins spec.q spec.m spec.P w
    let j := modIdx (paramR_pos spec.hq) c.jCoin
    execEllNat dat a (execPiHatTable dat a w) j.val ys =
      ellNat spec c.piTrials j (spec.tagOf ys) := by
  dsimp only [execEllNat, ellNat, ellNatOfHat, ellOfHat]
  rw [execLogTerm_piHatTable_eq dat a w ys]
  have hb : dat.bWeight (a, dat.tagOf (a, ys)) = (dat.spec a).bWeight ((dat.spec a).tagOf ys) := rfl
  have hq : dat.q (sizeOf a) = (dat.spec a).q := rfl
  rw [hb]; conv_lhs => rw [hq]
  exact execEllNat_eq_aux _ _ _ _

private lemma execIsActive_eq {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) (w : List Bool) (ys : List Bool × ℕ) :
    let spec := dat.spec a; let c := unpackCoins spec.q spec.m spec.P w
    let j := modIdx (paramR_pos spec.hq) c.jCoin
    execIsActive dat a (execPiHatTable dat a w) j.val ys = isActive spec c.piTrials j ys := by
  dsimp only [execIsActive, isActive, isActiveOfHat]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [ellOfHat]
  rw [execLogTerm_piHatTable_eq dat a w ys]
  have hb : dat.bWeight (a, dat.tagOf (a, ys)) = (dat.spec a).bWeight ((dat.spec a).tagOf ys) := rfl
  have hq : dat.q (sizeOf a) = (dat.spec a).q := rfl
  have hnt : dat.isNonTrivial (a, ys) = (dat.spec a).isNonTrivial ys := rfl
  rw [hnt, hb]; conv_lhs => rw [hq]
  exact and_congr_right fun _ => execIsActive_eq_aux _ _ _ _

/-- Executable fixed-width encoder for an active `(query, hashSeed, hashTarget)` triple. -/
@[expose] def execActiveEntry (q m Ymax Smax L Mtot : ℕ) (ys : List Bool × ℕ)
    (Hb ub : List Bool) : List Bool :=
  let kw := Nat.clog 2 (Ymax + 1); let ks := Nat.clog 2 (Smax + 1)
  let hTake := Hb.take (L + Mtot - 1)
  let uTake := ub.take L
  [true] ++ binPadEncode kw ys.1.length ++ (ys.1 ++ List.replicate (Ymax - ys.1.length) false) ++
    binPadEncode ks ys.2 ++ (hTake ++ List.replicate (paramWH q m - hTake.length) false) ++
    (uTake ++ List.replicate (paramWu q m - uTake.length) false)

/-- Executable fixed-width list embedding of `(i, r)`. -/
@[expose] def execEmbedIdxList (q m i : ℕ) (r : List Bool) : List Bool :=
  true :: binPadEncode (Nat.clog 2 q) i ++ r.take m

private lemma execEmbedIdxList_eq {q m : ℕ} (i : Fin q) (r : BitString m) :
    execEmbedIdxList q m i.val (List.ofFn r) = embedIdxList q m i r := by
  have hi : i.val < 2 ^ Nat.clog 2 q := lt_of_lt_of_le i.isLt (Nat.le_pow_clog Nat.one_lt_two q)
  simp [execEmbedIdxList, embedIdxList, binPadEncode, ← binaryWord_reverse_eq_lowBits hi]

/-! ### Context, `execMsg`, `execDec`, and exact agreement proofs -/

/-- Bundled verifier precomputation context for executable protocol evaluation. -/
structure MsgCtx (α : Type) where
  /-- Input instance `a`. -/
  inp : α
  /-- Raw coin-tape prefix. -/
  coins : List Bool
  /-- Precomputed empirical tag histogram table. -/
  piTab : List ℕ
  /-- Selected band offset `j`. -/
  band : ℕ

/-- Construct `MsgCtx` from `(a, coinBits)`. -/
@[expose] def mkMsgCtx {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (p : α × List Bool) : MsgCtx α :=
  let n := sizeOf p.1
  let q := dat.q n; let m := dat.m n; let P := dat.P n
  let piTab := execPiHatTable dat p.1 p.2
  let rawJ := (p.2.drop (paramNpi q P * (paramKi q P + m))).take (paramKj q)
  ⟨p.1, p.2, piTab, execModIdx (paramR q) rawJ⟩

/-- Executable serialized Batch A message entry for flat index `idx`. -/
@[expose] def execMsgAEntry {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (ctx : MsgCtx α) (idx : ℕ) : List Bool :=
  let a := ctx.inp; let cBits := ctx.coins; let piTab := ctx.piTab; let j := ctx.band
  let n := sizeOf a
  let q := dat.q n; let m := dat.m n; let P := dat.P n
  let Ymax := dat.yMax n; let Smax := dat.sMax n
  let aIdx := idx / q; let i := idx % q
  let rA := (unpackARow q m P cBits aIdx).take m
  let ys := dat.Q (a, i, rA)
  if execIsActive dat a piTab j ys then
    let L := execEllNat dat a piTab j ys
    let rowHU := listRow (paramWH q m + paramWu q m) i ((unpackARow q m P cBits aIdx).drop m)
    execActiveEntry q m Ymax Smax L (paramMtot q m) ys (rowHU.take (paramWH q m))
      (rowHU.drop (paramWH q m))
  else List.replicate (optWidth q m Ymax Smax) false

/-- Executable serialized Batch B message entry for trial `b`. -/
@[expose] def execMsgBEntry {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (ctx : MsgCtx α) (b : ℕ) : List Bool :=
  let a := ctx.inp; let cBits := ctx.coins; let piTab := ctx.piTab; let j := ctx.band
  let n := sizeOf a
  let q := dat.q n; let m := dat.m n; let P := dat.P n
  let Ymax := dat.yMax n; let Smax := dat.sMax n
  let row := unpackBRow q m P cBits b
  let ib := execModIdx q (row.take (paramKi q P))
  let rb := (row.drop (paramKi q P)).take m
  let ys := dat.Q (a, ib, rb)
  if execIsActive dat a piTab j ys then
    let L := execEllNat dat a piTab j ys
    let hb := row.drop (paramKi q P + m)
    let ub := toeplitzMulList L (paramMtot q m) (hb.take (L + paramMtot q m - 1))
      (execEmbedIdxList q m ib rb)
    execActiveEntry q m Ymax Smax L (paramMtot q m) ys hb ub
  else List.replicate (optWidth q m Ymax Smax) false

/-- Executable first-message function compiling `msg1OfCoins` over raw bit tapes. -/
@[expose] def execMsg {α : Type} {sizeOf : α → ℕ}
    (dat : SpecFamilyData α sizeOf) : α × List Bool × ℕ × List Bool → List Bool
  | (a, cBits, _, _) =>
    let n := sizeOf a
    let q := dat.q n; let P := dat.P n
    let ctx := mkMsgCtx dat (a, cBits)
    let kpi := Nat.clog 2 (paramNpi q P + 1); let kj := Nat.clog 2 (paramR q)
    ((List.range P).flatMap fun t => binPadEncode kpi (ctx.piTab.getD t 0)) ++
    binPadEncode kj ctx.band ++
    ((List.range (paramNA q * q)).flatMap (execMsgAEntry dat ctx)) ++
    ((List.range (paramNB q)).flatMap (execMsgBEntry dat ctx))

/-- Executable verified answer bit `tildeA` for Batch A coordinate `(a', i)`. -/
@[expose] def execTildeABit {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (ctx : MsgCtx α) (m2Bits : List Bool) (a' i : ℕ) : Bool :=
  let a := ctx.inp; let cBits := ctx.coins; let piTab := ctx.piTab; let j := ctx.band
  let n := sizeOf a
  let q := dat.q n; let m := dat.m n; let P := dat.P n
  let kq := Nat.clog 2 q; let na := paramNA q
  let rA := (unpackARow q m P cBits a').take m
  let ys := dat.Q (a, i, rA)
  if execIsActive dat a piTab j ys then
    let aHat := m2Bits.getD (a' * q + i) false
    let witRow := listRow (kq + m) (a' * q + i) (m2Bits.drop (na * q))
    let iv := min (2 * q) (binaryValue (witRow.take kq))
    let iWit := if iv < q then iv else 0
    let rWit := witRow.drop kq
    let L := execEllNat dat a piTab j ys
    let rowHU := listRow (paramWH q m + paramWu q m) i ((unpackARow q m P cBits a').drop m)
    let hTake := (rowHU.take (paramWH q m)).take (L + paramMtot q m - 1)
    let uTake := (rowHU.drop (paramWH q m)).take L
    let uWit := toeplitzMulList L (paramMtot q m) hTake (execEmbedIdxList q m iWit rWit)
    aHat && decide (dat.Q (a, iWit, rWit) = ys) && decide (uWit = uTake)
  else dat.smallAns (a, ys)

/-- Executable Batch A monotone-linear score for trial `a'`. -/
@[expose] def execScoreA {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (ctx : MsgCtx α) (m2Bits : List Bool) (a' : ℕ) : ℕ :=
  let a := ctx.inp; let cBits := ctx.coins
  let n := sizeOf a
  let q := dat.q n; let m := dat.m n; let P := dat.P n
  let rA := (unpackARow q m P cBits a').take m
  let aVec := (List.range q).map (execTildeABit dat ctx m2Bits a')
  (dat.F (a, rA, aVec)).toNat + aVec.count true

/-- Executable Batch B preimage-verification bit `zB` for challenge `b`. -/
@[expose] def execZB {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (ctx : MsgCtx α) (m2Bits : List Bool) (b : ℕ) : Bool :=
  let a := ctx.inp; let cBits := ctx.coins; let piTab := ctx.piTab; let j := ctx.band
  let n := sizeOf a
  let q := dat.q n; let m := dat.m n; let P := dat.P n
  let kq := Nat.clog 2 q; let na := paramNA q
  let row := unpackBRow q m P cBits b
  let ib := execModIdx q (row.take (paramKi q P))
  let rb := (row.drop (paramKi q P)).take m
  let ys := dat.Q (a, ib, rb)
  if execIsActive dat a piTab j ys then
    let bRow := listRow (kq + m) b ((m2Bits.drop (na * q)).drop (na * q * (kq + m)))
    let iv := min (2 * q) (binaryValue (bRow.take kq))
    let iGuess := if iv < q then iv else 0
    let rGuess := bRow.drop kq
    decide (iGuess = ib) && decide (rGuess = rb)
  else !(dat.smallAns (a, ys))

/-- Executable decision predicate compiling `verifierAccepts` against a `msg1Bnd` slice offset.
-/
@[expose] def execDec {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (msg1Bnd : ℕ → ℕ) : α × List Bool × List Bool → Bool
  | (a, cBits, tBits) =>
    let n := sizeOf a
    let q := dat.q n
    let m2Bits := tBits.drop (msg1Bnd n)
    let ctx := mkMsgCtx dat (a, cBits)
    let na := paramNA q; let nb := paramNB q
    let muA := (List.range na).foldl (fun acc a' => acc + execScoreA dat ctx m2Bits a') 0
    let muB := (List.range nb).countP (execZB dat ctx m2Bits)
    decide (na * nb + 2 * q * na * nb ≤ 2 * nb * muA + 2 * q * na * muB)

private lemma mkMsgCtx_eq {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) {ρ : ℕ} (hρ : coinLen (dat.spec a).q (dat.spec a).m (dat.spec a).P ≤ ρ)
    (w : BitString ρ) :
    let spec := dat.spec a
    let c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
    mkMsgCtx dat (a, List.ofFn w) =
      ⟨a, List.ofFn w, execPiHatTable dat a (List.ofFn w),
        (modIdx (paramR_pos spec.hq) c.jCoin).val⟩ := by
  intro spec c
  have htake : ((List.ofFn w).drop (paramNpi spec.q spec.P * (paramKi spec.q spec.P + spec.m))).take
      (paramKj spec.q) = List.ofFn (unpackJCoin spec.q spec.m spec.P (List.ofFn w)) := by
    refine (BitString.ofFn_ofList ?_).symm
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    have hρ' : coinLen spec.q spec.m spec.P ≤ ρ := hρ
    dsimp only [coinLen] at hρ'; omega
  dsimp only [mkMsgCtx]
  rw [show dat.q (sizeOf a) = spec.q from rfl, show dat.m (sizeOf a) = spec.m from rfl,
    show dat.P (sizeOf a) = spec.P from rfl, htake, execModIdx_eq (paramR_pos spec.hq) _]
  rfl

private lemma unpackARow_rand_eq (spec : InstanceSpec) (w : List Bool)
    (aIdx : Fin (paramNA spec.q)) :
    (unpackARow spec.q spec.m spec.P w aIdx.val).take spec.m =
      List.ofFn ((unpackCoins spec.q spec.m spec.P w).aTrials aIdx).rand :=
  (BitString.ofFn_ofList (by simp [unpackARow, length_listRow])).symm

private lemma unpackARow_hashSeed_eq (spec : InstanceSpec) (w : List Bool)
    (aIdx : Fin (paramNA spec.q)) (iIdx : Fin spec.q) :
    ((listRow (paramWH spec.q spec.m + paramWu spec.q spec.m) iIdx.val
      ((unpackARow spec.q spec.m spec.P w aIdx.val).drop spec.m)).take (paramWH spec.q spec.m)) =
      List.ofFn (((unpackCoins spec.q spec.m spec.P w).aTrials aIdx).hashSeeds iIdx) :=
  (BitString.ofFn_ofList (by simp [length_listRow])).symm

private lemma unpackARow_hashTarget_eq (spec : InstanceSpec) (w : List Bool)
    (aIdx : Fin (paramNA spec.q)) (iIdx : Fin spec.q) :
    ((listRow (paramWH spec.q spec.m + paramWu spec.q spec.m) iIdx.val
      ((unpackARow spec.q spec.m spec.P w aIdx.val).drop spec.m)).drop (paramWH spec.q spec.m)) =
      List.ofFn (((unpackCoins spec.q spec.m spec.P w).aTrials aIdx).hashTargets iIdx) :=
  (BitString.ofFn_ofList (by simp [length_listRow])).symm

private lemma take_hashSeeds_eq (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (aIdx : Fin (paramNA spec.q)) (iIdx : Fin spec.q) :
    let j := modIdx (paramR_pos spec.hq) c.jCoin
    let t := spec.tagOf (spec.Q iIdx (c.aTrials aIdx).rand)
    (List.ofFn ((c.aTrials aIdx).hashSeeds iIdx)).take
        (ellNat spec c.piTrials j t + paramMtot spec.q spec.m - 1) =
      List.ofFn (takeBits (ellNat_seed_le_WH spec c.piTrials j t)
        ((c.aTrials aIdx).hashSeeds iIdx)) := by
  intro j t
  have hle := ellNat_seed_le_WH spec c.piTrials j t
  have hpos := paramMtot_pos spec.q spec.m
  exact List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega)
    fun _ _ _ => by simp [takeBits]

private lemma take_hashTargets_eq (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (aIdx : Fin (paramNA spec.q)) (iIdx : Fin spec.q) :
    let j := modIdx (paramR_pos spec.hq) c.jCoin
    let t := spec.tagOf (spec.Q iIdx (c.aTrials aIdx).rand)
    (List.ofFn ((c.aTrials aIdx).hashTargets iIdx)).take (ellNat spec c.piTrials j t) =
      List.ofFn (takeBits (ellNat_le_Wu spec c.piTrials j t)
        ((c.aTrials aIdx).hashTargets iIdx)) := by
  intro j t
  have hle := ellNat_le_Wu spec c.piTrials j t
  exact List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega)
    fun _ _ _ => by simp [takeBits]

private lemma unpackBRow_parts_eq (spec : InstanceSpec) (w : List Bool)
    (b : Fin (paramNB spec.q)) :
    let c := unpackCoins spec.q spec.m spec.P w
    let row := unpackBRow spec.q spec.m spec.P w b.val
    execModIdx spec.q (row.take (paramKi spec.q spec.P)) = (modIdx spec.hq (c.bTrials b).idx).val ∧
      (row.drop (paramKi spec.q spec.P)).take spec.m = List.ofFn (c.bTrials b).rand ∧
      row.drop (paramKi spec.q spec.P + spec.m) = List.ofFn (c.bTrials b).hashSeed := by
  intro c row
  have hlen : row.length = paramKi spec.q spec.P + spec.m + paramWH spec.q spec.m :=
    length_listRow _ _ _
  have hib : row.take (paramKi spec.q spec.P) = List.ofFn (c.bTrials b).idx :=
    (BitString.ofFn_ofList (by simp only [List.length_take, hlen]; omega)).symm
  have hrb : (row.drop (paramKi spec.q spec.P)).take spec.m = List.ofFn (c.bTrials b).rand :=
    (BitString.ofFn_ofList (by simp only [List.length_take, List.length_drop, hlen]; omega)).symm
  have hseed : row.drop (paramKi spec.q spec.P + spec.m) = List.ofFn (c.bTrials b).hashSeed :=
    (BitString.ofFn_ofList (by simp only [List.length_drop, hlen]; omega)).symm
  exact ⟨by rw [hib, execModIdx_eq], hrb, hseed⟩

private lemma execMsgAEntry_eq {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) {ρ : ℕ} (hρ : coinLen (dat.spec a).q (dat.spec a).m (dat.spec a).P ≤ ρ)
    (w : BitString ρ) (idx : ℕ) (hdiv : idx / (dat.spec a).q < paramNA (dat.spec a).q) :
    let spec := dat.spec a
    let c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
    execMsgAEntry dat (mkMsgCtx dat (a, List.ofFn w)) idx =
      encodeOpt spec.q spec.m (dat.yMax (sizeOf a)) (dat.sMax (sizeOf a))
        ((msg1OfCoins spec c).aActive ⟨idx / spec.q, hdiv⟩
          ⟨idx % spec.q, Nat.mod_lt _ spec.hq⟩) := by
  intro spec c
  set aIdx : Fin (paramNA spec.q) := ⟨idx / spec.q, hdiv⟩
  set iIdx : Fin spec.q := ⟨idx % spec.q, Nat.mod_lt _ spec.hq⟩
  have hrA := unpackARow_rand_eq spec (List.ofFn w) aIdx
  have hQ : dat.Q (a, iIdx.val, List.ofFn
      ((unpackCoins spec.q spec.m spec.P (List.ofFn w)).aTrials aIdx).rand) =
      spec.Q iIdx (c.aTrials aIdx).rand := rfl
  rw [mkMsgCtx_eq dat a hρ w]
  dsimp only [execMsgAEntry]
  conv_lhs =>
    simp only [show dat.q (sizeOf a) = spec.q from rfl, show dat.m (sizeOf a) = spec.m from rfl,
      show dat.P (sizeOf a) = spec.P from rfl, hrA, hQ,
      show idx / spec.q = aIdx.val from rfl, show idx % spec.q = iIdx.val from rfl]
  rw [execIsActive_eq dat a (List.ofFn w) (spec.Q iIdx (c.aTrials aIdx).rand),
    execEllNat_eq dat a (List.ofFn w) (spec.Q iIdx (c.aTrials aIdx).rand)]
  dsimp only [msg1OfCoins]; split_ifs
  · dsimp only [execActiveEntry, encodeOpt]
    rw [unpackARow_hashSeed_eq spec (List.ofFn w) aIdx iIdx,
      unpackARow_hashTarget_eq spec (List.ofFn w) aIdx iIdx,
      take_hashSeeds_eq spec c aIdx iIdx, take_hashTargets_eq spec c aIdx iIdx]
  · rfl

private lemma execMsgBEntry_eq {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) {ρ : ℕ} (hρ : coinLen (dat.spec a).q (dat.spec a).m (dat.spec a).P ≤ ρ)
    (w : BitString ρ) (b : ℕ) (hb : b < paramNB (dat.spec a).q) :
    let spec := dat.spec a
    let c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
    execMsgBEntry dat (mkMsgCtx dat (a, List.ofFn w)) b =
      encodeOpt spec.q spec.m (dat.yMax (sizeOf a)) (dat.sMax (sizeOf a))
        ((msg1OfCoins spec c).bActive ⟨b, hb⟩) := by
  intro spec c
  set bIdx : Fin (paramNB spec.q) := ⟨b, hb⟩
  obtain ⟨hib, hrb, hseed⟩ := unpackBRow_parts_eq spec (List.ofFn w) bIdx
  have hQ : dat.Q (a,
      (modIdx spec.hq ((unpackCoins spec.q spec.m spec.P (List.ofFn w)).bTrials bIdx).idx).val,
      List.ofFn ((unpackCoins spec.q spec.m spec.P (List.ofFn w)).bTrials bIdx).rand) =
      spec.Q (modIdx spec.hq (c.bTrials bIdx).idx) (c.bTrials bIdx).rand := rfl
  rw [mkMsgCtx_eq dat a hρ w]
  dsimp only [execMsgBEntry]
  conv_lhs =>
    simp only [show dat.q (sizeOf a) = spec.q from rfl, show dat.m (sizeOf a) = spec.m from rfl,
      show dat.P (sizeOf a) = spec.P from rfl, show b = bIdx.val from rfl, hib, hrb, hseed, hQ]
  rw [execIsActive_eq dat a (List.ofFn w)
      (spec.Q (modIdx spec.hq (c.bTrials bIdx).idx) (c.bTrials bIdx).rand),
    execEllNat_eq dat a (List.ofFn w)
      (spec.Q (modIdx spec.hq (c.bTrials bIdx).idx) (c.bTrials bIdx).rand)]
  dsimp only [msg1OfCoins]
  change (if isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.Q (modIdx spec.hq (c.bTrials bIdx).idx) (c.bTrials bIdx).rand) = true then _ else _) = _
  split_ifs
  · let ysB := spec.Q (modIdx spec.hq (c.bTrials bIdx).idx) (c.bTrials bIdx).rand
    let L := ellNat spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin) (spec.tagOf ysB)
    have htakeSeed : (List.ofFn (c.bTrials bIdx).hashSeed).take
        (L + paramMtot spec.q spec.m - 1) = List.ofFn (takeBits
        (ellNat_seed_le_WH spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
          (spec.tagOf ysB)) (c.bTrials bIdx).hashSeed) := by
      have hle := ellNat_seed_le_WH spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
        (spec.tagOf ysB)
      have hpos := paramMtot_pos spec.q spec.m
      exact List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega)
        fun _ _ _ => by simp [takeBits]
    dsimp only [execActiveEntry, encodeOpt]
    rw [htakeSeed, execEmbedIdxList_eq,
      (ofFn_embedIdx (modIdx spec.hq (c.bTrials bIdx).idx) (c.bTrials bIdx).rand).symm]
    change _ ++ _ ++ _ ++ _ ++ _ ++
      ((toeplitzMulList L (paramMtot spec.q spec.m) (List.ofFn _) (List.ofFn _)).take L ++
        List.replicate (paramWu spec.q spec.m - _) false) = _
    rw [toeplitzMulList_eq_ofFn, List.take_of_length_le (by rw [List.length_ofFn])]
  · rfl

/-- `execMsg` equals `serializeMsg1` on `msg1OfCoins` for any padded coin tape `w`. -/
lemma execMsg_eq_serializeMsg1 {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) {ρ : ℕ} (hρ : coinLen (dat.spec a).q (dat.spec a).m (dat.spec a).P ≤ ρ)
    (w : BitString ρ) (j : ℕ) (p : List Bool) :
    let spec := dat.spec a
    let c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
    execMsg dat (a, List.ofFn w, j, p) =
      serializeMsg1 spec (dat.yMax (sizeOf a)) (dat.sMax (sizeOf a)) (msg1OfCoins spec c) := by
  intro spec c
  dsimp only [execMsg, serializeMsg1]
  rw [show dat.q (sizeOf a) = spec.q from rfl, show dat.P (sizeOf a) = spec.P from rfl]
  congr 1
  · congr 1
    · congr 1
      · rw [mkMsgCtx_eq dat a hρ w]
        refine List.flatMap_congr fun t ht => ?_
        have hlt := List.mem_range.mp ht
        rw [execPiHatTable_getD dat a (List.ofFn w) ⟨t, hlt⟩]
        simp only [hlt, ↓reduceDIte]
        exact congrArg (binPadEncode _) rfl
      · rw [mkMsgCtx_eq dat a hρ w]; rfl
    · refine List.flatMap_congr fun idx hidx => ?_
      have hdiv : idx / spec.q < paramNA spec.q :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hidx)
      simp only [hdiv, ↓reduceDIte]
      exact execMsgAEntry_eq dat a hρ w idx hdiv
  · refine List.flatMap_congr fun b hb => ?_
    have hblt := List.mem_range.mp hb
    simp only [hblt, ↓reduceDIte]
    exact execMsgBEntry_eq dat a hρ w b hblt

private lemma count_true_ofFn {q : ℕ} (f : Fin q → Bool) :
    (List.ofFn f).count true = ∑ i : Fin q, (f i).toNat := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih fun i => f i.succ]
    cases f 0 <;> simp [Nat.add_comm]

private lemma execTildeABit_eq {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) {ρ : ℕ} (hρ : coinLen (dat.spec a).q (dat.spec a).m (dat.spec a).P ≤ ρ)
    (w : BitString ρ) (m2 : List Bool) (a' : Fin (paramNA (dat.spec a).q))
    (i : Fin (dat.spec a).q) :
    let spec := dat.spec a; let c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
    execTildeABit dat (mkMsgCtx dat (a, List.ofFn w)) m2 a'.val i.val =
      tildeA spec c (deserializeMsg2 spec.q spec.m spec.hq m2) a' i := by
  intro spec c
  set decM2 := deserializeMsg2 spec.q spec.m spec.hq m2
  have hrA := unpackARow_rand_eq spec (List.ofFn w) a'
  have hQ : dat.Q (a, i.val,
      List.ofFn ((unpackCoins spec.q spec.m spec.P (List.ofFn w)).aTrials a').rand) =
      spec.Q i (c.aTrials a').rand := rfl
  rw [mkMsgCtx_eq dat a hρ w]
  dsimp only [execTildeABit]
  conv_lhs =>
    simp only [show dat.q (sizeOf a) = spec.q from rfl, show dat.m (sizeOf a) = spec.m from rfl,
      show dat.P (sizeOf a) = spec.P from rfl, hrA, hQ]
  rw [execIsActive_eq dat a (List.ofFn w) (spec.Q i (c.aTrials a').rand),
    execEllNat_eq dat a (List.ofFn w) (spec.Q i (c.aTrials a').rand)]
  change (if isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
        (spec.Q i (c.aTrials a').rand) = true then _ else _) = _
  by_cases hact : isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.Q i (c.aTrials a').rand) = true
  · simp only [hact, ↓reduceIte, tildeA]
    set rowW := listRow (Nat.clog 2 spec.q + spec.m) (a'.val * spec.q + i.val)
      (m2.drop (paramNA spec.q * spec.q))
    have hrW : rowW.drop (Nat.clog 2 spec.q) = List.ofFn (decM2.aWit a' i).2 :=
      (BitString.ofFn_ofList (by simp [rowW, length_listRow])).symm
    have hiW : (if min (2 * spec.q) (binaryValue (rowW.take (Nat.clog 2 spec.q))) < spec.q then
          min (2 * spec.q) (binaryValue (rowW.take (Nat.clog 2 spec.q))) else 0) =
        (decM2.aWit a' i).1.val := by
      dsimp only [decM2, deserializeMsg2, rowW]; split_ifs <;> simp
    rw [unpackARow_hashSeed_eq spec (List.ofFn w) a' i,
      unpackARow_hashTarget_eq spec (List.ofFn w) a' i,
      take_hashSeeds_eq spec c a' i, take_hashTargets_eq spec c a' i,
      hiW, hrW, execEmbedIdxList_eq,
      (ofFn_embedIdx (decM2.aWit a' i).1 (decM2.aWit a' i).2).symm]
    change (_ && decide ((_ : List Bool × ℕ) = _) &&
      decide (toeplitzMulList _ (paramMtot spec.q spec.m) (List.ofFn _) (List.ofFn _) =
        (List.ofFn _ : List Bool))) = _
    rw [toeplitzMulList_eq_ofFn, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [List.ofFn_inj]
    rfl
  · simp only [hact, Bool.false_eq_true, ↓reduceIte, tildeA]; rfl

private lemma execScoreA_eq {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) {ρ : ℕ} (hρ : coinLen (dat.spec a).q (dat.spec a).m (dat.spec a).P ≤ ρ)
    (w : BitString ρ) (m2 : List Bool) (a' : Fin (paramNA (dat.spec a).q)) :
    let spec := dat.spec a; let c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
    execScoreA dat (mkMsgCtx dat (a, List.ofFn w)) m2 a'.val =
      monotoneLinear spec.q (spec.F (c.aTrials a').rand)
        (tildeA spec c (deserializeMsg2 spec.q spec.m spec.hq m2) a') := by
  intro spec c
  have hrA := unpackARow_rand_eq spec (List.ofFn w) a'
  have hvec : (List.range spec.q).map
      (execTildeABit dat (mkMsgCtx dat (a, List.ofFn w)) m2 a'.val) =
      List.ofFn (tildeA spec c (deserializeMsg2 spec.q spec.m spec.hq m2) a') :=
    List.ext_getElem (by simp) fun i hi _ => by
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact execTildeABit_eq dat a hρ w m2 a' ⟨i, hi⟩
  rw [mkMsgCtx_eq dat a hρ w] at hvec ⊢
  dsimp only [execScoreA]
  conv_lhs =>
    simp only [show dat.q (sizeOf a) = spec.q from rfl, show dat.m (sizeOf a) = spec.m from rfl,
      show dat.P (sizeOf a) = spec.P from rfl, hrA, hvec]
  dsimp only [monotoneLinear, SpecFamilyData.spec, spec, c]; rw [count_true_ofFn]

private lemma execZB_eq {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (a : α) {ρ : ℕ} (hρ : coinLen (dat.spec a).q (dat.spec a).m (dat.spec a).P ≤ ρ)
    (w : BitString ρ) (m2 : List Bool) (b : Fin (paramNB (dat.spec a).q)) :
    let spec := dat.spec a; let c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
    execZB dat (mkMsgCtx dat (a, List.ofFn w)) m2 b.val =
      zB spec c (deserializeMsg2 spec.q spec.m spec.hq m2) b := by
  intro spec c
  set decM2 := deserializeMsg2 spec.q spec.m spec.hq m2
  obtain ⟨hib, hrb, _⟩ := unpackBRow_parts_eq spec (List.ofFn w) b
  have hQ : dat.Q (a,
      (modIdx spec.hq ((unpackCoins spec.q spec.m spec.P (List.ofFn w)).bTrials b).idx).val,
      List.ofFn ((unpackCoins spec.q spec.m spec.P (List.ofFn w)).bTrials b).rand) =
      spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand := rfl
  rw [mkMsgCtx_eq dat a hρ w]
  dsimp only [execZB]
  conv_lhs =>
    simp only [show dat.q (sizeOf a) = spec.q from rfl, show dat.m (sizeOf a) = spec.m from rfl,
      show dat.P (sizeOf a) = spec.P from rfl, hib, hrb, hQ]
  rw [execIsActive_eq dat a (List.ofFn w)
      (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand)]
  change (if isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
        (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand) = true then _ else _) = _
  by_cases hact : isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand) = true
  · simp only [hact, ↓reduceIte, zB]
    set bRow := listRow (Nat.clog 2 spec.q + spec.m) b.val
      ((m2.drop (paramNA spec.q * spec.q)).drop
        (paramNA spec.q * spec.q * (Nat.clog 2 spec.q + spec.m)))
    have hrG : bRow.drop (Nat.clog 2 spec.q) = List.ofFn (decM2.bGuess b).2 :=
      (BitString.ofFn_ofList (by simp [bRow, length_listRow])).symm
    have hiG : (if min (2 * spec.q) (binaryValue (bRow.take (Nat.clog 2 spec.q))) < spec.q then
          min (2 * spec.q) (binaryValue (bRow.take (Nat.clog 2 spec.q))) else 0) =
        (decM2.bGuess b).1.val := by
      dsimp only [decM2, deserializeMsg2, bRow]; split_ifs <;> simp
    rw [hiG, hrG, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff, Fin.ext_iff, List.ofFn_inj]
    rfl
  · simp only [hact, Bool.false_eq_true, ↓reduceIte, zB]; rfl

/-- `execDec` agrees with `verifierAccepts` on serialized `m1 ++ m2`. -/
lemma execDec_eq_verifierAccepts {α : Type} {sizeOf : α → ℕ} (dat : SpecFamilyData α sizeOf)
    (msg1Bnd : ℕ → ℕ) (a : α) {ρ : ℕ}
    (hρ : coinLen (dat.spec a).q (dat.spec a).m (dat.spec a).P ≤ ρ)
    (w : BitString ρ) (m1 m2 : List Bool) (hm1 : m1.length = msg1Bnd (sizeOf a)) :
    let spec := dat.spec a; let c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
    execDec dat msg1Bnd (a, List.ofFn w, m1 ++ m2) =
      verifierAccepts spec c (deserializeMsg2 spec.q spec.m spec.hq m2) := by
  intro spec c
  set decM2 := deserializeMsg2 spec.q spec.m spec.hq m2
  dsimp only [execDec]
  rw [List.drop_left' hm1]
  have hmuA : (List.range (paramNA spec.q)).foldl
      (fun acc a' => acc + execScoreA dat (mkMsgCtx dat (a, List.ofFn w)) m2 a') 0 =
      muANum spec c decM2 :=
    foldl_range_add_eq_sum_fin_of (paramNA spec.q)
      (execScoreA dat (mkMsgCtx dat (a, List.ofFn w)) m2)
      (fun a' => monotoneLinear spec.q (spec.F (c.aTrials a').rand) (tildeA spec c decM2 a'))
      fun k hk => execScoreA_eq dat a hρ w m2 ⟨k, hk⟩
  have hmuB : (List.range (paramNB spec.q)).countP
      (execZB dat (mkMsgCtx dat (a, List.ofFn w)) m2) = muBNum spec c decM2 := by
    dsimp only [muBNum]
    have hc : ∑ b : Fin (paramNB spec.q), (zB spec c decM2 b).toNat =
        #(Finset.univ.filter fun b : Fin (paramNB spec.q) => zB spec c decM2 b = true) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      cases zB spec c decM2 b <;> rfl
    rw [hc, card_filter_fin_eq_countP_range]
    refine List.countP_congr fun b hb => ?_
    have hblt := List.mem_range.mp hb; simp only [hblt, ↓reduceDIte]
    rw [execZB_eq dat a hρ w m2 ⟨b, hblt⟩]
  conv_lhs => rw [show dat.q (sizeOf a) = spec.q from rfl]
  rw [hmuA, hmuB]; rfl

end Cslib.Complexity.PrivateCoinCollapse
