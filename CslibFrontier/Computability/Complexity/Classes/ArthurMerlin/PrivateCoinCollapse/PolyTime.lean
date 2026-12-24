/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Exec
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.ProductBounds
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Completeness
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Soundness
import CslibFrontier.Computability.Complexity.Classes.IP.Games.GoldwasserSipser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time `IP[2]` verifier and `AM ∩ coAM` collapse bridge

Compiles any polynomial-time family `Cslib.Complexity.PrivateCoinCollapse.PolyTimeSpecFamily` of
decoupled `InstanceSpec` specifications into a 2-message polynomial-time private-coin interactive
proof system in `Cslib.Complexity.IPk enc 2`, and uses the Goldwasser–Sipser and Babai–Moran
equivalence `IPk_eq_AM` to deduce membership in `AM enc` and `AM enc ∩ coAM enc`.

All definitions and theorems in this module are original formalizations.

## Main definitions

* `Cslib.Complexity.PrivateCoinCollapse.PolyTimeSpecFamily`: polynomial-time family of correlated
  non-adaptive reduction instances and tag parameters.
* `Cslib.Complexity.PrivateCoinCollapse.PolyTimeSpecFamily.spec`: concrete `InstanceSpec` at `a`.
* `Cslib.Complexity.PrivateCoinCollapse.PolyTimeSpecFamily.compl`: complement family negating `F`.

## Main results

* `Cslib.Complexity.PrivateCoinCollapse.size_comp_poly`: helper lifting unary poly-time size
  parameters to `(enc (aOf x)).length`.
* `Cslib.Complexity.PrivateCoinCollapse.mem_AM_of_polyTimeSpecFamily`: `L ∈ AM enc` from
  per-instance completeness/soundness good-oracle witnesses.
* `Cslib.Complexity.PrivateCoinCollapse.mem_AM_inter_coAM_of_polyTimeSpecFamily`: simultaneous
  `L ∈ AM enc ∩ coAM enc`.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Turing.MultiTapeTM GameShape

/-! ### Polynomial-time specification families -/

/-- Encoding of an instance together with a tagged `(y, s)` query pair. -/
abbrev encTaggedQuery {α : Type} (enc : α ↪ List Bool) : α × (List Bool × ℕ) ↪ List Bool :=
  encProd enc (encProd encBits encUnary)

/-- A polynomial-time family of correlated non-adaptive `InstanceSpec` instances parameterized by
`a : α` with encoding `enc : α ↪ List Bool`. Numeric size parameters `q, m, P, yMax, sMax : ℕ → ℕ`
are required to be unary-computable in polynomial time, which captures both explicit polynomials
and polynomially bounded functions such as `2 ^ d(|x|) - 1`. -/
structure PolyTimeSpecFamily {α : Type} (enc : α ↪ List Bool) extends
    SpecFamilyData α (fun a => (enc a).length) where
  q_poly : ComputableInPolyTime q encUnary encUnary
  m_poly : ComputableInPolyTime m encUnary encUnary
  P_poly : ComputableInPolyTime P encUnary encUnary
  yMax_poly : ComputableInPolyTime yMax encUnary encUnary
  sMax_poly : ComputableInPolyTime sMax encUnary encUnary
  Q_poly : ComputableInPolyTime Q (encProd enc (encProd encUnary encBits))
    (encProd encBits encUnary)
  F_poly : ComputableInPolyTime F (encProd enc (encProd encBits encBits)) encBool
  tagOf_poly : ComputableInPolyTime tagOf (encTaggedQuery enc) encUnary
  isNonTrivial_poly : ComputableInPolyTime isNonTrivial (encTaggedQuery enc) encBool
  smallAns_poly : ComputableInPolyTime smallAns (encTaggedQuery enc) encBool
  bWeight_poly : ComputableInPolyTime bWeight (encProd enc encUnary) encUnary

/-- The concrete `InstanceSpec` induced by `fam` on input `a : α`. -/
@[expose] def PolyTimeSpecFamily.spec {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (a : α) : InstanceSpec :=
  fam.toSpecFamilyData.spec a

/-- Negate the acceptance predicate `F` while preserving all query/histogram data. -/
@[expose] def PolyTimeSpecFamily.compl {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) : PolyTimeSpecFamily enc :=
  { fam with
    F := fun x => !(fam.F x)
    F_poly := ComputableInPolyTime.bool_not.comp fam.F_poly }

/-- Composition helper lifting a unary poly-time size parameter `f` to `f (enc (aOf x)).length`. -/
lemma size_comp_poly {α : Type} {enc : α ↪ List Bool} {γ : Type} {encIn : γ ↪ List Bool}
    {aOf : γ → α} {f : ℕ → ℕ} (ha : ComputableInPolyTime aOf encIn enc)
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun x => f (enc (aOf x)).length) encIn encUnary :=
  hf.comp ((ComputableInPolyTime.encoding_length enc).comp ha)

end Cslib.Complexity.PrivateCoinCollapse

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Turing.MultiTapeTM GameShape

private enc_structure encMsgCtx (α : Type) (enc : α ↪ List Bool) : MsgCtx α where
  inp : enc, coins : encBits, piTab : (encList encUnary), band : encUnary

/-! ### Polynomial transcript and coin upper bounds -/

private noncomputable def coinPoly (qB mB PB : Polynomial ℕ) : Polynomial ℕ :=
  let npiU := Polynomial.C 32 * (Polynomial.C 10000 * qB * PB) ^ 2 *
    (Polynomial.C 2000 * PB + Polynomial.C 1)
  let kiU := Polynomial.C 2 * qB + (PB + Polynomial.C 1) + Polynomial.C 40
  let kjU := Polynomial.C 5000 * qB + Polynomial.C 40
  let mtotU := qB + mB + Polynomial.C 1
  let whU := Polynomial.C 2 * mtotU
  let wuU := mtotU
  let naU := Polynomial.C 5000 * (qB + Polynomial.C 1) ^ 2
  let nbU := Polynomial.C 5000 * qB ^ 2
  npiU * (kiU + mB) + kjU + naU * (mB + qB * (whU + wuU)) + nbU * (kiU + mB + whU)

private lemma paramNpi_le_of_le {q P qU PU : ℕ} (hq : q ≤ qU) (hP : P ≤ PU) :
    paramNpi q P ≤ 32 * (10000 * qU * PU) ^ 2 * (2000 * PU + 1) := by
  have := Nat.clog_le_self 2 (2000 * P)
  dsimp only [paramNpi]
  gcongr
  omega

private lemma coinLen_le_eval_of_le {q m P : ℕ} {qB mB PB : Polynomial ℕ} {n : ℕ}
    (hq : q ≤ qB.eval n) (hm : m ≤ mB.eval n) (hP : P ≤ PB.eval n) :
    coinLen q m P ≤ (coinPoly qB mB PB).eval n := by
  have hnpi := paramNpi_le_of_le hq hP
  have := Nat.clog_le_self 2 q
  have := Nat.clog_le_self 2 (P + 1)
  have := Nat.clog_le_self 2 (5000 * q)
  dsimp only [coinLen, coinPoly, paramKi, paramKj, paramR, paramWH, paramWu, paramMtot,
    paramNA, paramNB]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  gcongr <;> omega

private noncomputable def msg1Poly (qB mB PB yB sB : Polynomial ℕ) : Polynomial ℕ :=
  let npiU := Polynomial.C 32 * (Polynomial.C 10000 * qB * PB) ^ 2 *
    (Polynomial.C 2000 * PB + Polynomial.C 1)
  let naU := Polynomial.C 5000 * (qB + Polynomial.C 1) ^ 2
  let nbU := Polynomial.C 5000 * qB ^ 2
  let optU := Polynomial.C 1 + (yB + Polynomial.C 1) + yB + (sB + Polynomial.C 1) +
    Polynomial.C 2 * (qB + mB + Polynomial.C 1) + (qB + mB + Polynomial.C 1)
  PB * (npiU + Polynomial.C 1) + Polynomial.C 5000 * qB + (naU * qB + nbU) * optU

private lemma msg1Len_le_eval_of_le {q m P Y S : ℕ} {qB mB PB yB sB : Polynomial ℕ} {n : ℕ}
    (hq : q ≤ qB.eval n) (hm : m ≤ mB.eval n) (hP : P ≤ PB.eval n)
    (hY : Y ≤ yB.eval n) (hS : S ≤ sB.eval n) :
    msg1Len q m P Y S ≤ (msg1Poly qB mB PB yB sB).eval n := by
  have hnpi := paramNpi_le_of_le hq hP
  have := Nat.clog_le_self 2 (paramNpi q P + 1)
  have := Nat.clog_le_self 2 (5000 * q)
  have := Nat.clog_le_self 2 (Y + 1)
  have := Nat.clog_le_self 2 (S + 1)
  have := Nat.clog_le_self 2 q
  dsimp only [msg1Len, msg1Poly, optWidth, paramR, paramWH, paramWu, paramMtot, paramNA, paramNB]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  gcongr <;> omega

private noncomputable def msg2Poly (qB mB : Polynomial ℕ) : Polynomial ℕ :=
  let naU := Polynomial.C 5000 * (qB + Polynomial.C 1) ^ 2
  let nbU := Polynomial.C 5000 * qB ^ 2
  naU * qB + (naU * qB + nbU) * (qB + mB)

private lemma msg2Len_le_eval_of_le {q m : ℕ} {qB mB : Polynomial ℕ} {n : ℕ}
    (hq : q ≤ qB.eval n) (hm : m ≤ mB.eval n) :
    msg2Len q m ≤ (msg2Poly qB mB).eval n := by
  have := Nat.clog_le_self 2 q
  dsimp only [msg2Len, msg2Poly, paramNA, paramNB]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  gcongr
  omega

/-! ### Polynomial-time certificates for `execMsg` and `execDec` -/

section PolyTimeCerts

@[local fun_prop] private lemma binPadEncode_poly {γ : Type} {encIn : γ ↪ List Bool}
    {w v : γ → ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => binPadEncode (w x) (v x)) encIn encBits := by
  dsimp only [binPadEncode]
  exact ComputableInPolyTime.bitsReverse.comp
    (ComputableInPolyTime.bitsLow hw (ComputableInPolyTime.unary_to_binary.comp hv))

@[local fun_prop] private lemma execModIdx_poly {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → ℕ} {v : γ → List Bool} (hM : ComputableInPolyTime M encIn encUnary)
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => execModIdx (M x) (v x)) encIn encUnary := by
  polytime [execModIdx]

@[local fun_prop] private lemma toeplitzMulList_poly {γ : Type} {encIn : γ ↪ List Bool}
    {L M : γ → ℕ} {a w : γ → List Bool}
    (hL : ComputableInPolyTime L encIn encUnary) (hM : ComputableInPolyTime M encIn encUnary)
    (ha : ComputableInPolyTime a encIn encBits) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => toeplitzMulList (L x) (M x) (a x) (w x)) encIn encBits := by
  dsimp only [toeplitzMulList]
  fun_prop

@[local fun_prop] private lemma unpackARow_poly {γ : Type} {encIn : γ ↪ List Bool}
    {q m P idx : γ → ℕ} {w : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hP : ComputableInPolyTime P encIn encUnary) (hw : ComputableInPolyTime w encIn encBits)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => unpackARow (q x) (m x) (P x) (w x) (idx x)) encIn encBits := by
  dsimp only [unpackARow, unpackABase, paramNpi, paramKi, paramKj, paramR, paramWH, paramWu,
    paramMtot]
  fun_prop

@[local fun_prop] private lemma unpackBRow_poly {γ : Type} {encIn : γ ↪ List Bool}
    {q m P b : γ → ℕ} {w : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hP : ComputableInPolyTime P encIn encUnary) (hw : ComputableInPolyTime w encIn encBits)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => unpackBRow (q x) (m x) (P x) (w x) (b x)) encIn encBits := by
  dsimp only [unpackBRow, unpackBBase, paramNpi, paramKi, paramKj, paramR, paramNA, paramWH,
    paramWu, paramMtot]
  fun_prop

@[local fun_prop] private lemma execLogTermFromCount_poly {γ : Type} {encIn : γ ↪ List Bool}
    {q m P cnt : γ → ℕ} (hq : ComputableInPolyTime q encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) (hP : ComputableInPolyTime P encIn encUnary)
    (hcnt : ComputableInPolyTime cnt encIn encUnary) :
    ComputableInPolyTime (fun x => execLogTermFromCount (q x) (m x) (P x) (cnt x))
      encIn encUnary := by
  dsimp only [execLogTermFromCount, paramNpi]
  exact ComputableInPolyTime.binary_log_two.comp (by polytime)

@[local fun_prop] private lemma execActiveEntry_poly {γ : Type} {encIn : γ ↪ List Bool}
    {q m Y S L Mtot : γ → ℕ} {ys : γ → List Bool × ℕ} {Hb ub : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hY : ComputableInPolyTime Y encIn encUnary) (hS : ComputableInPolyTime S encIn encUnary)
    (hL : ComputableInPolyTime L encIn encUnary) (hM : ComputableInPolyTime Mtot encIn encUnary)
    (hys : ComputableInPolyTime ys encIn (encProd encBits encUnary))
    (hHb : ComputableInPolyTime Hb encIn encBits) (hub : ComputableInPolyTime ub encIn encBits) :
    ComputableInPolyTime
      (fun x => execActiveEntry (q x) (m x) (Y x) (S x) (L x) (Mtot x) (ys x) (Hb x) (ub x))
      encIn encBits := by
  dsimp only [execActiveEntry, paramWH, paramWu, paramMtot]
  fun_prop

@[local fun_prop] private lemma execEmbedIdxList_poly {γ : Type} {encIn : γ ↪ List Bool}
    {q m i : γ → ℕ} {r : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) (hr : ComputableInPolyTime r encIn encBits) :
    ComputableInPolyTime (fun x => execEmbedIdxList (q x) (m x) (i x) (r x)) encIn encBits := by
  dsimp only [execEmbedIdxList]
  fun_prop

private lemma witIdx_poly {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encUnary) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x =>
      if min (2 * q x) (binaryValue (w x)) < q x then min (2 * q x) (binaryValue (w x)) else 0)
      encIn encUnary := by
  have hiv : ComputableInPolyTime (fun x => min (2 * q x) (binaryValue (w x))) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.ite_decide (by fun_prop) hiv (ComputableInPolyTime.const 0)

variable {α : Type} {enc : α ↪ List Bool} (fam : PolyTimeSpecFamily enc)

@[local fun_prop] private lemma enc_len_poly {γ : Type} {encIn : γ ↪ List Bool} {a : γ → α}
    (ha : ComputableInPolyTime a encIn enc) :
    ComputableInPolyTime (fun x => (enc (a x)).length) encIn encUnary :=
  (ComputableInPolyTime.encoding_length enc).comp ha

@[local fun_prop] private lemma fam_q_poly : ComputableInPolyTime fam.q encUnary encUnary :=
  fam.q_poly
@[local fun_prop] private lemma fam_m_poly : ComputableInPolyTime fam.m encUnary encUnary :=
  fam.m_poly
@[local fun_prop] private lemma fam_P_poly : ComputableInPolyTime fam.P encUnary encUnary :=
  fam.P_poly
@[local fun_prop] private lemma fam_yMax_poly : ComputableInPolyTime fam.yMax encUnary encUnary :=
  fam.yMax_poly
@[local fun_prop] private lemma fam_sMax_poly : ComputableInPolyTime fam.sMax encUnary encUnary :=
  fam.sMax_poly
@[local fun_prop] private lemma fam_Q_poly {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → α} {i : γ → ℕ} {r : γ → List Bool}
    (ha : ComputableInPolyTime a encIn enc) (hi : ComputableInPolyTime i encIn encUnary)
    (hr : ComputableInPolyTime r encIn encBits) :
    ComputableInPolyTime (fun x => fam.Q (a x, i x, r x)) encIn (encProd encBits encUnary) :=
  fam.Q_poly.comp (ha.prod (hi.prod hr))
@[local fun_prop] private lemma fam_F_poly :
    ComputableInPolyTime fam.F (encProd enc (encProd encBits encBits)) encBool := fam.F_poly
@[local fun_prop] private lemma fam_tagOf_poly :
    ComputableInPolyTime fam.tagOf (encTaggedQuery enc) encUnary := fam.tagOf_poly
@[local fun_prop] private lemma fam_isNonTrivial_poly :
    ComputableInPolyTime fam.isNonTrivial (encTaggedQuery enc) encBool := fam.isNonTrivial_poly
@[local fun_prop] private lemma fam_smallAns_poly :
    ComputableInPolyTime fam.smallAns (encTaggedQuery enc) encBool := fam.smallAns_poly
@[local fun_prop] private lemma fam_bWeight_poly :
    ComputableInPolyTime fam.bWeight (encProd enc encUnary) encUnary := fam.bWeight_poly

@[local fun_prop] private lemma execPiHatTable_poly {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → α} {w : γ → List Bool}
    (ha : ComputableInPolyTime a encIn enc) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => execPiHatTable fam.toSpecFamilyData (a x) (w x))
      encIn (encList encUnary) := by
  unfold execPiHatTable execPiHat
  dsimp only [paramNpi, paramKi]
  refine ComputableInPolyTime.mapWithInput (by fun_prop)
    (ComputableInPolyTime.countPWithInput (by fun_prop)
      (ComputableInPolyTime.bool_and' (by fun_prop)
        (ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop))))

@[local fun_prop] private lemma mkMsgCtx_poly {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → α × List Bool} (hp : ComputableInPolyTime p encIn (encProd enc encBits)) :
    ComputableInPolyTime (fun x => mkMsgCtx fam.toSpecFamilyData (p x))
      encIn (encMsgCtx α enc) := by
  dsimp only [mkMsgCtx, paramNpi, paramKi, paramKj, paramR]
  fun_prop

@[local fun_prop] private lemma execEllNat_poly {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → α} {tab : γ → List ℕ} {j : γ → ℕ} {ys : γ → List Bool × ℕ}
    (ha : ComputableInPolyTime a encIn enc)
    (htab : ComputableInPolyTime tab encIn (encList encUnary))
    (hj : ComputableInPolyTime j encIn encUnary)
    (hys : ComputableInPolyTime ys encIn (encProd encBits encUnary)) :
    ComputableInPolyTime
      (fun x => execEllNat fam.toSpecFamilyData (a x) (tab x) (j x) (ys x)) encIn encUnary := by
  dsimp only [execEllNat, paramB]
  fun_prop

@[local fun_prop] private lemma execIsActive_poly {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → α} {tab : γ → List ℕ} {j : γ → ℕ} {ys : γ → List Bool × ℕ}
    (ha : ComputableInPolyTime a encIn enc)
    (htab : ComputableInPolyTime tab encIn (encList encUnary))
    (hj : ComputableInPolyTime j encIn encUnary)
    (hys : ComputableInPolyTime ys encIn (encProd encBits encUnary)) :
    ComputableInPolyTime
      (fun x => execIsActive fam.toSpecFamilyData (a x) (tab x) (j x) (ys x)) encIn encBool := by
  dsimp only [execIsActive, paramB]
  fun_prop

@[local fun_prop] private lemma execMsgAEntry_poly {γ : Type} {encIn : γ ↪ List Bool}
    {ctx : γ → MsgCtx α} {idx : γ → ℕ}
    (hctx : ComputableInPolyTime ctx encIn (encMsgCtx α enc))
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => execMsgAEntry fam.toSpecFamilyData (ctx x) (idx x))
      encIn encBits := by
  dsimp only [execMsgAEntry, optWidth, paramWH, paramWu, paramMtot]
  fun_prop

@[local fun_prop] private lemma execMsgBEntry_poly {γ : Type} {encIn : γ ↪ List Bool}
    {ctx : γ → MsgCtx α} {b : γ → ℕ}
    (hctx : ComputableInPolyTime ctx encIn (encMsgCtx α enc))
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => execMsgBEntry fam.toSpecFamilyData (ctx x) (b x))
      encIn encBits := by
  dsimp only [execMsgBEntry, optWidth, paramKi, paramWH, paramWu, paramMtot]
  fun_prop

private lemma execMsg_comp_poly :
    ComputableInPolyTime (execMsg fam.toSpecFamilyData) (IPGame.encMsgInput enc) encBits := by
  change ComputableInPolyTime
    (fun x : α × List Bool × ℕ × List Bool =>
      execMsg fam.toSpecFamilyData (x.1, x.2.1, x.2.2.1, x.2.2.2))
    (IPGame.encMsgInput enc) encBits
  dsimp only [execMsg, paramNpi, paramR, paramNA, paramNB]
  refine (((ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) (by fun_prop)).bitsAppend
    (by fun_prop)).bitsAppend
    (ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) (by fun_prop))).bitsAppend
    (ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) (by fun_prop))

@[local fun_prop] private lemma execTildeABit_poly {γ : Type} {encIn : γ ↪ List Bool}
    {ctx : γ → MsgCtx α} {m2 : γ → List Bool} {a' i : γ → ℕ}
    (hctx : ComputableInPolyTime ctx encIn (encMsgCtx α enc))
    (hm2 : ComputableInPolyTime m2 encIn encBits)
    (ha' : ComputableInPolyTime a' encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime
      (fun x => execTildeABit fam.toSpecFamilyData (ctx x) (m2 x) (a' x) (i x))
      encIn encBool := by
  dsimp only [execTildeABit, paramNA, paramWH, paramWu, paramMtot]
  refine ComputableInPolyTime.ite (by fun_prop)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (by fun_prop)
        (ComputableInPolyTime.decide_eq'
          (fam_Q_poly fam (by fun_prop) (witIdx_poly (by fun_prop) (by fun_prop)) (by fun_prop))
          (by fun_prop)))
      (ComputableInPolyTime.decide_eq'
        (toeplitzMulList_poly (by fun_prop) (by fun_prop) (by fun_prop)
          (execEmbedIdxList_poly (by fun_prop) (by fun_prop)
            (witIdx_poly (by fun_prop) (by fun_prop)) (by fun_prop)))
        (by fun_prop)))
    (by fun_prop)

@[local fun_prop] private lemma execScoreA_poly {γ : Type} {encIn : γ ↪ List Bool}
    {ctx : γ → MsgCtx α} {m2 : γ → List Bool} {a' : γ → ℕ}
    (hctx : ComputableInPolyTime ctx encIn (encMsgCtx α enc))
    (hm2 : ComputableInPolyTime m2 encIn encBits)
    (ha' : ComputableInPolyTime a' encIn encUnary) :
    ComputableInPolyTime
      (fun x => execScoreA fam.toSpecFamilyData (ctx x) (m2 x) (a' x)) encIn encUnary := by
  dsimp only [execScoreA]
  fun_prop

@[local fun_prop] private lemma execZB_poly {γ : Type} {encIn : γ ↪ List Bool}
    {ctx : γ → MsgCtx α} {m2 : γ → List Bool} {b : γ → ℕ}
    (hctx : ComputableInPolyTime ctx encIn (encMsgCtx α enc))
    (hm2 : ComputableInPolyTime m2 encIn encBits)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime
      (fun x => execZB fam.toSpecFamilyData (ctx x) (m2 x) (b x)) encIn encBool := by
  dsimp only [execZB, paramNA, paramKi]
  refine ComputableInPolyTime.ite (by fun_prop)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_eq' (witIdx_poly (by fun_prop) (by fun_prop)) (by fun_prop))
      (ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)))
    (by fun_prop)

@[local fun_prop] private lemma execMuA_poly {γ : Type} {encIn : γ ↪ List Bool}
    {ctx : γ → MsgCtx α} {m2 : γ → List Bool} {bound : γ → ℕ}
    (hctx : ComputableInPolyTime ctx encIn (encMsgCtx α enc))
    (hm2 : ComputableInPolyTime m2 encIn encBits)
    (hbound : ComputableInPolyTime bound encIn encUnary) :
    ComputableInPolyTime (fun x =>
      (List.range (bound x)).foldl
        (fun acc a' => acc + execScoreA fam.toSpecFamilyData (ctx x) (m2 x) a') 0)
      encIn encUnary := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary)
    (ComputableInPolyTime.const 0)
    ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun x => fam.q (enc (ctx x).inp).length + 1)
    ⟨(by fun_prop : ComputableInPolyTime (fun x => fam.q (enc (ctx x).inp).length + 1)
      encIn encUnary).polyBounded, fun x state a' _ => ?_⟩
  simp only [encUnary_apply, List.length_replicate, execScoreA]
  refine (Nat.add_le_add_left (Nat.add_le_add (Bool.toNat_le _)
    (List.count_le_length.trans_eq ?_)) state).trans (by rw [Nat.add_comm 1])
  rw [List.length_map, List.length_range]

private lemma execDec_comp_poly {msg1Bnd : ℕ → ℕ}
    (hmsg1Bnd : ComputableInPolyTime msg1Bnd encUnary encUnary) :
    ComputableInPolyTime (execDec fam.toSpecFamilyData msg1Bnd)
      (IPGame.encDecInput enc) encBool := by
  change ComputableInPolyTime
    (fun x : α × List Bool × List Bool =>
      execDec fam.toSpecFamilyData msg1Bnd (x.1, x.2.1, x.2.2))
    (IPGame.encDecInput enc) encBool
  dsimp only [execDec, paramNA, paramNB]
  fun_prop

end PolyTimeCerts

/-! ### Main `AM` and `AM ∩ coAM` collapse theorems -/

private lemma exists_poly_upper {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n := by
  obtain ⟨p, hp⟩ := hf.polyBounded_length.exists_polynomial
  exact ⟨p, fun n => by simpa [encUnary_apply] using hp n⟩

private lemma sound_run_eq {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (p1 p2 ρ : Polynomial ℕ) (a : α)
    (Pbits : ℕ → List Bool → List Bool)
    (hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval (enc a).length)
    (w : BitString (ρ.eval (enc a).length)) :
    let spec := fam.spec a
    let Ymax := fam.yMax (enc a).length; let Smax := fam.sMax (enc a).length
    let Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m := fun m1 =>
      deserializeMsg2 spec.q spec.m spec.hq (List.ofFn (BitString.ofList (p2.eval (enc a).length)
        (Pbits 1 (List.ofFn (BitString.ofList (p1.eval (enc a).length)
          (serializeMsg1 spec Ymax Smax m1))))))
    execDec fam.toSpecFamilyData p1.eval (a, List.ofFn w,
      IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p))
        Pbits (evalShape [(.verifier, p1), (.prover, p2)] (enc a).length) 0 []) =
    verifierAccepts spec (unpackCoins spec.q spec.m spec.P (List.ofFn w))
      (Pstar (msg1OfCoins spec (unpackCoins spec.q spec.m spec.P (List.ofFn w)))) := by
  intro spec Ymax Smax Pstar
  set c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
  set m1 := List.ofFn (BitString.ofList (p1.eval (enc a).length)
    (execMsg fam.toSpecFamilyData (a, List.ofFn w, 0, [])))
  set m2 := List.ofFn (BitString.ofList (p2.eval (enc a).length) (Pbits 1 ([] ++ m1)))
  rw [show evalShape [(.verifier, p1), (.prover, p2)] (enc a).length =
      [(.verifier, p1.eval (enc a).length), (.prover, p2.eval (enc a).length)] from rfl,
    show IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p)) Pbits
      [(.verifier, p1.eval (enc a).length), (.prover, p2.eval (enc a).length)] 0 [] =
      m1 ++ m2 ++ [] from by simp [IPGame.run, m1, m2], List.append_nil]
  rw [execDec_eq_verifierAccepts fam.toSpecFamilyData p1.eval a hρ w m1 m2 (by simp [m1])]
  have hmsg1 := execMsg_eq_serializeMsg1 fam.toSpecFamilyData a hρ w 0 []
  have hm1_eq : m1 = List.ofFn (BitString.ofList (p1.eval (enc a).length)
      (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c))) := by
    dsimp only [m1, PolyTimeSpecFamily.spec, spec, Ymax, Smax, c] at hmsg1 ⊢; rw [hmsg1]
  dsimp only [Pstar, m2]; rw [← hm1_eq, List.nil_append]; rfl

private lemma complete_run_eq {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (p1 p2 ρ : Polynomial ℕ) (a : α)
    (hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval (enc a).length)
    (hp1 : msg1Len (fam.spec a).q (fam.spec a).m (fam.spec a).P
      (fam.yMax (enc a).length) (fam.sMax (enc a).length) ≤ p1.eval (enc a).length)
    (hp2 : msg2Len (fam.spec a).q (fam.spec a).m ≤ p2.eval (enc a).length)
    (w : BitString (ρ.eval (enc a).length)) :
    let spec := fam.spec a
    let Ymax := fam.yMax (enc a).length; let Smax := fam.sMax (enc a).length
    let Pbits : ℕ → List Bool → List Bool := fun _ m1Bits =>
      serializeMsg2 spec.q spec.m spec.hq
        (honestProver spec (deserializeMsg1 spec Ymax Smax m1Bits))
    execDec fam.toSpecFamilyData p1.eval (a, List.ofFn w,
      IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p))
        Pbits (evalShape [(.verifier, p1), (.prover, p2)] (enc a).length) 0 []) =
    verifierAccepts spec (unpackCoins spec.q spec.m spec.P (List.ofFn w))
      (honestProver spec (msg1OfCoins spec (unpackCoins spec.q spec.m spec.P (List.ofFn w)))) := by
  intro spec Ymax Smax Pbits
  have hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax := fam.Q_y_len_le a
  have hS : ∀ i r, (spec.Q i r).2 ≤ Smax := fam.Q_s_le a
  set c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
  rw [sound_run_eq fam p1 p2 ρ a Pbits hρ w]
  obtain ⟨pad1, hpad1⟩ := ofFn_ofList_prefix_pad (msg1Len spec.q spec.m spec.P Ymax Smax)
    (p1.eval (enc a).length) (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c))
    (length_serializeMsg1 spec hY hS c) hp1
  have hdes1 : deserializeMsg1 spec Ymax Smax (List.ofFn (BitString.ofList (p1.eval (enc a).length)
      (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c)))) = msg1OfCoins spec c := by
    rw [hpad1]; exact deserializeMsg1_serializeMsg1 spec hY hS c pad1
  set m2H := honestProver spec (msg1OfCoins spec c)
  obtain ⟨pad2, hpad2⟩ := ofFn_ofList_prefix_pad (msg2Len spec.q spec.m)
    (p2.eval (enc a).length) (serializeMsg2 spec.q spec.m spec.hq m2H)
    (length_serializeMsg2 spec.hq m2H) hp2
  dsimp only [Pbits]
  rw [hdes1, hpad2, deserializeMsg2_serializeMsg2]

private lemma two_pow_coinLen_split {q m P ρ : ℕ} (hρ : coinLen q m P ≤ ρ) :
    2 ^ ρ = 2 ^ (ρ - coinLen q m P) * 2 ^ coinLen q m P := by
  rw [← pow_add, Nat.sub_add_cancel hρ]

private lemma polyTimeSpecFamily_complete_count {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (p1 p2 ρ : Polynomial ℕ) (a : α)
    (hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval (enc a).length)
    (hp1 : msg1Len (fam.spec a).q (fam.spec a).m (fam.spec a).P
      (fam.yMax (enc a).length) (fam.sMax (enc a).length) ≤ p1.eval (enc a).length)
    (hp2 : msg2Len (fam.spec a).q (fam.spec a).m ≤ p2.eval (enc a).length)
    (hGood : ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
        PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
      ∀ jCoin : BitString (paramKj (fam.spec a).q),
        let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
        GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
          ∃ O : GoodOracleAt (fam.spec a) piCoins j,
            (2 / 3 : ℝ) ≤ ((∑ r : BitString (fam.spec a).m,
              ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
              (2 : ℝ) ^ (fam.spec a).m) :
    ∃ Pbits : ℕ → List Bool → List Bool, 2 * 2 ^ ρ.eval (enc a).length ≤
      3 * #{w : BitString (ρ.eval (enc a).length) | execDec fam.toSpecFamilyData p1.eval
        (a, List.ofFn w, IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p))
          Pbits (evalShape [(.verifier, p1), (.prover, p2)] (enc a).length) 0 []) = true} := by
  set n := (enc a).length; set spec := fam.spec a
  let Pbits : ℕ → List Bool → List Bool := fun _ m1Bits =>
    serializeMsg2 spec.q spec.m spec.hq
      (honestProver spec (deserializeMsg1 spec (fam.yMax n) (fam.sMax n) m1Bits))
  refine ⟨Pbits, ?_⟩
  have hrun := complete_run_eq fam p1 p2 ρ a hρ hp1 hp2
  rw [Finset.filter_congr fun w _ => by rw [hrun w],
    card_filter_unpackCoins hρ fun c =>
      verifierAccepts spec c (honestProver spec (msg1OfCoins spec c))]
  have hcomp := completeness_acceptCount_ge spec hGood
  rw [card_coins_eq_two_pow] at hcomp
  rw [two_pow_coinLen_split hρ]
  simpa only [mul_left_comm] using
    Nat.mul_le_mul_left (2 ^ (ρ.eval n - coinLen spec.q spec.m spec.P)) hcomp

private lemma polyTimeSpecFamily_sound_count {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (p1 p2 ρ : Polynomial ℕ) (a : α)
    (hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval (enc a).length)
    (hBad : ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
        PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
      ∀ jCoin : BitString (paramKj (fam.spec a).q),
        let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
        GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
          ∃ O : GoodOracleAt (fam.spec a) piCoins j,
            ((∑ r : BitString (fam.spec a).m,
              ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
              (2 : ℝ) ^ (fam.spec a).m ≤ 1 / 3) :
    ∀ Pbits : ℕ → List Bool → List Bool, 3 *
      #{w : BitString (ρ.eval (enc a).length) | execDec fam.toSpecFamilyData p1.eval
        (a, List.ofFn w, IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p))
          Pbits (evalShape [(.verifier, p1), (.prover, p2)] (enc a).length) 0 []) = true} ≤
      2 ^ ρ.eval (enc a).length := by
  intro Pbits
  set n := (enc a).length; set spec := fam.spec a
  let Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m := fun m1 =>
    deserializeMsg2 spec.q spec.m spec.hq (List.ofFn (BitString.ofList (p2.eval n)
      (Pbits 1 (List.ofFn (BitString.ofList (p1.eval n)
        (serializeMsg1 spec (fam.yMax n) (fam.sMax n) m1))))))
  have hrun := sound_run_eq fam p1 p2 ρ a Pbits hρ
  rw [Finset.filter_congr fun w _ => by rw [hrun w],
    card_filter_unpackCoins hρ fun c => verifierAccepts spec c (Pstar (msg1OfCoins spec c))]
  have hsnd := soundness_acceptCount_le spec hBad Pstar
  rw [card_coins_eq_two_pow] at hsnd
  rw [two_pow_coinLen_split hρ]
  simpa only [mul_left_comm] using
    Nat.mul_le_mul_left (2 ^ (ρ.eval n - coinLen spec.q spec.m spec.P)) hsnd

/-- If a polynomial-time specification family admits valid `GoodOracleAt` witnesses with
`BPP_∥` acceptance probability `≥ 2 / 3` on members `a ∈ L` and `≤ 1 / 3` on non-members `a ∉ L`,
then `L ∈ AM enc`. -/
theorem mem_AM_of_polyTimeSpecFamily {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (fam : PolyTimeSpecFamily enc)
    (hYes : ∀ a ∈ L,
      ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
          PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
        ∀ jCoin : BitString (paramKj (fam.spec a).q),
          let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
          GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
            ∃ O : GoodOracleAt (fam.spec a) piCoins j,
              (2 / 3 : ℝ) ≤ ((∑ r : BitString (fam.spec a).m,
                ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
                (2 : ℝ) ^ (fam.spec a).m)
    (hNo : ∀ a ∉ L,
      ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
          PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
        ∀ jCoin : BitString (paramKj (fam.spec a).q),
          let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
          GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
            ∃ O : GoodOracleAt (fam.spec a) piCoins j,
              ((∑ r : BitString (fam.spec a).m,
                ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
                (2 : ℝ) ^ (fam.spec a).m ≤ 1 / 3) :
    L ∈ AM enc := by
  obtain ⟨qB, hqB⟩ := exists_poly_upper fam.q_poly
  obtain ⟨mB, hmB⟩ := exists_poly_upper fam.m_poly
  obtain ⟨PB, hPB⟩ := exists_poly_upper fam.P_poly
  obtain ⟨yB, hyB⟩ := exists_poly_upper fam.yMax_poly
  obtain ⟨sB, hsB⟩ := exists_poly_upper fam.sMax_poly
  let p1 := msg1Poly qB mB PB yB sB
  let p2 := msg2Poly qB mB
  let ρ := coinPoly qB mB PB
  have hIP : L ∈ IPk enc 2 := by
    refine ⟨[(.verifier, p1), (.prover, p2)], ρ, execMsg fam.toSpecFamilyData,
      execDec fam.toSpecFamilyData p1.eval, rfl, execMsg_comp_poly fam,
      execDec_comp_poly fam (ComputableInPolyTime.unary_eval p1), ?_⟩
    rw [isIPGameVerifier_iff_provers]
    intro a
    set n := (enc a).length
    have hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval n :=
      coinLen_le_eval_of_le (hqB n) (hmB n) (hPB n)
    have hp1 : msg1Len (fam.spec a).q (fam.spec a).m (fam.spec a).P
        (fam.yMax n) (fam.sMax n) ≤ p1.eval n :=
      msg1Len_le_eval_of_le (hqB n) (hmB n) (hPB n) (hyB n) (hsB n)
    have hp2 : msg2Len (fam.spec a).q (fam.spec a).m ≤ p2.eval n :=
      msg2Len_le_eval_of_le (hqB n) (hmB n)
    exact ⟨fun ha => polyTimeSpecFamily_complete_count fam p1 p2 ρ a hρ hp1 hp2 (hYes a ha),
      fun ha => polyTimeSpecFamily_sound_count fam p1 p2 ρ a hρ (hNo a ha)⟩
  rwa [IPk_eq_AM (by decide : 2 ≤ 2)] at hIP

private lemma prob_compl_spec {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (a : α) (oracle : List Bool × ℕ → Bool) :
    ((∑ r : BitString (fam.compl.spec a).m, ((fam.compl.spec a).F r
      (fun i => oracle ((fam.compl.spec a).Q i r))).toNat : ℕ) : ℝ) /
      (2 : ℝ) ^ (fam.compl.spec a).m =
    1 - ((∑ r : BitString (fam.spec a).m, ((fam.spec a).F r
      (fun i => oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
      (2 : ℝ) ^ (fam.spec a).m := by
  set f : BitString (fam.spec a).m → Bool := fun r =>
    (fam.spec a).F r fun i => oracle ((fam.spec a).Q i r)
  have hnat : ∑ r, (!f r).toNat + ∑ r, (f r).toNat = 2 ^ (fam.spec a).m := by
    rw [← Finset.sum_add_distrib]
    calc ∑ r, ((!f r).toNat + (f r).toNat)
        = ∑ _r : BitString (fam.spec a).m, 1 := Finset.sum_congr rfl fun r _ => by cases f r <;> rfl
      _ = 2 ^ (fam.spec a).m := by simp
  have hreal : ((∑ r, (!f r).toNat : ℕ) : ℝ) + ((∑ r, (f r).toNat : ℕ) : ℝ) =
      (2 : ℝ) ^ (fam.spec a).m := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (fam.spec a).m := pow_pos two_pos _
  change ((∑ r, (!f r).toNat : ℕ) : ℝ) / (2 : ℝ) ^ (fam.spec a).m = _
  field_simp
  linarith

/-- Simultaneous `AM ∩ coAM` collapse: if every `a ∈ L` satisfies the `≥ 2/3` good-oracle witness
condition and every `a ∉ L` satisfies the `≤ 1/3` good-oracle witness condition, then
`L ∈ AM enc ∩ coAM enc`. -/
theorem mem_AM_inter_coAM_of_polyTimeSpecFamily {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (fam : PolyTimeSpecFamily enc)
    (hYes : ∀ a ∈ L,
      ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
          PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
        ∀ jCoin : BitString (paramKj (fam.spec a).q),
          let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
          GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
            ∃ O : GoodOracleAt (fam.spec a) piCoins j,
              (2 / 3 : ℝ) ≤ ((∑ r : BitString (fam.spec a).m,
                ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
                (2 : ℝ) ^ (fam.spec a).m)
    (hNo : ∀ a ∉ L,
      ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
          PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
        ∀ jCoin : BitString (paramKj (fam.spec a).q),
          let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
          GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
            ∃ O : GoodOracleAt (fam.spec a) piCoins j,
              ((∑ r : BitString (fam.spec a).m,
                ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
                (2 : ℝ) ^ (fam.spec a).m ≤ 1 / 3) :
    L ∈ AM enc ∩ coAM enc := by
  refine ⟨mem_AM_of_polyTimeSpecFamily fam hYes hNo, ?_⟩
  change Lᶜ ∈ AM enc
  refine mem_AM_of_polyTimeSpecFamily fam.compl ?_ ?_
  · intro a ha piCoins jCoin j hpi hmid
    obtain ⟨O, hO⟩ := hNo a ha piCoins jCoin hpi hmid
    refine ⟨⟨O.oracle, O.nonActive_eq, O.heavy_eq_true, O.counting_lt⟩, ?_⟩
    rw [prob_compl_spec]; linarith
  · intro a ha piCoins jCoin j hpi hmid
    obtain ⟨O, hO⟩ := hYes a (by simpa using ha) piCoins jCoin hpi hmid
    refine ⟨⟨O.oracle, O.nonActive_eq, O.heavy_eq_true, O.counting_lt⟩, ?_⟩
    rw [prob_compl_spec]; linarith

end Cslib.Complexity.PrivateCoinCollapse
