/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.GGM.Security
public import CslibFrontier.Crypto.Computational.LWR
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.BitString.ZModPow2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# LWR Almost Key-Homomorphism, Random-Oracle PRF, and GGM PRF

This module formalizes three pseudorandom-function constructions from Learning With Rounding (note
that the constructions patterned on `[BonehLewiMontgomeryRaghunathan2013]` are **unregistered
intermediate steps** pending primary-source PDF inspection, not source-registered BLMR '13
endpoints):

1. **Almost key-homomorphism** (unregistered helper after [BonehLewiMontgomeryRaghunathan2013]):
   coordinatewise nearest rounding satisfies `⌊(p/q) · ⟨a, s₁⟩⌉ + ⌊(p/q) · ⟨a, s₂⟩⌉ -
   ⌊(p/q) · ⟨a, s₁ + s₂⟩⌉ ∈ {-1, 0, 1}` modulo `p` (`lwr_modulusSwitch_almostAdd`,
   `lwr_almostKeyHomomorphic`).
2. **Random-oracle PRF security** (unregistered intermediate step after
   [BonehLewiMontgomeryRaghunathan2013] and [BanerjeePeikertRosen2012], Section 3, Definition 3.1,
   printed p. 11 / PDF p. 11): for `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉` on `inLen κ`-bit queries in
   the random-oracle model, `lwrRomWordDistinguisher` reduces every uniform strict oracle-PPT
   adversary making at most `Q κ` queries to `Q κ`-sample rank-`d κ` decision Module-LWR
   (`n = 1`), yielding both the concrete advantage bound (`lwrRomWordPRF_advantage_le`) and
   asymptotic security (`lwrRomWordPRF_secure_of_decisionModuleLWRWith`).
3. **Standard-model GGM PRF from fixed-matrix binary-secret LWR** ([GGM1986], Sections 3.2–3.3,
   Theorem 3; [BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7): bit-packing
   `lwrPRG m q wp A` gives a deterministic polynomial-time length-doubling generator
   (`computableInPolyTime_lwrPRG`) whose GGM tree is a `PseudorandomFunction` under
   `FixedMatrixBinaryLWR` (`lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`).

## Main definitions

* `Cslib.Crypto.LWRRomAdversary`, `Cslib.Crypto.lwrRomFunctionOracle`,
  `Cslib.Crypto.lwrRomWordRealGame`, `Cslib.Crypto.lwrRomWordIdealGame`: word-level two-oracle
  (`H` on `false`, `O` on `true`) random-oracle PRF games for `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉`.
* `Cslib.Crypto.lwrRomWordDistinguisher`: uniform strict PPT `Q`-sample Module-LWR (`n = 1`)
  reduction lazily allocating slots to fresh random-oracle queries.
* `Cslib.Crypto.lwrBinarySecret`, `Cslib.Crypto.lwrPRGVec`, `Cslib.Crypto.lwrPackModPow2Vec`,
  `Cslib.Crypto.lwrPRG`, `Cslib.Crypto.lwrPRGOutputDist`: binary-secret LWR generator and its output
  distribution.
* `Cslib.Crypto.FixedMatrixBinaryLWR`: fixed-matrix binary-secret LWR pseudorandom-generator
  hardness assumption (`novel to this library`).

## Main results

* `Cslib.Crypto.lwr_modulusSwitch_almostAdd`, `Cslib.Crypto.lwr_almostKeyHomomorphic`:
  unregistered almost key-homomorphism lemmas over `ZMod p` (after
  `[BonehLewiMontgomeryRaghunathan2013]`, pending primary-source inspection).
* `Cslib.Crypto.isPPT_lwrRomWordDistinguisher`: uniform strict PPT certification of
  `lwrRomWordDistinguisher`.
* `Cslib.Crypto.lwrRomWordPRF_advantage_le`,
  `Cslib.Crypto.lwrRomWordPRF_secure_of_decisionModuleLWRWith`: unregistered concrete and asymptotic
  ROM PRF security steps from `DecisionModuleLWRWith` (after `[BonehLewiMontgomeryRaghunathan2013]`,
  pending primary-source inspection).
* `Cslib.Crypto.computableInPolyTime_lwrPRG`,
  `Cslib.Crypto.lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`:
  polynomial-time evaluation and GGM adaptive PRF security of `lwrPRG`.

## Deviations from [BanerjeePeikertRosen2012] and [BonehLewiMontgomeryRaghunathan2013]

* For `lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`, `[BanerjeePeikertRosen2012]` Eq. (1.6)
  (printed p. 7 / PDF p. 7) uses a uniform secret `s ∈ ℤ_q^n` (rather than binary `s ∈ {0, 1}^κ`)
  and derives LWR pseudorandomness from random-matrix LWE parameters, whereas `FixedMatrixBinaryLWR`
  fixes a deterministic polynomial-time computable matrix family `A κ` and draws binary secrets
  `s ∈ {0, 1}^κ` so `lwrPRG` depends only on the `κ`-bit seed; neither `FixedMatrixBinaryLWR` nor
  random-matrix `DecisionModuleLWRWith` is proved to imply the other without fixing `A` and taking
  binary secrets, and `FixedMatrixBinaryLWR` is marked `novel to this library`.
* `Cslib.Crypto.lwr_almostKeyHomomorphic`, `Cslib.Crypto.lwrRomWordPRF_advantage_le`, and
  `Cslib.Crypto.lwrRomWordPRF_secure_of_decisionModuleLWRWith` are **unregistered intermediate
  steps** (not source-registered BLMR '13 endpoints): `[BonehLewiMontgomeryRaghunathan2013]` relies
  on Crossref/OpenAlex bibliographic metadata only, because the primary article PDF was not
  inspected locally (ePrint anti-bot gate), so internal BLMR '13 theorem/page locators remain
  unverified.
* For the ROM PRF, queries are fixed-width `inLen κ`-bit words with `encList encNat` /
  `encNat` wire encodings (`lwrRomFunctionOracle`), rejecting malformed words with `[]`.

## References

* [A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and
  Lattices*][BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 (PDF p. 7) and Section 3,
  Definition 3.1, printed p. 11 (PDF p. 11 in the September 29, 2011 version).
* [D. Boneh, K. Lewi, H. Montgomery, A. Raghunathan, *Key Homomorphic PRFs and Their
  Applications*][BonehLewiMontgomeryRaghunathan2013] (bibliographic metadata verified only; internal
  theorem/page locators unverified).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Sections 3.2–3.3, Theorem 3.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal

/-! ### 1. BLMR '13 Almost Key-Homomorphism -/

section AlmostKeyHomomorphism

/-- Coordinatewise almost-additivity of `ZMod.modulusSwitch`: the rounding discrepancy lies in
`{-1, 0, 1} ⊆ ZMod p` ([BonehLewiMontgomeryRaghunathan2013]). -/
theorem lwr_modulusSwitch_almostAdd {q p : ℕ} (hq : q ≠ 0) (x y : ZMod q) :
    (ZMod.modulusSwitch p x + ZMod.modulusSwitch p y - ZMod.modulusSwitch p (x + y) : ZMod p) ∈
      ({(-1 : ZMod p), 0, 1} : Set (ZMod p)) := by
  rw [← ZMod.coe_valMinAbs x, ← ZMod.coe_valMinAbs y, ← Int.cast_add,
    ZMod.modulusSwitch_intCast hq, ZMod.modulusSwitch_intCast hq, ZMod.modulusSwitch_intCast hq,
    Int.cast_add, mul_add, ← Int.cast_add, ← Int.cast_sub]
  set u : ℚ := (p : ℚ) / q * x.valMinAbs
  set v : ℚ := (p : ℚ) / q * y.valMinAbs
  have : (-2 : ℤ) < round u + round v - round (u + v) ∧ round u + round v - round (u + v) < 2 := by
    constructor <;> rw [← Int.cast_lt (R := ℚ)] <;> push_cast <;>
      linarith [abs_le.mp (abs_sub_round u), abs_le.mp (abs_sub_round v),
        abs_le.mp (abs_sub_round (u + v))]
  rcases (by omega : round u + round v - round (u + v) = -1 ∨
    round u + round v - round (u + v) = 0 ∨
    round u + round v - round (u + v) = 1) with h | h | h <;> simp [h]

/-- Unregistered almost key-homomorphism lemma over `ZMod p` (after
`[BonehLewiMontgomeryRaghunathan2013]`; primary PDF not inspected locally, awaiting primary-source
check): for all `s₁, s₂, a : Fin d → ZMod q` (`q ≠ 0`),
`⌊(p/q) · ⟨a, s₁⟩⌉ + ⌊(p/q) · ⟨a, s₂⟩⌉ - ⌊(p/q) · ⟨a, s₁ + s₂⟩⌉ ∈ {-1, 0, 1} ⊆ ZMod p`. -/
theorem lwr_almostKeyHomomorphic {d q p : ℕ} (hq : q ≠ 0) (s₁ s₂ a : Fin d → ZMod q) :
    (ZMod.modulusSwitch p (a ⬝ᵥ s₁) + ZMod.modulusSwitch p (a ⬝ᵥ s₂) -
      ZMod.modulusSwitch p (a ⬝ᵥ (s₁ + s₂)) : ZMod p) ∈
      ({(-1 : ZMod p), 0, 1} : Set (ZMod p)) :=
  dotProduct_add a s₁ s₂ ▸ lwr_modulusSwitch_almostAdd hq (a ⬝ᵥ s₁) (a ⬝ᵥ s₂)

end AlmostKeyHomomorphism

/-! ### 2. BLMR '13 Random-Oracle PRF Security -/

section ROMPRF

/-- Adaptive word-level adversary with a unary security parameter, auxiliary word, and two channels:
`false` queries the random oracle `H(x)` and `true` queries the keyed/ideal oracle `O(x)`. -/
abbrev LWRRomAdversary : Type := ℕ → List Bool → FunctionOracleComp Bool Bool

/-- Word-level two-oracle interface for `H : BitString inLen → Fin d → ZMod q` (on channel `false`)
and `O : BitString inLen → ZMod p` (on channel `true`). Valid queries are `inLen`-bit words;
malformed queries receive `[]`. -/
@[expose] def lwrRomFunctionOracle (inLen d q p : ℕ) (H : BitString inLen → Fin d → ZMod q)
    (O : BitString inLen → ZMod p) : Bool × List Bool → List Bool
  | (false, x) =>
    if x.length = inLen then
      encList encNat (List.ofFn fun j => (H (BitString.ofList inLen x) j).val)
    else []
  | (true, x) =>
    if x.length = inLen then encNat (O (BitString.ofList inLen x)).val else []

/-- Real ROM PRF game for `F_s(x) = ZMod.modulusSwitch (p κ) (H x ⬝ᵥ s)` on `inLen κ`-bit inputs
([BonehLewiMontgomeryRaghunathan2013]). -/
@[expose] noncomputable def lwrRomWordRealGame (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ) : Game :=
  (secretLaw κ).bind fun s =>
    (PMF.uniformOfFintype (BitString (inLen κ) → Fin (d κ) → ZMod (q κ))).bind fun H =>
      ProbComp.eval ((A κ []).run fun req =>
        pure (lwrRomFunctionOracle (inLen κ) (d κ) (q κ) (p κ) H
          (fun x => ZMod.modulusSwitch (p κ) (H x ⬝ᵥ s)) req))

/-- Ideal ROM PRF game: independent uniform random oracle `H` and uniform random function `F`
([BonehLewiMontgomeryRaghunathan2013]). -/
@[expose] noncomputable def lwrRomWordIdealGame (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    [∀ κ, NeZero (p κ)] (A : LWRRomAdversary) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (BitString (inLen κ) → Fin (d κ) → ZMod (q κ))).bind fun H =>
    (PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).bind fun F =>
      ProbComp.eval ((A κ []).run fun req =>
        pure (lwrRomFunctionOracle (inLen κ) (d κ) (q κ) (p κ) H F req))

private def lwrRomWordCacheStep (inLen : ℕ) (rows : List (List ℕ)) (flat : List ℕ)
    (req : Bool × List Bool) (cache : List (List Bool × ℕ)) :
    List Bool × List (List Bool × ℕ) :=
  if req.2.length == inLen then
    match cache.lookup req.2 with
    | some slot =>
      (if req.1 then encNat (flat.getD slot 0) else encList encNat (rows.getD slot []), cache)
    | none =>
      let slot := cache.length
      if slot < flat.length then
        (if req.1 then encNat (flat.getD slot 0) else encList encNat (rows.getD slot []),
          (req.2, slot) :: cache)
      else ([], cache)
  else ([], cache)

/-- Module-LWR (`n = 1`) distinguisher lazily allocating sequential sample slots in `(rows, flat)`
to fresh random-oracle queries of `A`. -/
def lwrRomWordDistinguisher (Q d q p inLen : ℕ → ℕ) (A : LWRRomAdversary) :
    ModuleLWR.Distinguisher Q d (fun _ => 1) q p :=
  fun κ mat b =>
    let pair := ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (mat, b))
    let rows := (Decoder.list (Decoder.list Decoder.nat)).decode pair.1
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun req cache => pure (lwrRomWordCacheStep (inLen κ) rows pair.2 req cache)))
      (A κ [])).run []

/-- Every uniform strict oracle-PPT adversary induces a uniform strict PPT `ModuleLWR` (`n = 1`)
distinguisher `lwrRomWordDistinguisher`. -/
theorem isPPT_lwrRomWordDistinguisher (Q d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {A : LWRRomAdversary} (hA : IsOraclePPT encBool A) :
    (lwrRomWordDistinguisher Q d q p inLen A).IsPPT := by
  dsimp only [ModuleLWR.Distinguisher.IsPPT, lwrRomWordDistinguisher]
  let enc := ModuleLWR.encInput Q d (fun _ => 1) q p
  have _ : ComputableInPolyTime ModuleLWR.Input.words enc (encProd encUnary encBits) :=
    .of_eq fun _ => rfl
  have _ := Decoder.computableInPolyTime ModuleLWE.sampleDecoder
  refine (IsOraclePPTOn.run_interpret_preprocess_of_cons_le
    (input := enc) (operationEncoding := encBool)
    (entryEncoding := encProd encBits encUnary) (prepare := fun x => (x.words.1, []))
    (initial := fun _ => ([] : List (List Bool × ℕ)))
    (entryBound := fun x w => 2 * w.length + (enc x).length + 4) hA.on (by realize_ppt)
    (by realize_ppt [lwrRomWordCacheStep] : ComputableInPolyTime
      (fun z : ModuleLWR.Input Q d (fun _ => 1) q p × (Bool × List Bool) × List (List Bool × ℕ) =>
        let p := ModuleLWE.sampleDecoder.decode z.1.words.2
        lwrRomWordCacheStep (inLen z.1.words.1)
          ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
          p.2 z.2.1 z.2.2) _ _).isPPTOn (.const []) (by growth_poly) ?_).map (.fst _ _)
  intro x req cache _ hres
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp (by simpa using hres)
  simp only [lwrRomWordCacheStep, ModuleLWR.encodeSample, ModuleLWE.sampleDecoder.decode_enc]
  cases hlen : (req.2.length == inLen x.secParam)
  · exact Or.inl rfl
  · simp only [↓reduceIte]
    cases cache.lookup req.2 with
    | some _ => exact Or.inl rfl
    | none =>
      by_cases hslot : cache.length < (List.ofFn fun c : Fin (Q x.secParam * 1) =>
          (flattenPolyVec x.target c).val).length
      · refine Or.inr ⟨(req.2, cache.length), by rw [ite_eq_left hslot], ?_⟩
        have := length_le_length_encList encNat
          (List.ofFn fun c : Fin (Q x.secParam * 1) => (flattenPolyVec x.target c).val)
        simp only [enc, ModuleLWR.encInput, Function.Embedding.trans_apply,
          Function.Embedding.coeFn_mk, ModuleLWR.Input.words, ModuleLWR.encodeSample]
        enc_len
      · exact Or.inl (by rw [ite_eq_right hslot])

private def lwrReply (op : Bool) {d q p : ℕ} (v : (Fin d → ZMod q) × ZMod p) : List Bool :=
  if op then encNat v.2.val else encList encNat (List.ofFn fun j => (v.1 j).val)

private def lwrWordQuery (inLen d q p : ℕ) :
    Bool × List Bool →
      ProbOracleComp (fun _ : BitString inLen => (Fin d → ZMod q) × ZMod p) (List Bool)
  | (op, x) =>
    if x.length = inLen then
      lwrReply op <$> ProbOracleComp.query (BitString.ofList inLen x)
    else pure []

private def lwrSamplesMat {Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p) : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) :=
  fun i j _ => (samples i).1 j

private def lwrSamplesVec {Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p) : Fin Q → Fin 1 → ZMod p :=
  fun i _ => (samples i).2

private theorem lwrRomWordCache_reply_eq {Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p) (op : Bool) {slot : ℕ} (hslot : slot < Q) :
    (if op then encNat ((List.ofFn fun c : Fin (Q * 1) =>
        (flattenPolyVec (lwrSamplesVec samples) c).val).getD slot 0)
      else encList encNat (((Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleSIS.encodeMatrix (lwrSamplesMat samples))).getD slot [])) =
      lwrReply op (samples ⟨slot, hslot⟩) := by
  have hfin {n k : ℕ} (hk : k < n) : (⟨k, by omega⟩ : Fin (n * 1)) = finProdFinEquiv (⟨k, hk⟩, 0) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  cases op
  · simp only [lwrReply, Bool.false_eq_true, ↓reduceIte, ModuleSIS.encodeMatrix, SIS.encodeMatrix,
      Decoder.decode_enc, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show slot < Q * 1 by omega, dite_true, Option.getD_some]
    exact congrArg (encList encNat) <| List.ext_getElem (by simp) fun j hj _ => by
      simp [hfin hslot, hfin (by simpa using hj : j < d),
        expandModuleMatrix_apply, rotMatrix, lwrSamplesMat]
  · simp [lwrReply, List.getD_eq_getElem?_getD, hslot, hfin hslot,
      flattenPolyVec_apply, lwrSamplesVec]

private noncomputable def lwrCompleteFrom {Q : ℕ} {V : Type} [Finite V]
    (dist : PMF V) (k : ℕ) (pre : Fin Q → V) : PMF (Fin Q → V) :=
  PMF.pi fun i : Fin Q => if i.val < k then PMF.pure (pre i) else dist

private theorem lwrCompleteFrom_update {Q : ℕ} {V : Type}
    (dist : PMF V) {k : ℕ} (hkt : k < Q) (pre : Fin Q → V) (v : V) :
    Function.update (fun i : Fin Q => if i.val < k then PMF.pure (pre i) else dist)
      ⟨k, hkt⟩ (PMF.pure v) =
    fun i : Fin Q =>
      if i.val < k + 1 then PMF.pure (Function.update pre ⟨k, hkt⟩ v i) else dist := by
  funext i
  by_cases hij : i = ⟨k, hkt⟩
  · simp [hij]
  · simp [Function.update_of_ne hij, le_iff_lt_or_eq, Fin.val_ne_of_ne hij]

private def lwrROCache {inLen Q : ℕ} {V : Type}
    (cache : List (List Bool × ℕ)) (pre : Fin Q → V) : BitString inLen → Option V :=
  fun y => (cache.lookup (List.ofFn y)).bind fun s =>
    if h : s < Q then some (pre ⟨s, h⟩) else none

private theorem lwrROCache_update {inLen Q : ℕ} {V : Type} {w : List Bool}
    {cache : List (List Bool × ℕ)} {pre : Fin Q → V}
    (hlen : w.length = inLen) (hkt : cache.length < Q)
    (hinv : ∀ x s, cache.lookup x = some s → x.length = inLen ∧ s < cache.length) (v : V) :
    Function.update (lwrROCache cache pre) (BitString.ofList inLen w) (some v) =
      lwrROCache ((w, cache.length) :: cache) (Function.update pre ⟨cache.length, hkt⟩ v) := by
  funext z
  by_cases hz : z = BitString.ofList inLen w
  · simp [hz, lwrROCache, BitString.ofFn_ofList hlen, hkt]
  · have hne : List.ofFn z ≠ w :=
      fun heq => hz <| by simpa using congrArg (BitString.ofList inLen) heq
    simp only [Function.update_of_ne hz, lwrROCache, List.lookup_cons, beq_false_of_ne hne]
    cases hlook : cache.lookup (List.ofFn z) with
    | none => rfl
    | some s =>
      simp only [Option.bind_some, (hinv _ _ hlook).2.trans hkt, dite_true]
      rw [Function.update_of_ne (by simpa [Fin.ext_iff] using (hinv _ _ hlook).2.ne)]

private def lwrCacheStep (inLen : ℕ) {Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p)
    (req : Bool × List Bool) (cache : List (List Bool × ℕ)) :
    List Bool × List (List Bool × ℕ) :=
  lwrRomWordCacheStep inLen
    ((Decoder.list (Decoder.list Decoder.nat)).decode
      (ModuleSIS.encodeMatrix (lwrSamplesMat samples)))
    (List.ofFn fun c : Fin (Q * 1) => (flattenPolyVec (lwrSamplesVec samples) c).val)
    req cache

private theorem lwrRomWordCache_eq_lazy {inLen Q d q p : ℕ} [NeZero q] [NeZero p]
    (dist : PMF ((Fin d → ZMod q) × ZMod p)) {prog : FunctionOracleComp Bool Bool} {rem : ℕ}
    (hrem : prog.IsQueryBounded rem) :
    ∀ (cache : List (List Bool × ℕ)) (pre : Fin Q → (Fin d → ZMod q) × ZMod p),
      cache.length + rem ≤ Q →
      (∀ x s, cache.lookup x = some s → x.length = inLen ∧ s < cache.length) →
      (lwrCompleteFrom dist cache.length pre).bind (fun samples =>
        (ProbOracleComp.runWith (fun req st => PMF.pure (lwrCacheStep inLen samples req st))
          prog cache).map Prod.fst) =
      (ProbOracleComp.runWith (RandomOracle.answer fun _ => dist)
        (ProbOracleComp.simulate (lwrWordQuery inLen d q p) prog)
        (lwrROCache cache pre)).map Prod.fst := by
  induction hrem with
  | pure a _ =>
    exact fun _ _ _ _ => by simp [ProbOracleComp.runWith_pure, ProbOracleComp.simulate_pure]
  | liftBind req cont n _ ih =>
    intro cache pre hk hinv
    rcases req with m | ⟨op, req⟩
    · simp only [(ProbOracleComp.sample_unifFin m).symm, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbComp.eval_unifFin, pmf_norm]
      pmf_swap with r
      exact ih r cache pre (by simp at hk; omega) hinv
    · simp only [Sum.elim_inr] at hk
      rw [show (OracleComp.query (Sum.inr (op, req)) : FunctionOracleComp Bool (List Bool)) =
          ProbOracleComp.query (op, req) from rfl]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, lwrWordQuery, pmf_norm]
      by_cases hlen : req.length = inLen
      · simp only [hlen, ↓reduceIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, pmf_norm]
        cases hlook : cache.lookup req with
        | some slot =>
          have hslotQ : slot < Q := (hinv req slot hlook).2.trans_le (by omega)
          have hstep s : lwrCacheStep inLen (d := d) (q := q) (p := p) s (op, req) cache =
              (lwrReply op (s ⟨slot, hslotQ⟩), cache) := by
            simp only [lwrCacheStep, lwrRomWordCacheStep, beq_iff_eq, hlen, ↓reduceIte, hlook,
              lwrRomWordCache_reply_eq s op hslotQ]
          simp only [RandomOracle.answer, lwrROCache, BitString.ofFn_ofList hlen, hlook, hslotQ,
            Option.bind_some, dite_true, pmf_norm, Prod.map_apply, id_eq, hstep]
          exact (PMF.bind_congr_on_support _ _ _ fun samples hs => by
            rw [show samples ⟨slot, hslotQ⟩ = pre ⟨slot, hslotQ⟩ by
              simpa [lwrCompleteFrom, (hinv req slot hlook).2] using
                (PMF.mem_support_pi_iff _ _).mp hs ⟨slot, hslotQ⟩]).trans
                (ih _ cache pre (by omega) hinv)
        | none =>
          have hkt : cache.length < Q := by omega
          have hstep s : lwrCacheStep inLen (d := d) (q := q) (p := p) s (op, req) cache =
              (lwrReply op (s ⟨cache.length, hkt⟩), (req, cache.length) :: cache) := by
            simp only [lwrCacheStep, lwrRomWordCacheStep, beq_iff_eq, hlen, ↓reduceIte, hlook,
              show (List.ofFn fun c : Fin (Q * 1) =>
                (flattenPolyVec (lwrSamplesVec s) c).val).length = Q by simp,
              hkt, lwrRomWordCache_reply_eq s op hkt]
          simp only [RandomOracle.answer, lwrROCache, BitString.ofFn_ofList hlen, hlook,
            Option.bind_none, pmf_norm, Prod.map_apply, id_eq, hstep]
          rw [lwrCompleteFrom, ← PMF.bind_pi_update (F := fun v samples =>
            (ProbOracleComp.runWith (fun req st => PMF.pure (lwrCacheStep inLen samples req st))
              (cont (lwrReply op v))
              ((req, cache.length) :: cache)).map Prod.fst) _ ⟨cache.length, hkt⟩]
          simp only [lt_self_iff_false, ↓reduceIte]
          congr 1 with v : 1
          rw [lwrCompleteFrom_update dist hkt pre v, lwrROCache_update hlen hkt hinv v]
          simpa only [List.length_cons, lwrCompleteFrom] using
            ih (lwrReply op v) ((req, cache.length) :: cache)
              (Function.update pre ⟨cache.length, hkt⟩ v)
              (by simp only [List.length_cons]; omega) fun x s hx => by
                rcases eq_or_ne x req with rfl | hxr
                · exact ⟨hlen,
                    (Option.some.inj (by simpa [List.lookup_cons] using hx)) ▸ Nat.lt_succ_self _⟩
                · simp only [List.lookup_cons, beq_false_of_ne hxr] at hx
                  exact ⟨(hinv x s hx).1, Nat.lt_succ_of_lt (hinv x s hx).2⟩
      · have hstep s :
            lwrCacheStep inLen (Q := Q) (d := d) (q := q) (p := p) s (op, req) cache =
              ([], cache) := by
          simp [lwrCacheStep, lwrRomWordCacheStep, beq_false_of_ne hlen]
        simp only [hlen, ↓reduceIte, ProbOracleComp.runWith_pure, hstep, pmf_norm]
        exact ih [] cache pre (by omega) hinv

private theorem lwrRomWordPRF_eq_lwr_core {Q d q p inLen : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, NeZero (p κ)] {A : LWRRomAdversary} {κ : ℕ} (hQ : (A κ []).IsQueryBounded (Q κ))
    (dist : PMF ((Fin (d κ) → ZMod (q κ)) × ZMod (p κ))) :
    (PMF.pi fun _ : Fin (Q κ) => dist).bind (fun samples =>
      ProbComp.eval (lwrRomWordDistinguisher Q d q p inLen A κ
        (fun i j _ => (samples i).1 j) (fun i _ => (samples i).2))) =
    (PMF.pi fun _ : BitString (inLen κ) => dist).bind (fun table =>
      ProbComp.eval ((A κ []).run fun req =>
        pure (lwrRomFunctionOracle (inLen κ) (d κ) (q κ) (p κ)
          (fun x => (table x).1) (fun x => (table x).2) req))) := by
  have hcache := lwrRomWordCache_eq_lazy (inLen := inLen κ) (Q := Q κ) dist hQ [] (fun _ => (0, 0))
    (by simp) (by simp)
  simp only [lwrCompleteFrom, List.length_nil, Nat.not_lt_zero, ↓reduceIte] at hcache
  refine (congrArg (PMF.bind _) (funext fun samples => ?_)).trans <|
    hcache.trans <| (RandomOracle.interpret_prob_eq_lazy (fun _ : BitString (inLen κ) => dist)
      (ProbOracleComp.simulate (lwrWordQuery (inLen κ) (d κ) (q κ) (p κ)) (A κ []))).symm.trans <|
    congrArg (PMF.bind _) (funext fun table => ?_)
  · simp only [lwrRomWordDistinguisher, ProbComp.eval_map,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_pure, ModuleLWR.encodeSample,
      ModuleLWE.sampleDecoder.decode_enc]
    rfl
  · rw [show (fun q => PMF.pure (table q)) = fun q => ProbComp.eval (pure (table q)) by simp,
      ← ProbOracleComp.eval_run, ProbOracleComp.run_simulate]
    exact congrArg ProbComp.eval <| congrArg ((A κ []).run) <| funext fun ⟨op, x⟩ => by
      cases op <;> by_cases hx : x.length = inLen κ <;>
        simp [lwrRomFunctionOracle, lwrWordQuery, lwrReply, hx,
          ProbOracleComp.run_map, ProbOracleComp.run_query]

private def lwrMatEquiv (Q d q : ℕ) :
    Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) ≃ (Fin Q → Fin d → ZMod q) :=
  Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) _

private def lwrSampleEquiv (Q d q p : ℕ) :
    (Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) × (Fin Q → Fin 1 → ZMod p)) ≃
      (Fin Q → (Fin d → ZMod q) × ZMod p) :=
  (Equiv.prodCongr (lwrMatEquiv Q d q)
    (Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) _)).trans
    (Equiv.arrowProdEquivProdArrow (Fin Q) _ _).symm

/-- Real-world game identity equating `lwrRomWordRealGame` with `ModuleLWR.realGame` for
`lwrRomWordDistinguisher`. -/
theorem lwrRomWordRealGame_eq (Q d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ)
    (hQ : (A κ []).IsQueryBounded (Q κ)) :
    lwrRomWordRealGame d q p inLen secretLaw A κ =
      ModuleLWR.realGame (p κ) ((secretLaw κ).map fun s j _ => s j)
        (lwrRomWordDistinguisher Q d q p inLen A κ) := by
  simp only [lwrRomWordRealGame, ModuleLWR.realGame, PMF.bind_map, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  have hb := lwrRomWordPRF_eq_lwr_core (Q := Q) (d := d) (q := q) (p := p) (inLen := inLen) hQ
    ((PMF.uniformOfFintype (Fin (d κ) → ZMod (q κ))).map fun a =>
      (a, ZMod.modulusSwitch (p κ) (a ⬝ᵥ s)))
  rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.pi_map, PMF.pi_uniformOfFintype,
    ← PMF.uniformOfFintype_map_equiv (lwrMatEquiv (Q κ) (d κ) (q κ))] at hb
  simp only [pmf_norm] at hb
  rw [← hb]
  refine congrArg (PMF.bind _) (funext fun M => congrArg ProbComp.eval <|
    congrArg₂ (lwrRomWordDistinguisher Q d q p inLen A κ)
      ((lwrMatEquiv (Q κ) (d κ) (q κ)).symm_apply_apply M) (funext fun i => funext fun k => ?_))
  rw [Fin.eq_zero k]
  simp only [lwrMatEquiv, ModuleLWR.sample, ModuleLWR.roundPolyVec, moduleSISMap, negacyclicMul,
    rotMatrix, Finset.sum_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Fin.val_zero, le_refl, ↓reduceDIte, Nat.sub_self]
  rfl

/-- Ideal-world game identity equating `lwrRomWordIdealGame` with `ModuleLWR.randomGame` for
`lwrRomWordDistinguisher`. -/
theorem lwrRomWordIdealGame_eq (Q d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (A : LWRRomAdversary) (κ : ℕ) (hQ : (A κ []).IsQueryBounded (Q κ)) :
    lwrRomWordIdealGame d q p inLen A κ =
      ModuleLWR.randomGame (p κ) (lwrRomWordDistinguisher Q d q p inLen A κ) := by
  have hb := lwrRomWordPRF_eq_lwr_core (Q := Q) (d := d) (q := q) (p := p) (inLen := inLen) hQ
    (PMF.uniformOfFintype ((Fin (d κ) → ZMod (q κ)) × ZMod (p κ)))
  rw [PMF.pi_uniformOfFintype, PMF.pi_uniformOfFintype,
    ← PMF.uniformOfFintype_map_equiv (lwrSampleEquiv (Q κ) (d κ) (q κ) (p κ)),
    ← PMF.uniformOfFintype_map_equiv (Equiv.arrowProdEquivProdArrow (BitString (inLen κ)) _ _).symm,
    ← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod] at hb
  simp only [lwrRomWordIdealGame, ModuleLWR.randomGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    Equiv.arrowProdEquivProdArrow_symm_apply, pmf_norm] at hb ⊢
  rw [← hb]
  exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    congrArg ProbComp.eval <| congrArg₂ (lwrRomWordDistinguisher Q d q p inLen A κ)
      (funext fun _ => funext fun _ => funext fun k => Fin.eq_zero k ▸ rfl)
      (funext fun _ => funext fun k => Fin.eq_zero k ▸ rfl)))

/-- Unregistered concrete ROM PRF security step from `Q`-sample Module-LWR (`n = 1`), patterned
on `[BonehLewiMontgomeryRaghunathan2013]` (primary PDF not inspected locally): any word-level
adversary `A` making at most `Q κ` oracle queries has ROM PRF advantage against
`F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉` bounded by `lwrRomWordDistinguisher` against `Q κ`-sample
Module-LWR (`n = 1`). -/
theorem lwrRomWordPRF_advantage_le (Q d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ)
    (hQ : (A κ []).IsQueryBounded (Q κ)) :
    Game.advantage (lwrRomWordRealGame d q p inLen secretLaw A κ)
        (lwrRomWordIdealGame d q p inLen A κ) ≤
      ModuleLWR.advantage (p κ) ((secretLaw κ).map fun s j _ => s j)
        (lwrRomWordDistinguisher Q d q p inLen A κ) := by
  rw [ModuleLWR.advantage, lwrRomWordRealGame_eq Q d q p inLen secretLaw A κ hQ,
    lwrRomWordIdealGame_eq Q d q p inLen A κ hQ]

/-- Unregistered asymptotic ROM PRF security step from `DecisionModuleLWRWith`, patterned on
`[BonehLewiMontgomeryRaghunathan2013]` (primary PDF not inspected locally, awaiting primary-source
check) and `[BanerjeePeikertRosen2012]` (Section 3, Definition 3.1, printed p. 11 / PDF p. 11):
for any polynomial-time input-width schedule `inLen`, if `DecisionModuleLWRWith` holds at rank `d`
(`n = 1`) for every polynomially bounded sample count `m`, then no uniform strict oracle-PPT
adversary distinguishes `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉` from a random function in the
random-oracle model. -/
theorem lwrRomWordPRF_secure_of_decisionModuleLWRWith {d q p inLen : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))}
    (hlwr : ∀ {m : ℕ → ℕ}, PolynomiallyBounded m →
      DecisionModuleLWRWith m d (fun _ => 1) q p
        (fun κ => (secretLaw κ).map fun s j _ => s j))
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    Game.Indistinguishable
      (lwrRomWordRealGame d q p inLen secretLaw)
      (lwrRomWordIdealGame d q p inLen)
      (IsOraclePPT encBool) := by
  intro A hA
  obtain ⟨c, e, hbounds⟩ := hA.query_bounds
  exact negligible_of_le
    (hlwr (by growth_poly : PolynomiallyBounded fun κ => c * (κ + 2) ^ e) _
      (isPPT_lwrRomWordDistinguisher (fun κ => c * (κ + 2) ^ e) d q p inLen hinLen hA))
    (fun κ => lwrRomWordPRF_advantage_le (fun κ => c * (κ + 2) ^ e) d q p inLen secretLaw A κ
      (by simpa using (hbounds κ []).1))

end ROMPRF

/-! ### 3. Standard-Model Adaptive PRF via GGM on the Binary-Secret LWR PRG -/

section GGMPRF

/-- Interpret a bit string `seed : List Bool` as a binary LWR secret vector in `(ZMod q)^κ`. -/
@[expose] def lwrBinarySecret (q : ℕ) (seed : List Bool) : Fin seed.length → ZMod q :=
  fun j => if seed[j] then 1 else 0

/-- Algebraic LWR PRG output `s ↦ (i ↦ ZMod.modulusSwitch (2 ^ wp κ) (A κ i ⬝ᵥ s))`
([BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7). -/
@[expose] def lwrPRGVec (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) :
    Fin (m seed.length) → ZMod (2 ^ wp seed.length) := fun i =>
  ZMod.modulusSwitch (2 ^ wp seed.length) (A seed.length i ⬝ᵥ lwrBinarySecret (q seed.length) seed)

/-- Bit-pack a vector in `(ZMod (2 ^ wp))^m` into `m * wp` bits via `BitString.lowBits`. -/
@[expose] def lwrPackModPow2Vec {m : ℕ} (wp : ℕ) (v : Fin m → ZMod (2 ^ wp)) : List Bool :=
  (List.ofFn fun i => BitString.lowBits wp (v i).val).flatten

/-- Bit-level LWR PRG obtained by packing `lwrPRGVec m q wp A seed` into `2 * seed.length` bits
([BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7). -/
@[expose] def lwrPRG (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) : List Bool :=
  lwrPackModPow2Vec (wp seed.length) (lwrPRGVec m q wp A seed)

/-- Binary encoding of nested natural-number matrix rows `List (List ℕ)` (a framed list of framed
rows, each entry encoded in binary) used by `lwrPRG`. -/
abbrev encLWRMatrix : List (List ℕ) ↪ List Bool := encList (encList encNat)

/-- Output distribution of the algebraic LWR PRG on a uniform binary seed in `{0, 1}^κ`. -/
@[expose] noncomputable def lwrPRGOutputDist (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ) :
    PMF (Fin (m κ) → ZMod (2 ^ wp κ)) :=
  (PMF.uniformOfFintype (Fin κ → Bool)).map fun s i =>
    ZMod.modulusSwitch (2 ^ wp κ) (A κ i ⬝ᵥ fun j => if s j then 1 else 0)

/-- The bit-packed LWR PRG doubles the seed length when `m κ * wp κ = 2 * κ`. -/
theorem length_lwrPRG {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ) (seed : List Bool) :
    (lwrPRG m q wp A seed).length = 2 * seed.length := by
  simp only [lwrPRG, lwrPackModPow2Vec, List.length_flatten, List.map_ofFn, Function.comp_def,
    BitString.length_lowBits, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hmwp]

/-- Packing a uniform vector in `(ZMod (2 ^ wp))^m` gives `BitString.uniformList (m * wp)`. -/
theorem map_lwrPackModPow2Vec_uniform (m wp : ℕ) :
    (PMF.uniformOfFintype (Fin m → ZMod (2 ^ wp))).map (lwrPackModPow2Vec wp) =
      BitString.uniformList (m * wp) := by
  induction m with
  | zero => simp [lwrPackModPow2Vec, PMF.map, Function.comp_def]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m * wp) wp, BitString.uniformList_add,
      ← PMF.pi_uniformOfFintype,
      PMF.pi_fin_succ, PMF.map_bind, ← BitString.uniformOfFintype_map_lowBits wp, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun hd => ?_)
    simp only [PMF.map_comp, PMF.pi_uniformOfFintype, ← ih, Function.comp_def]
    exact congrArg (PMF.map · _) (funext fun _ => by simp [lwrPackModPow2Vec, List.ofFn_succ])

/-- The generator ensemble of `lwrPRG` is the bit-packed pushforward of `lwrPRGOutputDist`. -/
theorem generatorEnsemble_lwrPRG (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ) :
    generatorEnsemble (lwrPRG m q wp A) κ =
      (lwrPRGOutputDist m q wp A κ).map (lwrPackModPow2Vec (wp κ)) := by
  simp only [generatorEnsemble, BitString.uniformList, lwrPRGOutputDist, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun s => ?_)
  have hstep : ∀ (seed : List Bool) (h : seed.length = κ),
      lwrPRG m q wp A seed = lwrPackModPow2Vec (wp κ) fun i =>
        ZMod.modulusSwitch (2 ^ wp κ)
          (A κ i ⬝ᵥ fun j => if seed[j.val]'(h.symm ▸ j.isLt) then 1 else 0) :=
    fun _ h => h ▸ rfl
  simp [hstep (List.ofFn s) List.length_ofFn]

private def lwrPRGWord (q wp : ℕ → ℕ) (rows : ℕ → List (List ℕ)) (seed : List Bool) : List Bool :=
  (rows seed.length).flatMap fun row =>
    BitString.lowBits (wp seed.length)
      (ZMod.modulusSwitchResidue (q seed.length) (2 ^ wp seed.length)
        ((((row.zip seed).map fun p => if p.2 then p.1 else 0).sum : ℕ) : ℤ))

private theorem lwrPRG_eq_lwrPRGWord {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) :
    lwrPRG m q wp A seed = lwrPRGWord q wp
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val) seed := by
  rw [lwrPRG, lwrPackModPow2Vec, lwrPRGWord, List.flatten_eq_flatMap, List.ofFn_eq_map,
    List.flatMap_map, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  simp only [id_eq, lwrPRGVec,
    ZMod.modulusSwitchResidue_eq_val (NeZero.pos (q seed.length)) (Nat.two_pow_pos _)]
  congr 3
  rw [show ((List.ofFn fun j : Fin seed.length => (A seed.length i j).val).zip seed).map
        (fun p => if p.2 then p.1 else 0) =
      List.ofFn fun j : Fin seed.length => if seed[j] then (A seed.length i j).val else 0 from
      List.ext_getElem (by simp) fun k hk _ => by simp [List.getElem_zip],
    List.sum_ofFn, Int.cast_natCast, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by cases h : seed[j] <;> simp [lwrBinarySecret, h]

/-- Evaluating `lwrPRG m q wp A` is deterministic polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lwrPRG {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix) :
    ComputableInPolyTime (lwrPRG m q wp A) encBits encBits := by
  have _ : ComputableInPolyTime (fun z : List Bool × List ℕ =>
      ((((z.2.zip z.1).map fun p => if p.2 then p.1 else 0).sum : ℕ) : ℤ))
      (encProd encBits (encList encNat)) encIntBin :=
    .comp .intBin_natCast <| .comp .binary_sum <| (ComputableInPolyTime.map (by realize_ppt :
      ComputableInPolyTime (fun p : ℕ × Bool => if p.2 then p.1 else 0)
        (encProd encNat encBool) encNat)).comp (by realize_ppt)
  exact (by realize_ppt [lwrPRGWord] :
    ComputableInPolyTime (lwrPRGWord q wp _) encBits encBits).of_enc_eq fun seed =>
      congrArg encBits (lwrPRG_eq_lwrPRGWord A seed)

/-- Fixed-matrix binary-secret LWR pseudorandom-generator hardness assumption (novel to this
library; closest source: [BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7): for
uniform binary secrets `s ∈ {0, 1}^κ`, `lwrPRGOutputDist m q wp A κ` is computationally
indistinguishable from uniform over `(ZMod (2^{wp κ}))^{m κ}` (encoded via `encList encNat`).
Differs from Eq. (1.6) (uniform secrets `s ∈ ℤ_q^n`, random-matrix LWE parameters) by fixing a
deterministic matrix family `A κ` and restricting to binary secrets; neither form implies the other
without fixing `A` and taking binary secrets, and plausibility holds for well-chosen hard `A κ`
(not for degenerate `A = 0`). -/
@[expose] def FixedMatrixBinaryLWR (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable
    (fun κ => (lwrPRGOutputDist m q wp A κ).map fun v =>
      encList encNat (List.ofFn fun i => (v i).val))
    (fun κ => (PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
      encList encNat (List.ofFn fun i => (v i).val))

/-- Word-level bit-packing map turning an `encList encNat`-encoded residue vector into packed
`BitString.lowBits (wp κ)` bit strings. -/
@[expose] def lwrPackWord (wp : ℕ → ℕ) (κ : ℕ) (w : List Bool) : List Bool :=
  ((Decoder.list Decoder.nat).decode w).flatMap (BitString.lowBits (wp κ))

/-- Evaluating `lwrPackWord wp` is polynomial-time computable when `wp` is unary polynomial-time. -/
theorem computableInPolyTime_lwrPackWord {wp : ℕ → ℕ}
    (hwp : ComputableInPolyTime wp encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => lwrPackWord wp p.1 p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [lwrPackWord]

/-- Pushing an encoded residue-vector distribution through `lwrPackWord wp κ` yields the
bit-packed pushforward under `lwrPackModPow2Vec (wp κ)`. -/
theorem map_lwrPackWord_encodeVec {m : ℕ} (wp : ℕ → ℕ) (κ : ℕ)
    (μ : PMF (Fin m → ZMod (2 ^ wp κ))) :
    (μ.map fun v => encList encNat (List.ofFn fun i => (v i).val)).map (lwrPackWord wp κ) =
      μ.map (lwrPackModPow2Vec (wp κ)) :=
  (PMF.map_comp ..).trans <| congrArg (PMF.map · μ) <| funext fun _ => by
    simp [lwrPackWord, Decoder.decode_enc, lwrPackModPow2Vec, List.flatten_eq_flatMap,
      List.ofFn_eq_map, List.flatMap_map]

/-- Fixed-matrix binary-secret LWR GGM instantiation step under `FixedMatrixBinaryLWR`: whenever
`m * wp = 2κ`, `q, wp, A` are polynomial-time computable, and `FixedMatrixBinaryLWR m q wp A`
holds, instantiating the GGM construction ([GGM1986]) with `lwrPRG` (patterned on
[BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7) yields a `PseudorandomFunction`. -/
theorem lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR
    {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix)
    (hprg : FixedMatrixBinaryLWR m q wp A) :
    PseudorandomFunction (GGM.eval (lwrPRG m q wp A)) := by
  have hind := hprg.map (f := lwrPackWord wp) (computableInPolyTime_lwrPackWord hwp)
  simp only [map_lwrPackWord_encodeVec, ← generatorEnsemble_lwrPRG,
    map_lwrPackModPow2Vec_uniform, hmwp] at hind
  exact GGM.pseudorandomFunction_of_indistinguishable
    (computableInPolyTime_lwrPRG A hq hwp hA) (length_lwrPRG A hmwp) hind

end GGMPRF

end Cslib.Crypto
