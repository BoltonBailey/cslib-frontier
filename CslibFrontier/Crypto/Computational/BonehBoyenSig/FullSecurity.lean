/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig.FullWord
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Adaptive strong and existential security of Full Boneh–Boyen signatures under `QSDHHard`

Uniform strict-PPT Type-1 and Type-2 `q`-SDH reductions (`fullType1QSDHAdversary`,
`fullType2QSDHAdversary`) for the word-level Full Boneh–Boyen signature scheme (`FullWord.lean`),
exact distributional equalities linking them to the typed reductions `fullType1ToSDH` and
`fullType2ToSDH` (`FullAdaptive.lean`), concrete family-level adaptive `sEUF-CMA` reduction, and
asymptotic `FullSUFCMA` and `FullEUFCMA` security under `QSDHHard` (after Boneh–Boyen,
EUROCRYPT 2004 / J. Cryptology 2008; `#5739`, `#5293`).

## Scope

This module rests on the library-novel word-level `q`-SDH assumption `QSDHHard` (over an arbitrary
polynomially sized descriptor setup law `setup : ℕ → PMF P.G₀.Desc`, with `x` drawn from `ZMod q`
including `0` and fixed second-group generator `g₁ = P.G₁.generator d`). No primary-source section
or theorem locators from Boneh–Boyen (2004/2008) were inspected locally against a PDF:
- The `1 / q` and `1 / (q - 1)` statistical losses of `FullAdaptive` are bounded internally using
  the trivial strict-PPT `0`-SDH guesser `qsdhGuessGen`, so `QSDHHard.fullSufCma` needs no extra
  super-polynomial group-order hypothesis.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.fullType1QSDHAdversary`,
  `Cslib.Crypto.BonehBoyenSig.fullType2QSDHAdversary`: uniform strict-PPT Type-1 and Type-2 `q`-SDH
  reductions from adaptive word-level forgers.

## Main results

* `Cslib.Crypto.BonehBoyenSig.isPPT_fullType1QSDHAdversary`,
  `Cslib.Crypto.BonehBoyenSig.isPPT_fullType2QSDHAdversary`: uniform strict-PPT certificates for
  the Type-1 and Type-2 `q`-SDH reductions.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaWordGame_le`: concrete family-level
  adaptive `sEUF-CMA` security reduction to `qsdhGame`.
* `Cslib.Crypto.BonehBoyenSig.QSDHHard.fullSufCma`,
  `Cslib.Crypto.BonehBoyenSig.QSDHHard.fullEufCma`: asymptotic adaptive `sEUF-CMA` and `EUF-CMA`
  security of word-level Full Boneh–Boyen signatures under `QSDHHard`.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73; expanded version in *Journal of Cryptology* 21(2), pp. 149–177, 2008.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023] (Attack Game 13.1, Section 13.1.1; `#5739`).
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Polynomial Finset Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared modular-arithmetic, list-search, and polynomial helpers -/

private theorem option_map_find?_eq_of_map_eq {α β γ : Type*} (f : α → γ) (g : β → γ)
    (p : α → Bool) (r : β → Bool) (hpred : ∀ a b, f a = g b → p a = r b) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.map f = l₂.map g →
      Option.map f (l₁.find? p) = Option.map g (l₂.find? r)
  | [], [], _ => rfl
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl
  | a :: l₁, b :: l₂, hl => by
    simp only [List.map_cons, List.cons.injEq] at hl
    rw [List.find?_cons, List.find?_cons, hpred a b hl.1]
    cases r b
    · exact option_map_find?_eq_of_map_eq f g p r hpred l₁ l₂ hl.2
    · simpa using hl.1

private def dedupMod (q : ℕ) (ws : List ℕ) : List ℕ :=
  if q = 0 then []
  else ws.foldl (fun acc w => let r := w % q; if acc.contains r then acc else r :: acc) []

private theorem dedupMod_foldl_inv {q : ℕ} (hq : 0 < q) (ws : List ℕ) :
    ∀ acc, acc.Nodup → (∀ u ∈ acc, u < q) →
      let res := ws.foldl (fun acc w => let r := w % q; if acc.contains r then acc else r :: acc)
        acc
      res.Nodup ∧ (∀ u ∈ res, u < q) ∧ res.length ≤ acc.length + ws.length ∧
        ∀ u, u ∈ res ↔ u ∈ acc ∨ ∃ w ∈ ws, w % q = u := by
  induction ws with
  | nil =>
    intro acc hnd hlt
    exact ⟨hnd, hlt, by simp, fun _ => by simp⟩
  | cons w ws ih =>
    intro acc hnd hlt
    simp only [List.foldl_cons]
    by_cases hc : acc.contains (w % q) = true
    · simp only [hc, ↓reduceIte]
      have hrec := ih acc hnd hlt
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1.trans (by simp), fun u => ?_⟩
      rw [hrec.2.2.2 u]
      have hmem : w % q ∈ acc := List.contains_iff_mem.mp hc
      constructor
      · rintro (ha | ⟨w', hw', rfl⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', rfl⟩
      · rintro (ha | ⟨w', hw', rfl⟩)
        · exact Or.inl ha
        · rcases List.mem_cons.mp hw' with rfl | hw''
          · exact Or.inl hmem
          · exact Or.inr ⟨w', hw'', rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hnd' : (w % q :: acc).Nodup :=
        List.nodup_cons.mpr ⟨fun h => hc (List.contains_iff_mem.mpr h), hnd⟩
      have hlt' : ∀ u ∈ w % q :: acc, u < q := fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact Nat.mod_lt w hq
        · exact hlt u hu'
      have hrec := ih (w % q :: acc) hnd' hlt'
      refine ⟨hrec.1, hrec.2.1, ?_, fun u => ?_⟩
      · have hl := hrec.2.2.1
        simp only [List.length_cons] at hl ⊢
        omega
      · rw [hrec.2.2.2 u, List.mem_cons]
        constructor
        · rintro ((rfl | ha) | ⟨w', hw', rfl⟩)
          · exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
          · exact Or.inl ha
          · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', rfl⟩
        · rintro (ha | ⟨w', hw', rfl⟩)
          · exact Or.inl (Or.inr ha)
          · rcases List.mem_cons.mp hw' with rfl | hw''
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨w', hw'', rfl⟩

private theorem dedupMod_spec {q : ℕ} (hq : 0 < q) (ws : List ℕ) :
    (dedupMod q ws).Nodup ∧ (∀ u ∈ dedupMod q ws, u < q) ∧
      (dedupMod q ws).length ≤ ws.length ∧
      ∀ u, u ∈ dedupMod q ws ↔ ∃ w ∈ ws, w % q = u := by
  have h := dedupMod_foldl_inv hq ws [] List.nodup_nil (fun _ h => by cases h)
  simpa [dedupMod, hq.ne'] using h

@[local fun_prop]
private theorem computableInPolyTime_dedupMod {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {ws : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hws : ComputableInPolyTime ws encIn (encList encNat)) :
    ComputableInPolyTime (fun a => dedupMod (q a) (ws a)) encIn (encList encNat) := by
  let ws' : γ → List ℕ := fun a => if q a = 0 then [] else ws a
  have hws' : ComputableInPolyTime ws' encIn (encList encNat) := by realize_ppt [ws']
  have hfold : ComputableInPolyTime
      (fun a => (ws' a).foldl (fun acc w =>
        let r := w % q a; if acc.contains r then acc else r :: acc) [])
      encIn (encList encNat) :=
    (ComputableInPolyTime.foldlWith_spec (encA := encNat) (par := q) (list := ws')
      (init := fun _ => [])
      (step := fun qv acc w => let r := w % qv; if acc.contains r then acc else r :: acc)
      hq hws' (by realize_ppt) (by realize_ppt)
      (fun a pre acc => acc.length ≤ pre.length ∧ ∀ u ∈ acc, u < q a)
      (fun _ => ⟨le_rfl, fun _ h => by cases h⟩)
      (fun a pre acc w hw hinv => by
        have hqpos : 0 < q a := by
          rcases Nat.eq_zero_or_pos (q a) with hq0 | hpos
          · simp [ws', hq0] at hw
          · exact hpos
        dsimp only
        split_ifs
        · exact ⟨hinv.1.trans (by simp), hinv.2⟩
        · refine ⟨by simp only [List.length_cons, List.length_append]; omega,
            fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Nat.mod_lt w hqpos
          · exact hinv.2 u hu')
      (size := fun a => (ws' a).length * (2 * (encNat (q a)).length + 1))
      (by growth_poly)
      fun a pre acc hpre hinv =>
        length_encList_le_mul encNat (hinv.1.trans hpre.length_le) fun u hu =>
          length_encNat_mono (hinv.2 u hu).le).1
  refine hfold.of_enc_eq fun a => ?_
  dsimp only [dedupMod, ws']
  split_ifs with hq0
  · simp
  · rfl

private theorem dedupMod_toFinset_eq {q : ℕ} (hq : 0 < q) (ws : List ℕ) :
    ((dedupMod q ws).map (Nat.cast : ℕ → ZMod q)).toFinset =
      (ws.map (Nat.cast : ℕ → ZMod q)).toFinset := by
  have hspec := dedupMod_spec hq ws
  ext z
  simp only [List.mem_toFinset, List.mem_map, hspec.2.2.2]
  constructor
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, (ZMod.natCast_mod w q).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w % q, ⟨w, hw, rfl⟩, ZMod.natCast_mod w q⟩

private theorem evalCoeffList_polyProd_dedupMod {q : ℕ} (hq : 0 < q) (μ : ℕ) (ws : List ℕ)
    (α : ZMod q) :
    Polynomial.evalCoeffList α ((polyProd q μ (dedupMod q ws)).map Nat.cast) =
      (μ : ZMod q) * (shiftedProdPoly (ws.map (Nat.cast : ℕ → ZMod q)).toFinset).eval α := by
  have hspec := dedupMod_spec hq ws
  have hnd : ((dedupMod q ws).map (Nat.cast : ℕ → ZMod q)).Nodup := by
    refine List.Nodup.map_on (fun u hu v hv hcast => ?_) hspec.1
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (hspec.2.1 u hu), ZMod.val_natCast_of_lt (hspec.2.1 v hv)] at this
  rw [evalCoeffList_polyProd hq, eval_shiftedProdPoly, ← dedupMod_toFinset_eq hq ws]
  congr 1
  rw [List.prod_toFinset _ hnd]
  simp [List.map_map, Function.comp_def]

private theorem evalPowers_polyProd_dedupMod (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (μ : ℕ) (ws : List ℕ) (hws : ws.length ≤ deg) :
    let q := P.G₀.order d
    let S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
    P.G₀.evalPowers (P.G₀.elemLenBound d) d (polyProd q μ (dedupMod q ws))
      (P.G₀.powerTable d deg α) =
      P.G₀.encode d (simG₀ (SDHInput.setup P d deg α) S (μ : ZMod q)) := by
  dsimp only
  let q := P.G₀.order d
  have hpos : 0 < q := (P.G₀.prime_order d).pos
  have hspec := dedupMod_spec hpos ws
  have hflen : (polyProd q μ (dedupMod q ws)).length ≤ deg + 1 :=
    (polyProd_length_le q μ _).trans (Nat.succ_le_succ (hspec.2.2.1.trans hws))
  have hS : (ws.map (Nat.cast : ℕ → ZMod q)).toFinset.card ≤ deg :=
    (List.toFinset_card_le _).trans (by simp [hws])
  rw [P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      _ _ α (P.G₀.generator d) (by simpa using hflen) fun i _ => P.G₀.getElem_powerTable _ _ _ _,
    evalCoeffList_polyProd_dedupMod hpos μ ws α, simG₀_setup α hS (μ : ZMod q)]

private theorem evalPowers_polyDivLinear_simSig (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (μ : ℕ) (ws : List ℕ) (hws : ws.length ≤ deg)
    {w : ℕ} (hw : w ∈ ws) (hαw : α + (w : ZMod (P.G₀.order d)) ≠ 0) :
    let q := P.G₀.order d
    let S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
    P.G₀.evalPowers (P.G₀.elemLenBound d) d
      (polyDivLinear q (w % q) (polyProd q μ (dedupMod q ws))).1 (P.G₀.powerTable d deg α) =
      P.G₀.encode d (simSig (SDHInput.setup P d deg α) S (μ : ZMod q) (w : ZMod q)) := by
  dsimp only
  let q := P.G₀.order d
  have hq : q.Prime := P.G₀.prime_order d
  have : Fact q.Prime := ⟨hq⟩
  have hspec := dedupMod_spec hq.pos ws
  set f := polyProd q μ (dedupMod q ws)
  set S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
  have hflen : f.length ≤ deg + 1 :=
    (polyProd_length_le q μ _).trans (Nat.succ_le_succ (hspec.2.2.1.trans hws))
  have hqlen : (polyDivLinear q (w % q) f).1.length ≤ deg + 1 :=
    (polyDivLinear_quot_length_le f).trans hflen
  have hS : S.card ≤ deg := (List.toFinset_card_le _).trans (by simp [hws])
  have hwS : (w : ZMod q) ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)
  rw [P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      _ _ α (P.G₀.generator d) (by simpa using hqlen) fun i _ => P.G₀.getElem_powerTable _ _ _ _,
    simSig_setup α hS (μ : ZMod q) hwS hαw, weakSignVal, simG₀_setup α hS (μ : ZMod q),
    smul_smul]
  congr 2
  have hrem0 : ((polyDivLinear q (w % q) f).2 : ZMod q) = 0 := by
    have hev := evalCoeffList_polyDivLinear (m := w % q) hq.pos f (-(w : ZMod q))
    rw [ZMod.natCast_mod, neg_add_cancel, zero_mul, zero_add] at hev
    rw [← hev, evalCoeffList_polyProd_dedupMod hq.pos μ ws (-(w : ZMod q)),
      eval_shiftedProdPoly, Finset.prod_eq_zero hwS (by ring), mul_zero]
  have hev := evalCoeffList_polyDivLinear (m := w % q) hq.pos f α
  rw [ZMod.natCast_mod, hrem0, add_zero, evalCoeffList_polyProd_dedupMod hq.pos μ ws α] at hev
  apply mul_left_cancel₀ hαw
  rw [hev]
  field_simp [hαw]
  rfl

private theorem polyDivLinear_dedupMod_extract (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (μ : ℕ) (ws : List ℕ) (hws : ws.length ≤ deg) (c : ℕ)
    (hαc : α + (c : ZMod (P.G₀.order d)) ≠ 0) :
    let q := P.G₀.order d
    let S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
    let f := polyProd q μ (dedupMod q ws)
    ((polyDivLinear q c f).2 : ZMod q) = (μ : ZMod q) * (shiftedProdPoly S).eval (-(c : ZMod q)) ∧
    P.G₀.evalPowers (P.G₀.elemLenBound d) d (polyDivLinear q c f).1 (P.G₀.powerTable d deg α) =
      P.G₀.encode d (((μ : ZMod q) *
        ((shiftedProdPoly S) /ₘ (Polynomial.X - Polynomial.C (-(c : ZMod q)))).eval α) •
          P.G₀.generator d) := by
  let q := P.G₀.order d
  have hpos : 0 < q := (P.G₀.prime_order d).pos
  have hspec := dedupMod_spec hpos ws
  set f := polyProd q μ (dedupMod q ws)
  set S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
  have hrem : ((polyDivLinear q c f).2 : ZMod q) =
      (μ : ZMod q) * (shiftedProdPoly S).eval (-(c : ZMod q)) := by
    have hev := evalCoeffList_polyDivLinear (m := c) hpos f (-(c : ZMod q))
    rw [neg_add_cancel, zero_mul, zero_add] at hev
    rw [← hev, evalCoeffList_polyProd_dedupMod hpos μ ws (-(c : ZMod q))]
  refine ⟨hrem, ?_⟩
  have hqlen : (polyDivLinear q c f).1.length ≤ deg + 1 :=
    (polyDivLinear_quot_length_le f).trans
      ((polyProd_length_le q μ _).trans (Nat.succ_le_succ (hspec.2.2.1.trans hws)))
  rw [P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      _ _ α (P.G₀.generator d) (by simpa using hqlen) fun i _ => P.G₀.getElem_powerTable _ _ _ _]
  congr 2
  have hev := evalCoeffList_polyDivLinear (m := c) hpos f α
  rw [evalCoeffList_polyProd_dedupMod hpos μ ws α, hrem] at hev
  have hdiv := congrArg (Polynomial.eval α)
    (Polynomial.modByMonic_add_div (shiftedProdPoly S)
      (Polynomial.X - Polynomial.C (-(c : ZMod q))))
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_neg_eq_add] at hdiv
  apply mul_left_cancel₀ hαc
  linear_combination -hev - (μ : ZMod q) * hdiv

/-! ### Uniform strict-PPT Type-1 and Type-2 `q`-SDH reductions -/

/-- Shared caller bundle passed into `runState` for both Type-1 and Type-2 word-level `q`-SDH
reductions (`scalarNat` holds `x` for Type-1 and `y` for Type-2). -/
private structure FullTypeCaller (P : PairingGroupFamily) where
  secParam : ℕ
  desc : P.G₀.Desc
  powers : List (List Bool)
  uWord : List Bool
  scalarNat : ℕ
  polyCoeffs : List ℕ
  g₀Word : List Bool
  ws : List ℕ

private enc_structure encFullTypeCaller (P : PairingGroupFamily) : FullTypeCaller P where
  secParam : encUnary,
  desc : P.G₀.encDesc,
  powers : (encList encBits),
  uWord : encBits,
  scalarNat : encNat,
  polyCoeffs : (encList encNat),
  g₀Word : encBits,
  ws : (encList encNat)

private def fullTypeOracleStep {P : PairingGroupFamily} {Entry : Type}
    (replyFn : P.G₀.Desc → List (List Bool) → ℕ → List ℕ → ℕ → ℕ → FullSigWord)
    (mkEntry : ℕ → FullSigWord → Entry) (fb : ℕ)
    (caller : FullTypeCaller P) (request : Unit × List Bool) (st : List Entry × List ℕ) :
    List Bool × (List Entry × List ℕ) :=
  let mMod := ofBits request.2 % P.G₀.order caller.desc
  let wNat := st.2.headD fb
  let sig := replyFn caller.desc caller.powers caller.scalarNat caller.polyCoeffs wNat mMod
  (encFullSigWord sig, (mkEntry mMod sig :: st.1, st.2.tail))

private noncomputable def fullTypeRun {P : PairingGroupFamily} {Entry : Type}
    (mkPK : FullTypeCaller P → FullPublicKeyWord P)
    (replyFn : P.G₀.Desc → List (List Bool) → ℕ → List ℕ → ℕ → ℕ → FullSigWord)
    (mkEntry : ℕ → FullSigWord → Entry) (fb : ℕ)
    (A : FullForger P) (caller : FullTypeCaller P) :
    ProbComp ((ℕ × FullSigWord) × (List Entry × List ℕ)) :=
  ((A caller.secParam (mkPK caller)).runState
    (fun req st => pure (fullTypeOracleStep replyFn mkEntry fb caller req st))).run ([], caller.ws)

private def fullFindRoot (P : PairingGroupFamily) (d : P.G₀.Desc) (uWord : List Bool)
    (ws : List ℕ) : Option ℕ :=
  ws.find? fun w =>
    P.G₁.add (d, uWord, P.G₁.smul (d, w, P.G₁.encode d (P.G₁.generator d))) == P.G₁.encode d 0

@[local fun_prop]
private theorem computableInPolyTime_fullFindRoot (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {uWord : γ → List Bool} {ws : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hu : ComputableInPolyTime uWord encIn encBits)
    (hws : ComputableInPolyTime ws encIn (encList encNat)) :
    ComputableInPolyTime (fun a => fullFindRoot P (d a) (uWord a) (ws a))
      encIn (encSilentOption encNat) := by
  realize_ppt [fullFindRoot]

private noncomputable def fullType1Reply (P : PairingGroupFamily) (d : P.G₀.Desc)
    (powers : List (List Bool)) (xNat : ℕ) (polyCoeffs : List ℕ) (wNat mNat : ℕ) : FullSigWord :=
  let q := P.G₀.order d
  let xm := (xNat + mNat) % q
  if xm = 0 then ⟨P.G₀.encode d 0, 0⟩
  else
    let r := (xm * BinaryGcd.modInv (wNat % q) q) % q
    let rInv := BinaryGcd.modInv r q
    let cap := P.G₀.elemLenBound d
    let simSigWord := P.G₀.evalPowers cap d (polyDivLinear q (wNat % q) polyCoeffs).1 powers
    ⟨P.G₀.smul (d, rInv, simSigWord), r⟩

private def fullType1RecoverYNat (q mᵢ rᵢ mStar rStar : ℕ) : ℕ :=
  let dm := (mStar % q + (q - mᵢ % q)) % q
  let dr := (rᵢ % q + (q - rStar % q)) % q
  (dm * BinaryGcd.modInv dr q) % q

private def fullType1LogExtractWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (powers : List (List Bool)) (uWord : List Bool) (mStar rStar : ℕ)
    (logRev : List (ℕ × ℕ)) : ℕ × List Bool :=
  let q := P.G₀.order d
  match logRev.reverse.find? fun p =>
      (rStar % q != p.2 % q) &&
        (P.G₁.smul (d, fullType1RecoverYNat q p.1 p.2 mStar rStar,
          P.G₁.encode d (P.G₁.generator d)) == uWord) with
  | some p =>
      let recY := fullType1RecoverYNat q p.1 p.2 mStar rStar
      ((1 + (q - recY % q)) % q, powers.getD 0 [])
  | none => (0, P.G₀.encode d 0)

private def fullType1PK (P : PairingGroupFamily) (caller : FullTypeCaller P) :
    FullPublicKeyWord P :=
  ⟨caller.desc, caller.g₀Word,
    P.G₁.smul (caller.desc, caller.scalarNat, P.G₁.encode caller.desc (P.G₁.generator caller.desc)),
    caller.uWord⟩

/-- Uniform strict-PPT **Type-1 `q`-SDH reduction** for adaptive Full Boneh–Boyen signatures:
embeds `α` in `y` (`v := inp.uWord`), samples `qₛ n` nonzero exponents `ws` via
`P.G₀.sampleNonzeroExp`, catches any root hit `α + w = 0`, otherwise draws `x ← sampleExp`,
`μ ← sampleNonzeroExp`, builds `f = polyProd q μ (dedupMod q ws)` and `g₀' = evalPowers f powers`,
runs `A` with the simulated Type-1 signing oracle, and extracts `α` from any Type-1 collision. -/
noncomputable def fullType1QSDHAdversary (P : PairingGroupFamily) (qₛ : ℕ → ℕ)
    (A : FullForger P) : QSDHAdversary P := fun n inp =>
  let d := inp.desc
  let q := P.G₀.order d
  if inp.uWord == P.G₁.encode d 0 then
    return (1, inp.powers.getD 0 [])
  else do
    let ws ← OracleComp.replicate (qₛ n) (P.G₀.sampleNonzeroExp n d)
    match fullFindRoot P d inp.uWord ws with
    | some w => return (1 + w, inp.powers.getD 0 [])
    | none => do
      let x ← P.G₀.sampleExp n d
      let μ ← P.G₀.sampleNonzeroExp n d
      let cap := P.G₀.elemLenBound d
      let f := polyProd q μ (dedupMod q ws)
      let g₀Word := P.G₀.evalPowers cap d f inp.powers
      let caller : FullTypeCaller P := ⟨n, d, inp.powers, inp.uWord, x, f, g₀Word, ws⟩
      let ((mStar, sStar), st) ←
        fullTypeRun (fullType1PK P) (fullType1Reply P) (fun m s => (m, s.salt)) 1 A caller
      return fullType1LogExtractWord P d inp.powers inp.uWord mStar sStar.salt st.1

private noncomputable def fullType2Reply (P : PairingGroupFamily) (d : P.G₀.Desc)
    (powers : List (List Bool)) (yNat : ℕ) (polyCoeffs : List ℕ) (wNat mNat : ℕ) : FullSigWord :=
  let q := P.G₀.order d
  let wm := (wNat % q + (q - mNat % q)) % q
  let r := (wm * BinaryGcd.modInv (yNat % q) q) % q
  let cap := P.G₀.elemLenBound d
  let simSigWord := P.G₀.evalPowers cap d (polyDivLinear q (wNat % q) polyCoeffs).1 powers
  ⟨simSigWord, r⟩

private noncomputable def fullType2LogExtractWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (powers : List (List Bool)) (uWord : List Bool) (f : List ℕ) (yNat mStar : ℕ)
    (sStar : FullSigWord) (logRev : List ℕ) : ℕ × List Bool :=
  let q := P.G₀.order d
  match logRev.reverse.find? fun mᵢ =>
      P.G₁.add (d, uWord, P.G₁.smul (d, mᵢ, P.G₁.encode d (P.G₁.generator d))) ==
        P.G₁.encode d 0 with
  | some mᵢ => (1 + mᵢ, powers.getD 0 [])
  | none =>
      let c := (mStar + yNat * sStar.salt) % q
      let divRes := polyDivLinear q c f
      if divRes.2 = 0 then (c, P.G₀.encode d 0)
      else
        let cap := P.G₀.elemLenBound d
        let qPow := P.G₀.evalPowers cap d divRes.1 powers
        let sigWord := if P.isElem₀ (d, sStar.sigWord) then sStar.sigWord else P.G₀.encode d 0
        let diff := P.G₀.add (d, sigWord, P.G₀.smul (d, q - 1, qPow))
        (c, P.G₀.smul (d, BinaryGcd.modInv divRes.2 q, diff))

private def fullType2PK (P : PairingGroupFamily) (caller : FullTypeCaller P) :
    FullPublicKeyWord P :=
  ⟨caller.desc, caller.g₀Word, caller.uWord,
    P.G₁.smul (caller.desc, caller.scalarNat, P.G₁.encode caller.desc (P.G₁.generator caller.desc))⟩

/-- Uniform strict-PPT **Type-2 `q`-SDH reduction** for adaptive Full Boneh–Boyen signatures:
embeds `α` in `x` (`u := inp.uWord`), samples `qₛ n` exponents `ws` via `P.G₀.sampleExp`, catches
any root hit `α + w = 0`, otherwise draws `y, μ ← sampleNonzeroExp`, builds
`f = polyProd q μ (dedupMod q ws)` and `g₀' = evalPowers f powers`, runs `A` with the simulated
Type-2 signing oracle, and extracts an SDH pair from a logged root hit or fresh forgery. -/
noncomputable def fullType2QSDHAdversary (P : DecodablePairingGroupFamily) (qₛ : ℕ → ℕ)
    (A : FullForger P.toPairingGroupFamily) : QSDHAdversary P.toPairingGroupFamily :=
  fun n inp => do
  let d := inp.desc
  let q := P.G₀.order d
  let ws ← OracleComp.replicate (qₛ n) (P.G₀.sampleExp n d)
  match fullFindRoot P.toPairingGroupFamily d inp.uWord ws with
  | some w => return (1 + w, inp.powers.getD 0 [])
  | none => do
    let y ← P.G₀.sampleNonzeroExp n d
    let μ ← P.G₀.sampleNonzeroExp n d
    let cap := P.G₀.elemLenBound d
    let f := polyProd q μ (dedupMod q ws)
    let g₀Word := P.G₀.evalPowers cap d f inp.powers
    let caller : FullTypeCaller P.toPairingGroupFamily :=
      ⟨n, d, inp.powers, inp.uWord, y, f, g₀Word, ws⟩
    let ((mStar, sStar), st) ←
      fullTypeRun (fullType2PK P.toPairingGroupFamily) (fullType2Reply P.toPairingGroupFamily)
        (fun m _ => m) 0 A caller
    return fullType2LogExtractWord P d inp.powers inp.uWord f y mStar sStar st.1

/-! ### Uniform strict-PPT certificates for the Type-1 and Type-2 reductions -/

private theorem isPPTOn_fullTypeRun (P : PairingGroupFamily) {Entry : Type}
    (encEntry : Entry ↪ List Bool)
    (mkPK : FullTypeCaller P → FullPublicKeyWord P)
    (hmkPK : ComputableInPolyTime mkPK (encFullTypeCaller P) (encFullPublicKeyWord P))
    (replyFn : P.G₀.Desc → List (List Bool) → ℕ → List ℕ → ℕ → ℕ → FullSigWord)
    (hreply : ComputableInPolyTime
      (fun p : P.G₀.Desc × List (List Bool) × ℕ × List ℕ × ℕ × ℕ =>
        encFullSigWord (replyFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))
      (encProd P.G₀.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encList encNat) (encProd encNat encNat))))) encBits)
    (mkEntry : ℕ → FullSigWord → Entry) (fb : ℕ) (hfb : (encNat fb).length ≤ 2)
    (hstep : ComputableInPolyTime
      (fun p : FullTypeCaller P × (Unit × List Bool) × (List Entry × List ℕ) =>
        fullTypeOracleStep replyFn mkEntry fb p.1 p.2.1 p.2.2)
      (encHandlerCall (encFullTypeCaller P) (encFinEnum Unit)
        (encProd (encList encEntry) (encList encNat)))
      (encProd encBits (encProd (encList encEntry) (encList encNat))))
    (cE dE : ℕ)
    (hEntryLen : ∀ (caller : FullTypeCaller P) (mMod wNat : ℕ),
      mMod < P.G₀.order caller.desc →
      (encEntry (mkEntry mMod (replyFn caller.desc caller.powers caller.scalarNat
        caller.polyCoeffs wNat mMod))).length ≤
        cE * (encNat (P.G₀.order caller.desc)).length + dE)
    {A : FullForger P} (hA : A.IsPPT) :
    IsPPTOn (encFullTypeCaller P)
      (encProd (encProd encNat encFullSigWord) (encProd (encList encEntry) (encList encNat)))
      (fullTypeRun mkPK replyFn mkEntry fb A) := by
  unfold fullTypeRun
  obtain ⟨cR, dR, hlenR⟩ := hreply.polyBounded_length.exists_le
  let qLen (caller : FullTypeCaller P) : ℕ := (encNat (P.G₀.order caller.desc)).length
  let wsMax (caller : FullTypeCaller P) : ℕ := (encList encNat caller.ws).length + 2
  let argLen (caller : FullTypeCaller P) : ℕ :=
    2 * (P.G₀.encDesc caller.desc).length + 2 * (encList encBits caller.powers).length +
      2 * (encNat caller.scalarNat).length + 2 * (encList encNat caller.polyCoeffs).length +
      2 * wsMax caller + qLen caller + 64
  let resources (caller : FullTypeCaller P) (_req : List Bool) : ℕ :=
    max (cR * (argLen caller + 1) ^ dR) (8 * (cE * qLen caller + dE) + 32)
  let invariant (caller : FullTypeCaller P) (st : List Entry × List ℕ) : Prop :=
    ∀ w ∈ st.2, (encNat w).length ≤ wsMax caller
  refine IsOraclePPTOn.isPPTOn_runState hA
    (prepare := fun caller : FullTypeCaller P => (caller.secParam, mkPK caller))
    (by have _ := hmkPK; realize_ppt) hstep.isPPTOn (by realize_ppt) invariant
    (fun caller w hw => (length_le_encList_of_mem encNat hw).trans (Nat.le_add_right _ _))
    (resources := resources) (by realize_ppt [resources, argLen, wsMax, qLen]) ?_
  intro caller request state hinv result hres
  obtain rfl : result = fullTypeOracleStep replyFn mkEntry fb caller request state := by
    simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hres
  rcases state with ⟨logRev, rem⟩
  dsimp only [fullTypeOracleStep]
  have hpos : 0 < P.G₀.order caller.desc := (P.G₀.prime_order caller.desc).pos
  set mMod := ofBits request.2 % P.G₀.order caller.desc
  set wNat := rem.headD fb
  set sig := replyFn caller.desc caller.powers caller.scalarNat caller.polyCoeffs wNat mMod
  have hinv' : ∀ w ∈ rem.tail, (encNat w).length ≤ wsMax caller :=
    fun w hw => hinv w (List.mem_of_mem_tail hw)
  have hmLen : (encNat mMod).length ≤ qLen caller := length_encNat_mono (Nat.mod_lt _ hpos).le
  have hwLen : (encNat wNat).length ≤ wsMax caller := by
    cases hrem : rem with
    | nil =>
      simp only [wNat, hrem, List.headD_nil, wsMax]
      omega
    | cons hd tl =>
      simp only [wNat, hrem, List.headD_cons]
      exact hinv hd (hrem ▸ List.mem_cons_self)
  have hreplyLen : (encFullSigWord sig).length ≤ resources caller request.2 := by
    refine (hlenR (caller.desc, caller.powers, caller.scalarNat, caller.polyCoeffs, wNat,
      mMod)).trans ((Nat.mul_le_mul_left cR (Nat.pow_le_pow_left ?_ dR)).trans (le_max_left _ _))
    dsimp only [argLen]
    enc_len
  have heLen : (encEntry (mkEntry mMod sig)).length ≤ cE * qLen caller + dE :=
    hEntryLen caller mMod wNat (Nat.mod_lt _ hpos)
  have htail : (encList encNat rem.tail).length ≤ (encList encNat rem).length := by
    cases rem <;> simp [encList_cons]
  have hstateLen : (encProd (encList encEntry) (encList encNat)
        (mkEntry mMod sig :: logRev, rem.tail)).length ≤
      (encProd (encList encEntry) (encList encNat) (logRev, rem)).length +
        resources caller request.2 := by
    refine (?_ : _ ≤ (encProd (encList encEntry) (encList encNat) (logRev, rem)).length +
        (8 * (cE * qLen caller + dE) + 32)).trans (Nat.add_le_add_left (le_max_right _ _) _)
    enc_len
  exact ⟨hinv', hreplyLen, hstateLen⟩

@[local fun_prop]
private theorem computableInPolyTime_fullType1LogExtractWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List (List Bool) × List Bool × ℕ × ℕ × List (ℕ × ℕ) =>
        fullType1LogExtractWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd P.G₀.encDesc (encProd (encList encBits) (encProd encBits
        (encProd encNat (encProd encNat (encList (encProd encNat encNat)))))))
      (encProd encNat encBits) := by
  realize_ppt [fullType1LogExtractWord, fullType1RecoverYNat]

/-- **Uniform strict-PPT certificate for the Type-1 `q`-SDH reduction**: whenever `qₛ` is
computable in polynomial time in unary and `A` is `FullForger.IsPPT`, `fullType1QSDHAdversary` is
`QSDHAdversary.IsPPT`. -/
theorem isPPT_fullType1QSDHAdversary (P : PairingGroupFamily) {qₛ : ℕ → ℕ}
    (hqₛ : ComputableInPolyTime qₛ encUnary encUnary) {A : FullForger P} (hA : A.IsPPT) :
    QSDHAdversary.IsPPT (fullType1QSDHAdversary P qₛ A) := by
  have _ := isPPTOn_fullTypeRun P (encProd encNat encNat) (fullType1PK P)
    (by realize_ppt [fullType1PK]) (fullType1Reply P) (by realize_ppt [fullType1Reply])
    (fun m s => (m, s.salt)) 1 (Nat.le_succ 1)
    (by realize_ppt [encHandlerCall, fullTypeOracleStep, fullType1Reply]) 4 8
    (fun caller mMod wNat hm => by
      have hpos : 0 < P.G₀.order caller.desc := (P.G₀.prime_order caller.desc).pos
      have hsalt : (fullType1Reply P caller.desc caller.powers caller.scalarNat
          caller.polyCoeffs wNat mMod).salt < P.G₀.order caller.desc := by
        dsimp only [fullType1Reply]
        split_ifs
        · exact hpos
        · exact Nat.mod_lt _ hpos
      have hmL := length_encNat_mono hm.le
      have hsL := length_encNat_mono hsalt.le
      enc_len) hA
  rw [QSDHAdversary.IsPPT]
  realize_ppt [fullType1QSDHAdversary]

@[local fun_prop]
private theorem computableInPolyTime_fullType2LogExtractWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List (List Bool) × List Bool × List ℕ × ℕ × ℕ × FullSigWord × List ℕ =>
        fullType2LogExtractWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
      (encProd P.G₀.encDesc (encProd (encList encBits) (encProd encBits (encProd (encList encNat)
        (encProd encNat (encProd encNat (encProd encFullSigWord (encList encNat))))))))
      (encProd encNat encBits) := by
  realize_ppt [fullType2LogExtractWord]

/-- **Uniform strict-PPT certificate for the Type-2 `q`-SDH reduction**: whenever `qₛ` is
computable in polynomial time in unary and `A` is `FullForger.IsPPT`, `fullType2QSDHAdversary` is
`QSDHAdversary.IsPPT`. -/
theorem isPPT_fullType2QSDHAdversary (P : DecodablePairingGroupFamily) {qₛ : ℕ → ℕ}
    (hqₛ : ComputableInPolyTime qₛ encUnary encUnary)
    {A : FullForger P.toPairingGroupFamily} (hA : A.IsPPT) :
    QSDHAdversary.IsPPT (fullType2QSDHAdversary P qₛ A) := by
  have _ := isPPTOn_fullTypeRun P.toPairingGroupFamily encNat
    (fullType2PK P.toPairingGroupFamily) (by realize_ppt [fullType2PK])
    (fullType2Reply P.toPairingGroupFamily) (by realize_ppt [fullType2Reply])
    (fun m _ => m) 0 (Nat.zero_le 2)
    (by realize_ppt [encHandlerCall, fullTypeOracleStep, fullType2Reply]) 1 0
    (fun _ _ _ hm => by simpa using length_encNat_mono hm.le) hA
  rw [QSDHAdversary.IsPPT]
  realize_ppt [fullType2QSDHAdversary]

/-! ### Shared simulation bridge and exact `PMF` law equalities -/

private theorem decide_qsdhRootHit_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (cNat : ℕ) (cZ : ZMod (P.G₀.order d))
    (hc : (cNat : ZMod (P.G₀.order d)) = cZ) :
    decide (α + (cNat : ZMod (P.G₀.order d)) ≠ 0 ∧
      (P.G₀.powerTable d deg α).getD 0 [] =
        P.G₀.encode d ((α + (cNat : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)) =
    @decide (IsSDHSolution P d α (cZ, (SDHInput.setup P d deg α).g0Pow 0))
      (Classical.propDecidable _) := by
  classical
  rw [P.G₀.getD_powerTable d deg α (Nat.zero_le _), Bool.eq_iff_iff, decide_eq_true_eq,
    decide_eq_true_eq]
  simp only [IsSDHSolution, SDHInput.setup, hc, (P.G₀.encode_injective d).eq_iff, Fin.val_zero,
    pow_zero, one_smul]

private theorem runWith_word_toTyped_sim {S_W S_T : Type}
    {P : DecodablePairingGroupFamily} {d : P.G₀.Desc}
    (oW : Unit × List Bool → StateT S_W PMF (List Bool))
    (oT : ZMod (P.G₀.order d) → StateT S_T PMF (FullSig (P.G₀.Carrier d) (P.G₀.order d)))
    (rel : S_W → S_T → ℕ → Prop)
    (hstep : ∀ req sW sT k, rel sW sT (k + 1) →
      ∃ sig : FullSig (P.G₀.Carrier d) (P.G₀.order d), ∃ sW' sT',
        oW req sW = PMF.pure (encFullSigWord ⟨P.G₀.encode d sig.sig, sig.salt.val⟩, sW') ∧
        oT (ofBits req.2 : ZMod (P.G₀.order d)) sT = PMF.pure (sig, sT') ∧
        rel sW' sT' k)
    (postW : (ℕ × FullSigWord) × S_W → Bool)
    (postT : (ZMod (P.G₀.order d) × FullSig (P.G₀.Carrier d) (P.G₀.order d)) × S_T → Bool)
    (hpost : ∀ p sW sT k, rel sW sT k →
      postW (p, sW) = postT (((p.1 : ZMod (P.G₀.order d)),
        ⟨(P.decode₀ d p.2.sigWord).getD 0, (p.2.salt : ZMod (P.G₀.order d))⟩), sT)) :
    ∀ {k : ℕ} (prog : FunctionOracleComp Unit (ℕ × FullSigWord)) (_ : prog.IsQueryBounded k)
      (sW : S_W) (sT : S_T), rel sW sT k →
      (ProbOracleComp.runWith oW prog sW).map postW =
        (ProbOracleComp.runWith oT
          ((fun p : ℕ × FullSigWord => ((p.1 : ZMod (P.G₀.order d)),
            ⟨(P.decode₀ d p.2.sigWord).getD 0, (p.2.salt : ZMod (P.G₀.order d))⟩)) <$>
            OracleComp.interpret
              (OracleComp.sumHandler
                (fun j => ProbOracleComp.sample (ProbComp.unifFin j))
                (fun req : Unit × List Bool =>
                  (fun s : FullSig (P.G₀.Carrier d) (P.G₀.order d) =>
                    encFullSigWord ⟨P.G₀.encode d s.sig, s.salt.val⟩) <$>
                    ProbOracleComp.query (ofBits req.2 : ZMod (P.G₀.order d))))
              prog) sT).map postT := by
  intro k prog hqb sW sT hrel
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_interpret_sumHandler, PMF.map_comp]
  induction hqb generalizing sW sT with
  | pure a n =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Function.comp_apply]
    exact congrArg PMF.pure (hpost a sW sT n hrel)
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      have hqeq :
          (OracleComp.query (spec := probOracleSpec (fun _ : Unit × List Bool => List Bool))
            (Sum.inl m)) = ProbOracleComp.sample (OracleComp.query (spec := unifSpec) m) :=
        (OracleComp.substitute_query
          (fun k => OracleComp.query
            (spec := probOracleSpec (fun _ : Unit × List Bool => List Bool)) (Sum.inl k)) m).symm
      change (ProbOracleComp.runWith oW
          (OracleComp.query (spec := probOracleSpec (fun _ : Unit × List Bool => List Bool))
            (Sum.inl m) >>= cont) sW).map postW =
        (ProbOracleComp.runWith _
          (OracleComp.query (spec := probOracleSpec (fun _ : Unit × List Bool => List Bool))
            (Sum.inl m) >>= cont) sT).map _
      rw [hqeq, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
        PMF.map_bind, PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r sW sT (by simpa using hrel)
    | inr req =>
      obtain ⟨sig, sW', sT', hoW, hoT, hrel'⟩ := hstep req sW sT n (by simpa using hrel)
      change (ProbOracleComp.runWith oW
          (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req >>= cont)
            sW).map postW =
        (ProbOracleComp.runWith _
          (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req >>= cont)
            sT).map _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_map, hoW, hoT, PMF.pure_map, Prod.map_apply, id_eq, PMF.pure_bind]
      exact ih (encFullSigWord ⟨P.G₀.encode d sig.sig, sig.salt.val⟩) sW' sT' hrel'

/-- Shared simulation envelope connecting `fullTypeRun` + word log extraction to typed
`withSampleList` + typed log extraction for both Type-1 and Type-2 reductions. -/
private theorem fullTypeRun_extract_eq {P : DecodablePairingGroupFamily} {Entry V : Type}
    {d : P.G₀.Desc} {deg : ℕ} {α : ZMod (P.G₀.order d)} {n qₛ : ℕ}
    {A : FullForger P.toPairingGroupFamily}
    (mkPK : FullTypeCaller P.toPairingGroupFamily → FullPublicKeyWord P.toPairingGroupFamily)
    (replyFn : P.G₀.Desc → List (List Bool) → ℕ → List ℕ → ℕ → ℕ → FullSigWord)
    (mkEntry : ℕ → FullSigWord → Entry) (fbW : ℕ) (toTape : ℕ → V) (fbT : V)
    (scalarNat μNat : ℕ) (ws : List ℕ) (hwsLen : ws.length ≤ deg) (hqLen : qₛ ≤ ws.length)
    (hμNe : (μNat : ZMod (P.G₀.order d)) ≠ 0)
    (uT vT : P.G₁.Carrier d)
    (simStep : V → ZMod (P.G₀.order d) →
      StateT (FullLog P.toPairingGroupFamily d) PMF (FullSig (P.G₀.Carrier d) (P.G₀.order d)))
    (extractW : ℕ → FullSigWord → List Entry → ℕ × List Bool)
    (extractT : ZMod (P.G₀.order d) → FullSig (P.G₀.Carrier d) (P.G₀.order d) →
      FullLog P.toPairingGroupFamily d → ZMod (P.G₀.order d) × P.G₀.Carrier d)
    (entryRel : List Entry → FullLog P.toPairingGroupFamily d → Prop)
    (hpk :
      let q := P.G₀.order d
      let f := polyProd q μNat (dedupMod q ws)
      let g₀Word := P.G₀.evalPowers (P.G₀.elemLenBound d) d f
        (P.G₀.powerTable d deg α)
      let caller : FullTypeCaller P.toPairingGroupFamily :=
        ⟨n, d, P.G₀.powerTable d deg α,
          P.G₁.encode d (α • P.G₁.generator d), scalarNat, f, g₀Word, ws⟩
      mkPK caller = ⟨d, g₀Word, P.G₁.encode d uT, P.G₁.encode d vT⟩)
    (hA : ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded qₛ)
    (hrelNil : entryRel [] [])
    (hstep : ∀ (w : ℕ) (_ : w ∈ ws) (mNat : ℕ) (logRev : List Entry)
      (logT : FullLog P.toPairingGroupFamily d), entryRel logRev logT →
      ∃ sigT : FullSig (P.G₀.Carrier d) (P.G₀.order d),
        replyFn d (P.G₀.powerTable d deg α) scalarNat
          (polyProd (P.G₀.order d) μNat (dedupMod (P.G₀.order d) ws)) w (mNat % P.G₀.order d) =
          ⟨P.G₀.encode d sigT.sig, sigT.salt.val⟩ ∧
        simStep (toTape w) (mNat : ZMod (P.G₀.order d)) logT =
          PMF.pure (sigT, logT ++ [((mNat : ZMod (P.G₀.order d)), sigT)]) ∧
        entryRel (mkEntry (mNat % P.G₀.order d)
          ⟨P.G₀.encode d sigT.sig, sigT.salt.val⟩ :: logRev)
          (logT ++ [((mNat : ZMod (P.G₀.order d)), sigT)]))
    (hextract : ∀ (mStar : ℕ) (sStar : FullSigWord) (logRev : List Entry)
      (logT : FullLog P.toPairingGroupFamily d), entryRel logRev logT →
      let resW := extractW mStar sStar logRev
      let resT := extractT (mStar : ZMod (P.G₀.order d))
        ⟨(P.decode₀ d sStar.sigWord).getD 0, (sStar.salt : ZMod (P.G₀.order d))⟩ logT
      decide (α + (resW.1 : ZMod (P.G₀.order d)) ≠ 0 ∧
        resW.2 = P.G₀.encode d ((α + (resW.1 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)) =
      @decide (IsSDHSolution P.toPairingGroupFamily d α resT) (Classical.propDecidable _)) :
    let q := P.G₀.order d
    let S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
    let inpT := SDHInput.setup P.toPairingGroupFamily d deg α
    let f := polyProd q μNat (dedupMod q ws)
    let g₀Word := P.G₀.evalPowers (P.G₀.elemLenBound d) d f
      (P.G₀.powerTable d deg α)
    let caller : FullTypeCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.powerTable d deg α,
        P.G₁.encode d (α • P.G₁.generator d), scalarNat, f, g₀Word, ws⟩
    let pkT : FullPublicKey P.toPairingGroupFamily d :=
      ⟨simG₀ inpT S (natToUnit q μNat : ZMod q), uT, vT⟩
    (ProbComp.eval (fullTypeRun mkPK replyFn mkEntry fbW A caller)).bind
        (fun ((mStar, sStar), st) =>
          let resW := extractW mStar sStar st.1
          PMF.pure (decide (α + (resW.1 : ZMod q) ≠ 0 ∧
            resW.2 = P.G₀.encode d ((α + (resW.1 : ZMod q))⁻¹ • P.G₀.generator d)))) =
      (ProbOracleComp.runWith (OracleComp.withSampleList fbT simStep)
        (toTypedFullForger P n d A pkT) ([], ws.map toTape)).bind
        fun ((mStar, sStar), logT, _) =>
          @PMF.pure Bool (@decide (IsSDHSolution P.toPairingGroupFamily d α
            (extractT mStar sStar logT)) (Classical.propDecidable _)) := by
  classical
  let q := P.G₀.order d
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  set S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
  set inpT := SDHInput.setup P.toPairingGroupFamily d deg α
  set f := polyProd q μNat (dedupMod q ws)
  set g₀Word := P.G₀.evalPowers (P.G₀.elemLenBound d) d f
    (P.G₀.powerTable d deg α)
  set caller : FullTypeCaller P.toPairingGroupFamily :=
    ⟨n, d, P.G₀.powerTable d deg α,
      P.G₁.encode d (α • P.G₁.generator d), scalarNat, f, g₀Word, ws⟩
  set pkT : FullPublicKey P.toPairingGroupFamily d :=
    ⟨simG₀ inpT S (natToUnit q μNat : ZMod q), uT, vT⟩
  have hg₀Eq : g₀Word = P.G₀.encode d pkT.g₀' := by
    dsimp only [g₀Word, pkT, f, S, inpT]
    rw [natToUnit_val_of_ne_zero hμNe]
    exact evalPowers_polyProd_dedupMod P.toPairingGroupFamily d deg α μNat ws hwsLen
  have hpkEq : mkPK caller =
      ⟨d, P.G₀.encode d pkT.g₀', P.G₁.encode d pkT.u, P.G₁.encode d pkT.v⟩ := by
    rw [← hg₀Eq]
    exact hpk
  dsimp only [fullTypeRun]
  rw [ProbOracleComp.eval_runState]
  change (ProbOracleComp.runWith
      (fun req st => PMF.pure (fullTypeOracleStep replyFn mkEntry fbW caller req st))
      (A n (mkPK caller)) ([], ws)).map _ =
    (ProbOracleComp.runWith (OracleComp.withSampleList fbT simStep)
      (toTypedFullForger P n d A pkT) ([], ws.map toTape)).map _
  rw [toTypedFullForger, ← hpkEq]
  refine runWith_word_toTyped_sim
    (fun req st => PMF.pure (fullTypeOracleStep replyFn mkEntry fbW caller req st))
    (OracleComp.withSampleList fbT simStep)
    (fun sW sT k => entryRel sW.1 sT.1 ∧ sW.2.map toTape = sT.2 ∧
      (∀ w ∈ sW.2, w ∈ ws) ∧ k ≤ sW.2.length)
    (fun req sW sT k ⟨hlog, hrem, hsub, hkle⟩ => by
      cases hr : sW.2 with
      | nil => simp [hr] at hkle
      | cons w tl =>
        have hwMem : w ∈ ws := hsub w (hr ▸ List.mem_cons_self)
        obtain ⟨sigT, hrep, hsim, hrel'⟩ := hstep w hwMem (ofBits req.2) sW.1 sT.1 hlog
        refine ⟨sigT,
          (mkEntry (ofBits req.2 % q) ⟨P.G₀.encode d sigT.sig, sigT.salt.val⟩ :: sW.1, tl),
          (sT.1 ++ [((ofBits req.2 : ZMod q), sigT)], tl.map toTape), ?_, ?_, ?_⟩
        · dsimp only [fullTypeOracleStep, caller]
          rw [hr]
          simp only [List.headD_cons, List.tail_cons]
          rw [hrep]
        · rcases sT with ⟨logT, remT⟩
          dsimp only at hrem
          rw [OracleComp.withSampleList, ← hrem, hr, List.map_cons]
          simp only [List.headD_cons, List.tail_cons, hsim, pmf_norm]
        · exact ⟨hrel', rfl, fun u hu => hsub u (hr ▸ List.mem_cons_of_mem _ hu),
            by simp [hr] at hkle; omega⟩)
    _ _ (fun p sW sT _ ⟨hlog, _, _, _⟩ => hextract p.1 p.2 sW.1 sT.1 hlog)
    (A n (mkPK caller)) (by rw [hpkEq]; exact hA pkT) ([], ws) ([], ws.map toTape)
    ⟨hrelNil, rfl, fun _ h => h, hqLen⟩

private theorem fullFindRoot_pred_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (w : ℕ) :
    (P.G₁.add (d, P.G₁.encode d (α • P.G₁.generator d),
      P.G₁.smul (d, w, P.G₁.encode d (P.G₁.generator d))) == P.G₁.encode d 0) =
    decide ((SDHInput.setup P d deg α).g1Tau +
      (w : ZMod (P.G₀.order d)) • P.G₁.generator d = 0) := by
  rw [P.G₁.smul_encode, P.G₁.add_encode, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  simp only [SDHInput.setup, (P.G₁.encode_injective d).eq_iff]

private theorem fullFindRoot_map_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (ws : List ℕ) :
    Option.map (Nat.cast : ℕ → ZMod (P.G₀.order d))
        (fullFindRoot P d (P.G₁.encode d (α • P.G₁.generator d)) ws) =
      (ws.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).find? fun w =>
        decide ((SDHInput.setup P d deg α).g1Tau + w • P.G₁.generator d = 0) := by
  unfold fullFindRoot
  rw [List.find?_map]
  congr 2
  funext w
  exact fullFindRoot_pred_eq P d deg α w

private theorem noRoot_of_fullFindRoot_eq_none (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) {ws : List ℕ}
    (hnone : fullFindRoot P d (P.G₁.encode d (α • P.G₁.generator d)) ws = none) :
    ∀ w ∈ ws, α + (w : ZMod (P.G₀.order d)) ≠ 0 := by
  intro w hw h0
  have hfalse := List.find?_eq_none.mp hnone w hw
  rw [fullFindRoot_pred_eq P d deg α w, decide_eq_true_eq] at hfalse
  exact hfalse ((setup_root_iff P d deg α (w : ZMod (P.G₀.order d))).mpr h0)

private theorem qsdhFindRoot_match_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (ws : List ℕ) (wsZ : List (ZMod (P.G₀.order d)))
    (hmap : wsZ = ws.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
    (noneW : ProbComp (ℕ × List Bool))
    (noneT : PMF (ZMod (P.G₀.order d) × P.G₀.Carrier d))
    (hnone : (∀ w ∈ ws, α + (w : ZMod (P.G₀.order d)) ≠ 0) →
      (ProbComp.eval noneW).bind (fun sol =>
        PMF.pure (decide (α + (sol.1 : ZMod (P.G₀.order d)) ≠ 0 ∧
          sol.2 = P.G₀.encode d ((α + (sol.1 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))) =
      noneT.bind fun sol =>
        @PMF.pure Bool (@decide (IsSDHSolution P d α sol) (Classical.propDecidable _))) :
    (ProbComp.eval (match fullFindRoot P d (P.G₁.encode d (α • P.G₁.generator d)) ws with
      | some w => pure (1 + w, (P.G₀.powerTable d deg α).getD 0 [])
      | none => noneW)).bind (fun sol =>
        PMF.pure (decide (α + (sol.1 : ZMod (P.G₀.order d)) ≠ 0 ∧
          sol.2 = P.G₀.encode d ((α + (sol.1 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))) =
    (match wsZ.find? fun w =>
        decide ((SDHInput.setup P d deg α).g1Tau + w • P.G₁.generator d = 0) with
      | some w => PMF.pure (1 + w, (SDHInput.setup P d deg α).g0Pow 0)
      | none => noneT).bind fun sol =>
        @PMF.pure Bool (@decide (IsSDHSolution P d α sol) (Classical.propDecidable _)) := by
  have hfindRoot := fullFindRoot_map_eq P d deg α ws
  rw [hmap]
  cases hfW : fullFindRoot P d (P.G₁.encode d (α • P.G₁.generator d)) ws with
  | some w =>
    rw [hfW, Option.map_some] at hfindRoot
    rw [← hfindRoot]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    exact congrArg PMF.pure
      (decide_qsdhRootHit_eq P d deg α (1 + w) (1 + (w : ZMod _)) (by simp))
  | none =>
    rw [hfW, Option.map_none] at hfindRoot
    rw [← hfindRoot]
    exact hnone (noRoot_of_fullFindRoot_eq_none P d deg α hfW)

private theorem fullType1RecoverYNat_cast {q : ℕ} (hq : q.Prime) (mᵢ rᵢ mStar rStar : ℕ)
    (hrne : (rStar : ZMod q) ≠ (rᵢ : ZMod q)) :
    (fullType1RecoverYNat q mᵢ rᵢ mStar rStar : ZMod q) =
      recoverY (mᵢ : ZMod q) (rᵢ : ZMod q) (mStar : ZMod q) (rStar : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  unfold fullType1RecoverYNat recoverY
  set dr := (rᵢ % q + (q - rStar % q)) % q
  have hdrCast : (dr : ZMod q) = (rᵢ : ZMod q) - (rStar : ZMod q) := by
    dsimp only [dr]
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg,
      sub_eq_add_neg]
  have hdrNe : (dr : ZMod q) ≠ 0 := by rw [hdrCast]; exact sub_ne_zero.mpr hrne.symm
  have hinv := modInv_mod_eq_inv hq hdrNe
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hq.pos)] at hinv
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod,
    ZMod.natCast_sub_mod_eq_neg, hinv, hdrCast]
  ring

private theorem type1_log_extract_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (sigT : P.G₀.Carrier d) (mStar rStar : ℕ)
    (logRev : List (ℕ × ℕ)) (logT : FullLog P d)
    (hlog : logRev.reverse.map
      (fun p => ((p.1 : ZMod (P.G₀.order d)), (p.2 : ZMod (P.G₀.order d)))) =
      logT.map (fun p => (p.1, p.2.salt))) :
    let q := P.G₀.order d
    let resW := fullType1LogExtractWord P d (P.G₀.powerTable d deg α)
      (P.G₁.encode d (α • P.G₁.generator d)) mStar rStar logRev
    let resT := type1LogExtract (SDHInput.setup P d deg α) (mStar : ZMod q)
      ⟨sigT, (rStar : ZMod q)⟩ logT
    (resW.1 : ZMod q) = resT.1 ∧ resW.2 = P.G₀.encode d resT.2 := by
  let q := P.G₀.order d
  have hq : q.Prime := P.G₀.prime_order d
  have : Fact q.Prime := ⟨hq⟩
  have hpred : ∀ (pW : ℕ × ℕ) (pT : ZMod q × FullSig (P.G₀.Carrier d) q),
      ((pW.1 : ZMod q), (pW.2 : ZMod q)) = (pT.1, pT.2.salt) →
      ((rStar % q != pW.2 % q) &&
        (P.G₁.smul (d, fullType1RecoverYNat q pW.1 pW.2 mStar rStar,
          P.G₁.encode d (P.G₁.generator d)) == P.G₁.encode d (α • P.G₁.generator d))) =
      decide ((rStar : ZMod q) ≠ pT.2.salt ∧
        recoverY pT.1 pT.2.salt (mStar : ZMod q) (rStar : ZMod q) • P.G₁.generator d =
          (SDHInput.setup P d deg α).g1Tau) := by
    intro pW pT hp
    obtain ⟨hm, hr⟩ := Prod.mk.inj hp
    rw [← hm, ← hr]
    by_cases hne : (rStar : ZMod q) ≠ (pW.2 : ZMod q)
    · have hb : (rStar % q != pW.2 % q) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro heq
        apply hne
        rw [← ZMod.natCast_mod rStar q, ← ZMod.natCast_mod pW.2 q, heq]
      rw [hb, Bool.true_and, P.G₁.smul_encode,
        fullType1RecoverYNat_cast hq pW.1 pW.2 mStar rStar hne]
      refine Bool.eq_iff_iff.mpr ?_
      simp [SDHInput.setup, hne, (P.G₁.encode_injective d).eq_iff]
    · have hmod : rStar % q = pW.2 % q := by
        simpa [ZMod.val_natCast] using congrArg ZMod.val (not_not.mp hne)
      simp [hmod, hne]
  have hf := option_map_find?_eq_of_map_eq _ _ _ _ hpred logRev.reverse logT hlog
  dsimp only [fullType1LogExtractWord, type1LogExtract]
  cases hW : logRev.reverse.find? _ <;> cases hT : logT.find? _ <;> rw [hW, hT] at hf
  · simp
  · simp at hf
  · simp at hf
  · rename_i pW pT
    rcases pT with ⟨mᵢT, sᵢT⟩
    simp only [Option.map_some, Option.some.injEq] at hf
    obtain ⟨hm, hr⟩ := Prod.mk.inj hf
    have hpW := List.find?_some hW
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hpW
    have hrne : (rStar : ZMod q) ≠ (pW.2 : ZMod q) := fun heq => hpW.1 (by
      simpa [ZMod.val_natCast] using congrArg ZMod.val heq)
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, ZMod.natCast_sub_mod_eq_neg,
        fullType1RecoverYNat_cast hq pW.1 pW.2 mStar rStar hrne, hm, hr, fullType1Extract,
        sub_eq_add_neg]
    · rw [P.G₀.getD_powerTable d deg α (Nat.zero_le deg), fullType1Extract, SDHInput.setup]
      simp only [Fin.val_zero, pow_zero, one_smul]

private theorem fullType1Reply_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (xNat μNat : ℕ) (ws : List ℕ) (hws : ws.length ≤ deg)
    {w : ℕ} (hw : w ∈ ws) (hwNe : (w : ZMod (P.G₀.order d)) ≠ 0)
    (hμNe : (μNat : ZMod (P.G₀.order d)) ≠ 0) (hαw : α + (w : ZMod (P.G₀.order d)) ≠ 0)
    (mNat : ℕ) :
    let q := P.G₀.order d
    let S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
    let inpT := SDHInput.setup P d deg α
    let mZ : ZMod q := (mNat : ZMod q)
    let sT : FullSig (P.G₀.Carrier d) q :=
      if (xNat : ZMod q) + mZ = 0 then ⟨0, 0⟩
      else
        let r := ((xNat : ZMod q) + mZ) * (natToUnit q w : ZMod q)⁻¹
        ⟨r⁻¹ • simSig inpT S (natToUnit q μNat : ZMod q) (natToUnit q w : ZMod q), r⟩
    fullType1Reply P d (P.G₀.powerTable d deg α) xNat (polyProd q μNat (dedupMod q ws)) w
        (mNat % q) =
      ⟨P.G₀.encode d sT.sig, sT.salt.val⟩ := by
  dsimp only
  let q := P.G₀.order d
  have hq : q.Prime := P.G₀.prime_order d
  have : Fact q.Prime := ⟨hq⟩
  have hwVal : (natToUnit q w : ZMod q) = (w : ZMod q) := natToUnit_val_of_ne_zero hwNe
  have hμVal : (natToUnit q μNat : ZMod q) = (μNat : ZMod q) := natToUnit_val_of_ne_zero hμNe
  unfold fullType1Reply
  dsimp only
  rw [Nat.add_mod_mod]
  have hxmCast : (((xNat + mNat) % q : ℕ) : ZMod q) = (xNat : ZMod q) + (mNat : ZMod q) := by
    simp [ZMod.natCast_mod]
  by_cases hxm0 : (xNat : ZMod q) + (mNat : ZMod q) = 0
  · have h0 : (xNat + mNat) % P.G₀.order d = 0 := by
      have hval := congrArg ZMod.val (hxmCast.trans hxm0)
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos), ZMod.val_zero] at hval
      exact hval
    simp only [h0, hxm0, ↓reduceIte, ZMod.val_zero]
  · have hne0 : (xNat + mNat) % P.G₀.order d ≠ 0 := fun h0 =>
      hxm0 (by rw [← hxmCast, h0, Nat.cast_zero])
    simp only [hne0, hxm0, ↓reduceIte]
    have hwInv : (BinaryGcd.modInv (w % q) q : ZMod q) = (natToUnit q w : ZMod q)⁻¹ := by
      rw [modInv_mod_eq_inv hq hwNe, hwVal]
    set rNat := ((xNat + mNat) % q * BinaryGcd.modInv (w % q) q) % q
    have hrCast : (rNat : ZMod q) =
        ((xNat : ZMod q) + (mNat : ZMod q)) * (natToUnit q w : ZMod q)⁻¹ := by
      dsimp only [rNat]
      rw [ZMod.natCast_mod, Nat.cast_mul, hxmCast, hwInv]
    have hrNe : (rNat : ZMod q) ≠ 0 := by
      rw [hrCast]
      exact mul_ne_zero hxm0 (inv_ne_zero (natToUnit q w).ne_zero)
    have hrInv : (BinaryGcd.modInv rNat q : ZMod q) =
        (((xNat : ZMod q) + (mNat : ZMod q)) * (natToUnit q w : ZMod q)⁻¹)⁻¹ := by
      have h := modInv_mod_eq_inv hq hrNe
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hq.pos), hrCast] at h
      exact h
    have hsim := evalPowers_polyDivLinear_simSig P d deg α μNat ws hws hw hαw
    dsimp only at hsim
    congr 1
    · rw [hsim, P.G₀.smul_encode, hrInv, hμVal, hwVal]
    · rw [← hrCast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos)]

/-- **Exact `PMF` law equality for the Type-1 `q`-SDH reduction**: for every `qₛ`-query-bounded
adaptive forger `A` and `qₛ n ≤ deg n`, `qsdhGame` of `fullType1QSDHAdversary` equals the
`setup n`-averaged fixed-group `sdhGame` of `fullType1ToSDH` on `toTypedFullForger` with the
fair-coin sampling laws `sampleUnitsLaw` and `sampleExpLaw`. -/
private theorem qsdhGame_fullType1QSDHAdversary_eq (P : DecodablePairingGroupFamily)
    (deg qₛ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (A : FullForger P.toPairingGroupFamily) (n : ℕ)
    (hdeg : qₛ n ≤ deg n)
    (hA : ∀ d ∈ (setup n).support, ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded
        (qₛ n)) :
    qsdhGame P.toPairingGroupFamily deg setup
        (fullType1QSDHAdversary P.toPairingGroupFamily qₛ A) n =
      (setup n).bind fun d =>
        sdhGame P.toPairingGroupFamily d (deg n)
          (fun inp => fullType1ToSDH P.toPairingGroupFamily d (deg n) (qₛ n)
            (toTypedFullForger P n d A) inp
            (sampleUnitsLaw P.toPairingGroupFamily n d)
            (sampleExpLaw P.toPairingGroupFamily n d)) := by
  classical
  simp only [qsdhGame, sdhGame, pmf_norm]
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd =>
    PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  let q := P.G₀.order d
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hzeroTest : (P.G₁.encode d (α • P.G₁.generator d) == P.G₁.encode d 0) =
      decide ((SDHInput.setup P.toPairingGroupFamily d (deg n) α).g1Tau = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    simp only [SDHInput.setup, (P.G₁.encode_injective d).eq_iff]
  simp only [fullType1QSDHAdversary, fullType1ToSDH, hzeroTest]
  by_cases hα0 : (SDHInput.setup P.toPairingGroupFamily d (deg n) α).g1Tau = 0
  · simp only [hα0, decide_true, ↓reduceIte, pmf_norm]
    exact congrArg PMF.pure
      (decide_qsdhRootHit_eq P.toPairingGroupFamily d (deg n) α 1 1 Nat.cast_one)
  · simp only [hα0, decide_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_replicate_iid,
      sampleUnitsLaw, PMF.iid_map, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun wsFn hwsFn => ?_
    have hwsNe : ∀ w ∈ List.ofFn wsFn, (w : ZMod q) ≠ 0 := fun w hw => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d
        ((PMF.mem_support_iid_iff _ _).mp hwsFn i)
    have hmapVals : ((List.ofFn fun i => natToUnit q (wsFn i)).map Units.val) =
        (List.ofFn wsFn).map (Nat.cast : ℕ → ZMod q) := by
      simp only [List.map_ofFn, Function.comp_def]
      exact congrArg List.ofFn (funext fun i =>
        natToUnit_val_of_ne_zero (hwsNe _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    refine qsdhFindRoot_match_eq P.toPairingGroupFamily d (deg n) α (List.ofFn wsFn) _ hmapVals
      _ _ fun hnoRoot => ?_
    simp only [sampleExpLaw, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun xNat _ =>
      PMF.bind_congr_on_support _ _ _ fun μNat hμ => ?_
    have hμNe : (μNat : ZMod q) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hμ
    rw [hmapVals, show (List.ofFn fun i => natToUnit q (wsFn i)) =
      (List.ofFn wsFn).map (natToUnit q) by simp [Function.comp_def]]
    refine fullTypeRun_extract_eq (deg := deg n) (fullType1PK P.toPairingGroupFamily)
      (fullType1Reply P.toPairingGroupFamily) (fun m s => (m, s.salt)) 1 (natToUnit q)
      (1 : (ZMod q)ˣ) xNat μNat (List.ofFn wsFn) (by simp [hdeg]) (by simp) hμNe
      ((xNat : ZMod q) • P.G₁.generator d)
      (SDHInput.setup P.toPairingGroupFamily d (deg n) α).g1Tau
      (type1SimStep (SDHInput.setup P.toPairingGroupFamily d (deg n) α)
        ((List.ofFn wsFn).map (Nat.cast : ℕ → ZMod q)).toFinset (xNat : ZMod q) (natToUnit q μNat))
      (fun m s log => fullType1LogExtractWord P.toPairingGroupFamily d
        (P.G₀.powerTable d (deg n) α)
        (P.G₁.encode d (α • P.G₁.generator d)) m s.salt log)
      (type1LogExtract (SDHInput.setup P.toPairingGroupFamily d (deg n) α))
      (fun logRev logT => logRev.reverse.map (fun p => ((p.1 : ZMod q), (p.2 : ZMod q))) =
        logT.map (fun p => (p.1, p.2.salt)))
      (by simp [fullType1PK, P.G₁.smul_encode, SDHInput.setup]) (hA d hd) rfl
      (fun w hw mNat logRev logT hlog => ⟨_,
        fullType1Reply_eq_encode P.toPairingGroupFamily d (deg n) α xNat μNat
          (List.ofFn wsFn) (by simp [hdeg]) hw (hwsNe w hw) hμNe (hnoRoot w hw) mNat, rfl, by
        simp only [List.reverse_cons, List.map_append, List.map_singleton, hlog, ZMod.natCast_mod,
          ZMod.natCast_zmod_val]⟩)
      (fun mStar sStar logRev logT hlog => by
        have hex := type1_log_extract_eq P.toPairingGroupFamily d (deg n) α
          ((P.decode₀ d sStar.sigWord).getD 0) mStar sStar.salt logRev logT hlog
        dsimp only at hex
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        simp only [IsSDHSolution, hex.1, hex.2, (P.G₀.encode_injective d).eq_iff])

private theorem type2_log_extract_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (ws : List ℕ) (hws : ws.length ≤ deg)
    (yNat μNat : ℕ) (hy : (yNat : ZMod (P.G₀.order d)) ≠ 0)
    (hμ : (μNat : ZMod (P.G₀.order d)) ≠ 0) (mStar : ℕ) (sStar : FullSigWord)
    (logRev : List ℕ) (logT : FullLog P.toPairingGroupFamily d)
    (hlog : logRev.reverse.map (Nat.cast : ℕ → ZMod (P.G₀.order d)) = logT.map Prod.fst) :
    let q := P.G₀.order d
    let S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
    let f := polyProd q μNat (dedupMod q ws)
    let resW := fullType2LogExtractWord P d (P.G₀.powerTable d deg α)
      (P.G₁.encode d (α • P.G₁.generator d)) f yNat mStar sStar logRev
    let resT := type2LogExtract (SDHInput.setup P.toPairingGroupFamily d deg α) S
      (natToUnit q yNat) (natToUnit q μNat) (mStar : ZMod q)
      ⟨(P.decode₀ d sStar.sigWord).getD 0, (sStar.salt : ZMod q)⟩ logT
    decide (α + (resW.1 : ZMod q) ≠ 0 ∧
      resW.2 = P.G₀.encode d ((α + (resW.1 : ZMod q))⁻¹ • P.G₀.generator d)) =
      @decide (IsSDHSolution P.toPairingGroupFamily d α resT) (Classical.propDecidable _) := by
  classical
  let q := P.G₀.order d
  have hq : q.Prime := P.G₀.prime_order d
  have : Fact q.Prime := ⟨hq⟩
  have hf := option_map_find?_eq_of_map_eq (Nat.cast : ℕ → ZMod q) Prod.fst
    (fun mᵢ => P.G₁.add (d, P.G₁.encode d (α • P.G₁.generator d),
      P.G₁.smul (d, mᵢ, P.G₁.encode d (P.G₁.generator d))) == P.G₁.encode d 0)
    (fun ⟨mᵢ, _⟩ => decide ((SDHInput.setup P.toPairingGroupFamily d deg α).g1Tau +
      mᵢ • P.G₁.generator d = 0))
    (fun a b hab => (fullFindRoot_pred_eq P.toPairingGroupFamily d deg α a).trans (by rw [hab]))
    logRev.reverse logT hlog
  dsimp only [fullType2LogExtractWord, type2LogExtract]
  cases hW : logRev.reverse.find? _ <;> cases hT : logT.find? _ <;> rw [hW, hT] at hf
  · set cNat := (mStar + yNat * sStar.salt) % q
    set S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
    set f := polyProd q μNat (dedupMod q ws)
    have hcCast : (cNat : ZMod (P.G₀.order d)) = (mStar : ZMod (P.G₀.order d)) +
        (natToUnit (P.G₀.order d) yNat : ZMod (P.G₀.order d)) *
          (sStar.salt : ZMod (P.G₀.order d)) := by
      simp [cNat, ZMod.natCast_mod, natToUnit_val_of_ne_zero hy]
    by_cases hαc : α + (cNat : ZMod (P.G₀.order d)) = 0
    · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [apply_ite Prod.fst, ite_self, IsSDHSolution, fullType2Extract, ← hcCast, hαc,
        ne_eq, not_true_eq_false, false_and]
    · obtain ⟨hrem, hqpow⟩ :=
        polyDivLinear_dedupMod_extract P.toPairingGroupFamily d deg α μNat ws hws cNat hαc
      by_cases hrem0 : (polyDivLinear (P.G₀.order d) cNat f).2 = 0
      · have hfev0 : (shiftedProdPoly S).eval (-(cNat : ZMod (P.G₀.order d))) = 0 :=
          (mul_eq_zero.mp (hrem.symm.trans (by rw [hrem0, Nat.cast_zero]))).resolve_left hμ
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        simp only [hrem0, ↓reduceIte, IsSDHSolution, fullType2Extract, ← hcCast, hfev0, inv_zero,
          zero_smul, (P.G₀.encode_injective d).eq_iff]
      · have hremLt : (polyDivLinear q cNat f).2 < q := polyDivLinear_rem_lt hq.pos f
        have hinv : (BinaryGcd.modInv (polyDivLinear q cNat f).2 q : ZMod q) =
            ((μNat : ZMod q) * (shiftedProdPoly S).eval (-(cNat : ZMod q)))⁻¹ := by
          have h := modInv_mod_eq_inv (a := (polyDivLinear q cNat f).2) hq fun h0 =>
            hrem0 (by simpa [ZMod.val_natCast_of_lt hremLt] using congrArg ZMod.val h0)
          rwa [Nat.mod_eq_of_lt hremLt, hrem] at h
        have hsigW : (if P.isElem₀ (d, sStar.sigWord) then sStar.sigWord else P.G₀.encode d 0) =
            P.G₀.encode d ((P.decode₀ d sStar.sigWord).getD 0) :=
          (P.toDecodableG₀.encode_decode_getD d sStar.sigWord (0 : P.G₀.Carrier d)).symm
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        simp only [hrem0, ↓reduceIte]
        rw [hsigW, hqpow, P.G₀.smul_encode, P.G₀.add_encode, P.G₀.smul_encode, hinv,
          ZMod.natCast_self_sub_one q]
        simp only [IsSDHSolution, fullType2Extract, ← hcCast, (P.G₀.encode_injective d).eq_iff]
        refine and_congr_right fun _ => iff_of_eq (congrArg (· = _) ?_)
        have hqdeg : ((shiftedProdPoly S) /ₘ
            (Polynomial.X - Polynomial.C (-(cNat : ZMod q)))).natDegree ≤ deg := by
          rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C _),
            natDegree_shiftedProdPoly]
          exact (Nat.sub_le _ _).trans ((List.toFinset_card_le _).trans (by simp [hws]))
        rw [evalSDHPow_setup hqdeg, natToUnit_val_of_ne_zero hμ, mul_inv,
          mul_comm ((μNat : ZMod q)⁻¹), mul_smul, smul_add, neg_one_smul, smul_neg, smul_smul,
          ← mul_assoc, inv_mul_cancel₀ hμ, one_mul, ← sub_eq_add_neg]
  · simp at hf
  · simp at hf
  · simp only [Option.map_some, Option.some.injEq] at hf
    exact decide_qsdhRootHit_eq P.toPairingGroupFamily d deg α (1 + _) (1 + _) (by simp [hf])

private theorem fullType2Reply_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (α : ZMod (P.G₀.order d)) (yNat μNat : ℕ) (ws : List ℕ) (hws : ws.length ≤ deg)
    {w : ℕ} (hw : w ∈ ws) (hyNe : (yNat : ZMod (P.G₀.order d)) ≠ 0)
    (hμNe : (μNat : ZMod (P.G₀.order d)) ≠ 0) (hαw : α + (w : ZMod (P.G₀.order d)) ≠ 0)
    (mNat : ℕ) :
    let q := P.G₀.order d
    let S := (ws.map (Nat.cast : ℕ → ZMod q)).toFinset
    let inpT := SDHInput.setup P d deg α
    let sT : FullSig (P.G₀.Carrier d) q :=
      ⟨simSig inpT S (natToUnit q μNat : ZMod q) (w : ZMod q),
        ((w : ZMod q) - (mNat : ZMod q)) * (natToUnit q yNat : ZMod q)⁻¹⟩
    fullType2Reply P d (P.G₀.powerTable d deg α) yNat (polyProd q μNat (dedupMod q ws)) w
        (mNat % q) =
      ⟨P.G₀.encode d sT.sig, sT.salt.val⟩ := by
  let q := P.G₀.order d
  have hq : q.Prime := P.G₀.prime_order d
  have : Fact q.Prime := ⟨hq⟩
  have hyVal : (natToUnit q yNat : ZMod q) = (yNat : ZMod q) := natToUnit_val_of_ne_zero hyNe
  have hμVal : (natToUnit q μNat : ZMod q) = (μNat : ZMod q) := natToUnit_val_of_ne_zero hμNe
  have hyInv : (BinaryGcd.modInv (yNat % q) q : ZMod q) = (natToUnit q yNat : ZMod q)⁻¹ := by
    rw [modInv_mod_eq_inv hq hyNe, hyVal]
  have hsim := evalPowers_polyDivLinear_simSig P d deg α μNat ws hws hw hαw
  dsimp only at hsim
  have hrCast : ((((w % q + (q - mNat % q % q)) % q * BinaryGcd.modInv (yNat % q) q) % q : ℕ) :
      ZMod q) = ((w : ZMod q) - (mNat : ZMod q)) * (natToUnit q yNat : ZMod q)⁻¹ := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod,
      ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_mod, hyInv, sub_eq_add_neg]
  dsimp only
  unfold fullType2Reply
  dsimp only
  congr 1
  · rw [hsim, hμVal]
  · rw [← hrCast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos)]

/-- **Exact `PMF` law equality for the Type-2 `q`-SDH reduction**: for every `qₛ`-query-bounded
adaptive forger `A` and `qₛ n ≤ deg n`, `qsdhGame` of `fullType2QSDHAdversary` equals the
`setup n`-averaged fixed-group `sdhGame` of `fullType2ToSDH` on `toTypedFullForger` with the
fair-coin sampling laws `sampleExpLaw` and `sampleUnitsLaw`. -/
private theorem qsdhGame_fullType2QSDHAdversary_eq (P : DecodablePairingGroupFamily)
    (deg qₛ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (A : FullForger P.toPairingGroupFamily) (n : ℕ)
    (hdeg : qₛ n ≤ deg n)
    (hA : ∀ d ∈ (setup n).support, ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded
        (qₛ n)) :
    qsdhGame P.toPairingGroupFamily deg setup (fullType2QSDHAdversary P qₛ A) n =
      (setup n).bind fun d =>
        sdhGame P.toPairingGroupFamily d (deg n)
          (fun inp => fullType2ToSDH P.toPairingGroupFamily d (deg n) (qₛ n)
            (toTypedFullForger P n d A) inp
            (sampleExpLaw P.toPairingGroupFamily n d)
            (sampleUnitsLaw P.toPairingGroupFamily n d)) := by
  classical
  unfold qsdhGame sdhGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd =>
    PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  let q := P.G₀.order d
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  unfold fullType2QSDHAdversary fullType2ToSDH
  dsimp only
  simp only [ProbComp.eval_replicate_iid, sampleExpLaw, sampleUnitsLaw, PMF.iid_map, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun wsFn _ => ?_
  have hwsMap : (List.ofFn fun i => (wsFn i : ZMod q)) =
      (List.ofFn wsFn).map (Nat.cast : ℕ → ZMod q) := by simp [List.map_ofFn, Function.comp_def]
  refine qsdhFindRoot_match_eq P.toPairingGroupFamily d (deg n) α (List.ofFn wsFn) _ hwsMap
    _ _ fun hnoRoot => ?_
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun yNat hy =>
    PMF.bind_congr_on_support _ _ _ fun μNat hμ => ?_
  have hyNe : (yNat : ZMod q) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hy
  have hμNe : (μNat : ZMod q) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hμ
  rw [hwsMap]
  refine fullTypeRun_extract_eq (deg := deg n) (fullType2PK P.toPairingGroupFamily)
    (fullType2Reply P.toPairingGroupFamily) (fun m _ => m) 0 (Nat.cast : ℕ → ZMod q)
    (0 : ZMod q) yNat μNat (List.ofFn wsFn) (by simp [hdeg]) (by simp) hμNe
    (SDHInput.setup P.toPairingGroupFamily d (deg n) α).g1Tau
    ((natToUnit q yNat : ZMod q) • P.G₁.generator d)
    (type2SimStep (SDHInput.setup P.toPairingGroupFamily d (deg n) α)
      ((List.ofFn wsFn).map (Nat.cast : ℕ → ZMod q)).toFinset (natToUnit q yNat) (natToUnit q μNat))
    (fullType2LogExtractWord P d (P.G₀.powerTable d (deg n) α)
      (P.G₁.encode d (α • P.G₁.generator d)) (polyProd q μNat (dedupMod q (List.ofFn wsFn))) yNat)
    (type2LogExtract (SDHInput.setup P.toPairingGroupFamily d (deg n) α)
      ((List.ofFn wsFn).map (Nat.cast : ℕ → ZMod q)).toFinset (natToUnit q yNat) (natToUnit q μNat))
    (fun logRev logT => logRev.reverse.map (Nat.cast : ℕ → ZMod q) = logT.map Prod.fst)
    (by simp [fullType2PK, P.G₁.smul_encode, natToUnit_val_of_ne_zero hyNe, SDHInput.setup])
    (hA d hd) rfl
    (fun w hw mNat logRev logT hlog => by
      have hrep := fullType2Reply_eq_encode P.toPairingGroupFamily d (deg n) α yNat μNat
        (List.ofFn wsFn) (by simp [hdeg]) hw hyNe hμNe (hnoRoot w hw) mNat
      dsimp only at hrep
      refine ⟨_, hrep, rfl, ?_⟩
      simp only [List.reverse_cons, List.map_append, List.map_singleton, hlog, ZMod.natCast_mod])
    (fun mStar sStar logRev logT hlog =>
      type2_log_extract_eq P d (deg n) α (List.ofFn wsFn) (by simp [hdeg]) yNat μNat hyNe hμNe
        mStar sStar logRev logT hlog)

/-! ### Concrete family-level reduction and asymptotic `QSDHHard` security -/

private theorem fullSufCmaWordGameAt_le_sdh_at_desc (P : BiDecodablePairingGroupFamily)
    (deg qₛ : ℕ → ℕ) (A : FullForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (hdeg : qₛ n ≤ deg n)
    (hA : ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded
        (qₛ n)) :
    fullSufCmaWordGameAt P A n d true ≤
      (sdhGame P.toPairingGroupFamily d (deg n)
        (fun inp => fullType1ToSDH P.toPairingGroupFamily d (deg n) (qₛ n)
          (toTypedFullForger P.toDecodablePairingGroupFamily n d A) inp
          (sampleUnitsLaw P.toPairingGroupFamily n d)
          (sampleExpLaw P.toPairingGroupFamily n d))) true +
      (sdhGame P.toPairingGroupFamily d (deg n)
        (fun inp => fullType2ToSDH P.toPairingGroupFamily d (deg n) (qₛ n)
          (toTypedFullForger P.toDecodablePairingGroupFamily n d A) inp
          (sampleExpLaw P.toPairingGroupFamily n d)
          (sampleUnitsLaw P.toPairingGroupFamily n d))) true +
      ((4 * qₛ n : ℕ) : ℝ≥0∞) * ((P.G₀.order d : ℝ≥0∞)⁻¹) +
      ((((3 * qₛ n + 7 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hstep1 := succProbability_fullSufCmaWordGameAt_le_typed P A n d (qₛ n) hA
  have htyped := ENNReal.coe_le_coe.mpr (succProbability_fullSufCmaGame_le_sdh_of_laws
    P.toPairingGroupFamily d hdeg
    (isQueryBounded_toTypedFullForger P.toDecodablePairingGroupFamily n d hA)
    (sampleUnitsLaw P.toPairingGroupFamily n d)
    (closeTo_uniform_sampleUnitsLaw P.toPairingGroupFamily n d)
    (sampleExpLaw P.toPairingGroupFamily n d) (P.G₀.closeTo_uniform_sampleExp n d))
  simp only [ENNReal.coe_add, Game.coe_succProbability_ennreal] at htyped
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  have hqordE : (((qₛ n : ℝ≥0) / ((P.G₀.order d - 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) +
      ((((2 * qₛ n : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤
      ((4 * qₛ n : ℕ) : ℝ≥0∞) * ((P.G₀.order d : ℝ≥0∞)⁻¹) := by
    have hdiv : (qₛ n : ℝ≥0) / ((P.G₀.order d - 1 : ℕ) : ℝ≥0) ≤
        ((2 * qₛ n : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < P.G₀.order d - 1))
        (by exact_mod_cast (P.G₀.prime_order d).pos)]
      exact_mod_cast (by nlinarith [show P.G₀.order d ≤ 2 * (P.G₀.order d - 1) by omega] :
        qₛ n * P.G₀.order d ≤ 2 * qₛ n * (P.G₀.order d - 1))
    rw [← ENNReal.coe_add, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
      ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero), ← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.mpr ((add_le_add hdiv le_rfl).trans_eq ?_)
    rw [← add_div, div_eq_mul_inv]
    congr 1
    push_cast
    ring
  have h2pow : (((((qₛ n + 3 : ℕ) : ℝ≥0) * (1 / 2 ^ n) : ℝ≥0) : ℝ≥0∞) +
      ((((qₛ n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n) : ℝ≥0) : ℝ≥0∞)) +
      ((((qₛ n + 3 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((((3 * qₛ n + 7 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← add_mul, mul_one_div, ← add_div]
    congr 2
    push_cast
    ring
  refine hstep1.trans ((add_le_add htyped le_rfl).trans ?_)
  have hreassoc (a b c d e f g : ℝ≥0∞) :
      a + b + c + d + (e + f) + g = a + b + (c + d) + ((e + f) + g) := by ac_rfl
  rw [hreassoc, h2pow]
  exact add_le_add (add_le_add le_rfl hqordE) le_rfl

/-- **Concrete family-level adaptive `sEUF-CMA` security reduction** for Full Boneh–Boyen
signatures: for any adaptive forger `A` making at most `qₛ n ≤ deg n` signing queries at every
supported descriptor `d ∈ (setup n).support`,
`succProb(fullSufCmaWordGame) ≤ succProb(qsdhGame (fullType1QSDHAdversary)) +
succProb(qsdhGame (fullType2QSDHAdversary)) + (4 * qₛ n) * E_{d ← setup n}[1 / order d] +
(3 * qₛ n + 7) / 2 ^ n`. -/
theorem succProbability_fullSufCmaWordGame_le (P : BiDecodablePairingGroupFamily)
    (deg qₛ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (A : FullForger P.toPairingGroupFamily) (n : ℕ)
    (hdeg : qₛ n ≤ deg n)
    (hA : ∀ d ∈ (setup n).support, ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded
        (qₛ n)) :
    Game.succProbability (fullSufCmaWordGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType1QSDHAdversary P.toPairingGroupFamily qₛ A) n) +
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType2QSDHAdversary P.toDecodablePairingGroupFamily qₛ A) n) +
      ((4 * qₛ n : ℕ) : ℝ≥0) *
        (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal +
      (((3 * qₛ n + 7 : ℕ) : ℝ≥0) / 2 ^ n) := by
  have h1Eq := qsdhGame_fullType1QSDHAdversary_eq P.toDecodablePairingGroupFamily deg qₛ setup A n
    hdeg hA
  have h2Eq := qsdhGame_fullType2QSDHAdversary_eq P.toDecodablePairingGroupFamily deg qₛ setup A n
    hdeg hA
  have hguess : Game.succProbability (qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
      (qsdhGuessGen P.toPairingGroupFamily) n) =
      (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal := by
    rw [Game.succProbability, qsdhGame_qsdhGuessGen_apply_true]
  have hmass : (fullSufCmaWordGame P setup A n) true ≤
      (qsdhGame P.toPairingGroupFamily deg setup
        (fullType1QSDHAdversary P.toPairingGroupFamily qₛ A) n) true +
      (qsdhGame P.toPairingGroupFamily deg setup
        (fullType2QSDHAdversary P.toDecodablePairingGroupFamily qₛ A) n) true +
      ((4 * qₛ n : ℕ) : ℝ≥0∞) *
        (qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (qsdhGuessGen P.toPairingGroupFamily) n) true +
      ((((3 * qₛ n + 7 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [h1Eq, h2Eq, qsdhGame_qsdhGuessGen_apply_true]
    have hconst (c : ℝ≥0∞) : c = ∑' d : P.G₀.Desc, setup n d * c := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [fullSufCmaWordGame]
    simp only [PMF.monad_bind_eq_bind]
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply,
      ← ENNReal.tsum_mul_left, hconst ((((3 * qₛ n + 7 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞),
      ← tsum_add, ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : d ∈ (setup n).support
    · have hcombD := fullSufCmaWordGameAt_le_sdh_at_desc P deg qₛ A n d hdeg (hA d hd)
      calc
        setup n d * _ ≤ setup n d * _ := mul_le_mul_of_nonneg_left hcombD zero_le
        _ = setup n d * _ + setup n d * _ +
              ((4 * qₛ n : ℕ) : ℝ≥0∞) * (setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹) +
              setup n d * ((((3 * qₛ n + 7 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
            simp only [mul_add]
            ac_rfl
    · have hz : setup n d = 0 := (PMF.apply_eq_zero_iff _ _).mpr hd
      simp [hz]
  rw [← hguess]
  refine ENNReal.coe_le_coe.mp ?_
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    Game.coe_succProbability_ennreal] using hmass

/-- Under the library-novel assumption `QSDHHard` for any polynomially sized parameter setup,
word-level Full Boneh–Boyen signatures satisfy `FullSUFCMA` against all uniform strict oracle-PPT
forgers. -/
theorem QSDHHard.fullSufCma (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    FullSUFCMA P setup := by
  intro A hA
  obtain ⟨c_s, k_s, hs⟩ := hsetup
  obtain ⟨c₀, k₀, hlen₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨c_a, k_a, ha⟩ := hA.query_bounds
  let L_d : ℕ → ℕ := fun n => c_s * (n + 1) ^ k_s
  let L_0 : ℕ → ℕ := fun n => c₀ * (L_d n + 1) ^ k₀
  let L_1 : ℕ → ℕ := fun n => c₁ * (L_d n + 1) ^ k₁
  let pkBound : ℕ → ℕ := fun n => 2 * L_d n + 2 * L_0 n + 3 * L_1 n + 16
  let qₛ0 : ℕ → ℕ := fun n => c_a * (2 * n + pkBound n + 4) ^ k_a
  have hqₛ0_poly : PolynomiallyBounded qₛ0 := by
    dsimp only [qₛ0, pkBound, L_1, L_0, L_d]
    fun_prop
  obtain ⟨c_q, k_q, hqₛ_le⟩ := polynomiallyBounded_iff_le.mp hqₛ0_poly
  let qₛ : ℕ → ℕ := fun n => c_q * (n + 1) ^ k_q
  have hqₛ_poly : PolynomiallyBounded qₛ := by
    dsimp only [qₛ]
    fun_prop
  have hqₛ_pt : ComputableInPolyTime qₛ encUnary encUnary := by realize_ppt [qₛ]
  have hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded
        (qₛ n) := by
    intro n d hd pk
    have hsd : (P.G₀.encDesc d).length ≤ L_d n := hs n d hd
    have h0 : (P.G₀.encode d pk.g₀').length ≤ L_0 n :=
      (hlen₀ d pk.g₀').trans
        (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (Nat.succ_le_succ hsd) k₀))
    have h1 : (P.G₁.encode d pk.u).length ≤ L_1 n :=
      (hlen₁ d pk.u).trans
        (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.succ_le_succ hsd) k₁))
    have h2 : (P.G₁.encode d pk.v).length ≤ L_1 n :=
      (hlen₁ d pk.v).trans
        (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.succ_le_succ hsd) k₁))
    refine (ha (n, ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩)).1.mono ?_
    refine (Nat.mul_le_mul_left c_a (Nat.pow_le_pow_left ?_ k_a)).trans (hqₛ_le n)
    dsimp only [pkBound]
    enc_len [encFullPublicKeyWord_apply]
  have hT1 := hqsdh qₛ hqₛ_poly (fullType1QSDHAdversary P.toPairingGroupFamily qₛ A)
    (isPPT_fullType1QSDHAdversary P.toPairingGroupFamily hqₛ_pt hA)
  have hT2 := hqsdh qₛ hqₛ_poly (fullType2QSDHAdversary P.toDecodablePairingGroupFamily qₛ A)
    (isPPT_fullType2QSDHAdversary P.toDecodablePairingGroupFamily hqₛ_pt hA)
  have hG : Negligible fun n =>
      (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal := by
    simpa only [Game.succProbability, qsdhGame_qsdhGuessGen_apply_true] using
      hqsdh (fun _ => 0) (PolynomiallyBounded.const 0)
        (qsdhGuessGen P.toPairingGroupFamily) (isPPT_qsdhGuessGen P.toPairingGroupFamily)
  have hloss : Negligible fun n : ℕ => (((3 * qₛ n + 7 : ℕ) : ℝ≥0) / 2 ^ n) :=
    Negligible.polynomiallyBounded_div (p := fun n => 3 * qₛ n + 7) (by
      dsimp only [qₛ]
      fun_prop) negligible_inv_two_pow
  negligible using fun n =>
    succProbability_fullSufCmaWordGame_le P qₛ qₛ setup A n le_rfl (hbound n)

/-- Under the library-novel assumption `QSDHHard` for any polynomially sized parameter setup,
word-level Full Boneh–Boyen signatures satisfy `FullEUFCMA` against all uniform strict oracle-PPT
forgers (via `QSDHHard.fullSufCma` and `succProbability_fullEufCmaWordGame_le_sufCma`). -/
theorem QSDHHard.fullEufCma (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    FullEUFCMA P setup :=
  fun A hA => negligible_of_le (QSDHHard.fullSufCma P setup hqsdh hsetup A hA)
    (succProbability_fullEufCmaWordGame_le_sufCma P setup A)

end Cslib.Crypto.BonehBoyenSig
