/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence.Defs
public import CslibFrontier.Computability.Complexity.Classes.EXP

import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Complexity.Classes.PH.Meyer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGeneratorListPolyTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# IKW hard-witness nondeterministic `CAPP` necessity branch

Proves `(EXP ⊆ P/poly) → (NEXP ⊄ P/poly) → HasIOSubexpNondetCAPPForPPoly`
([ImpagliazzoKabanetsWigderson2002]; [SudanTrevisanVadhan2001]; [NisanWigderson1994]).
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Filter Finset
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Code Cslib.HardnessEncoding Cslib.Crypto.PRG.NisanWigderson
open Cslib.Complexity.AlgorithmsToLowerBounds

section IKWNondetCAPPInternals

private theorem exists_hard_succinctDecoder_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly
    (hEXP : EXP encBits ⊆ PPolyOn encBits) (hNEXP : ¬ (NEXP encBits ⊆ PPolyOn encBits)) :
    ∃ (A : Set (List Bool)) (q r_v : List Bool → ℕ)
      (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1))),
      A ∈ NEXP encBits ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r_v encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ r_v x + 2) ∧
      (∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      (∀ (s : Polynomial ℕ) (M₀ : ℕ), ∃ x ∈ A, M₀ ≤ x.length ∧
        ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
          s.eval x.length < complexity Boolean.interpretation (single f)) := by
  obtain ⟨A, hA_nexp, hA_notPP⟩ := Set.not_subset.mp hNEXP
  have hA_notEXP : A ∉ EXP encBits := fun h => hA_notPP (hEXP h)
  obtain ⟨k, State, hF, hDec, tm, n_tab, T_tab, hn_pt, hT_pt, -, hmem⟩ :=
    MIP.exists_succinctCNF_of_mem_NEXP hA_nexp
  let q : List Bool → ℕ := fun x => @Tableau.clauseBits k State hF (T_tab x)
  let r_v : List Bool → ℕ := fun x => @Tableau.labelBits k State hF (T_tab x)
  have hex (x : List Bool) :=
    @Tableau.Decoder.exists_decoder k State hF hDec tm (delimit x) (n_tab x) (T_tab x)
      (hmem x).2.1 (hmem x).1
  let D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)) :=
    fun x => Classical.choose (hex x)
  let sb : ℕ := @Tableau.slotBits k State hF
  have _ := ComputableInPolyTime.binary_size
  have hst_pt : ComputableInPolyTime
      (fun x : List Bool => sb + Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x))
      encBits encUnary := by
    polytime [Tableau.colBits, Tableau.timeBits]
  have hq_pt : ComputableInPolyTime q encBits encUnary :=
    ComputableInPolyTime.unary_add' (.const 4) hst_pt
  have hr_pt : ComputableInPolyTime r_v encBits encUnary :=
    ComputableInPolyTime.unary_add' (.const 2) hst_pt
  have hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode :=
    ((@MIP.computableInPolyTime_decoderCode k State hF hDec tm).comp
      (show ComputableInPolyTime (fun x : List Bool => (delimit x, n_tab x, T_tab x)) encBits
        (encProd encBits (encProd encNat encNat)) by polytime)).of_enc_eq
      fun x => congrArg Boolean.encCode (Classical.choose_spec (hex x)).1
  have hqr (x : List Bool) : q x ≤ r_v x + 2 := by
    simp only [q, r_v, Tableau.clauseBits, Tableau.labelBits]
    omega
  have hA_sat (x : List Bool) : x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable :=
    ((hmem x).2.2).trans
      (@MIP.satisfiable_toCNF_iff_succinctCNF k State hF hDec tm (delimit x) (n_tab x) (T_tab x)
        (hmem x).2.1 (hmem x).1 (D x) (Classical.choose_spec (hex x)).2.2).symm
  have hfail (s : Polynomial ℕ) : ∃ x ∈ A,
      ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
        s.eval x.length < complexity Boolean.interpretation (single f) := by
    by_contra! hall
    have hA_eq : A = smallWitnessLanguage D fun x => s.eval x.length := Set.ext fun x =>
      ⟨fun hxA => by
        obtain ⟨f, hf_sat, hf_le⟩ := hall x hxA
        obtain ⟨W, hWc, hWs⟩ := complexity_le_iff.1 hf_le
        exact ⟨W, hWs, (funext (Circuit.computes_single_iff.1 hWc)).symm ▸ hf_sat⟩,
       fun ⟨_, _, hW⟩ => (hA_sat x).2 ⟨_, hW⟩⟩
    have hA_sig2 : A ∈ SigmaP 2 encBits := hA_eq ▸
      smallWitnessLanguage_mem_SigmaP_two hq_pt hr_pt (by polytime) hD_pt
    rw [← EXP_eq_SigmaP_two_of_EXP_subset_PPoly fun L hL =>
      mem_PPolyOn_encBits_iff.1 (hEXP hL)] at hA_sig2
    exact hA_notEXP hA_sig2
  refine ⟨A, q, r_v, D, hA_nexp, hq_pt, hr_pt, hD_pt, hqr, hA_sat, fun s M₀ => ?_⟩
  let S : Finset (List Bool) := (Finset.range M₀).biUnion fun n => (BitString.enumList n).toFinset
  let B_fin : ℕ := S.sup fun x => 2 ^ r_v x * (2 * r_v x + 3) + 1
  obtain ⟨x, hxA, hx_hard⟩ := hfail (s + Polynomial.C B_fin)
  have hgt (f : BitString (r_v x) → Bool) (hf : (SuccinctVerifier.toCNF (D x)).eval f = true) :
      s.eval x.length + B_fin < complexity Boolean.interpretation (single f) := by
    simpa only [Polynomial.eval_add, Polynomial.eval_C] using hx_hard f hf
  have hx_ge : M₀ ≤ x.length := by
    by_contra! hlt
    obtain ⟨f, hf⟩ := (hA_sat x).1 hxA
    have hxS : x ∈ S := Finset.mem_biUnion.2
      ⟨x.length, Finset.mem_range.2 hlt, List.mem_toFinset.2 (BitString.mem_enumList.2 rfl)⟩
    have hle := (complexity_le_two_pow_mul_add_one f).trans
      (Finset.le_sup (f := fun z => 2 ^ r_v z * (2 * r_v z + 3) + 1) hxS)
    have := hgt f hf
    omega
  exact ⟨x, hxA, hx_ge, fun f hf => Nat.lt_of_add_right_lt (hgt f hf)⟩

private def litSat (r : ℕ) (w outBits : List Bool) (j : ℕ) : Bool :=
  MCSP.tableValue w ((outBits.drop (j * (r + 1))).take r) == outBits.getD (j * (r + 1) + r) false

private def clauseSat (code : CircuitCode) (r : ℕ) (w idxList : List Bool) : Bool :=
  let outBits := evalCircuitOutputs code idxList
  litSat r w outBits 0 || litSat r w outBits 1 || litSat r w outBits 2

private theorem clauseSat_ofFn_iff {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1)))
    (w : List Bool) (idx : BitString q) :
    clauseSat D.code r w (List.ofFn idx) = true ↔
      (SuccinctVerifier.clause D idx).eval (MCSP.tableFunction r w) = true := by
  rw [clauseSat, evalCircuitOutputs_code, SuccinctVerifier.eval_clause_eq_true_iff]
  have hlit (j : Fin 3) :
      litSat r w (List.ofFn (D.eval Boolean.interpretation idx)) j.val = true ↔
        MCSP.tableFunction r w
          (fun i => D.eval Boolean.interpretation idx (SuccinctVerifier.addressWire r j i)) =
          D.eval Boolean.interpretation idx (SuccinctVerifier.signWire r j) := by
    have hjr : j.val * (r + 1) + r < 3 * (r + 1) := (SuccinctVerifier.signWire r j).isLt
    have haddr :
        ((List.ofFn (D.eval Boolean.interpretation idx)).drop (j.val * (r + 1))).take r =
          List.ofFn fun i : Fin r =>
            D.eval Boolean.interpretation idx (SuccinctVerifier.addressWire r j i) := by
      refine List.ext_getElem ?_ fun k _ hk => ?_
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        omega
      · simp only [List.length_ofFn] at hk
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
          SuccinctVerifier.addressWire]
    simp only [litSat, beq_iff_eq, MCSP.tableFunction, haddr, List.getD_ofFn_of_lt _ hjr]
    rfl
  rw [Bool.or_eq_true, Bool.or_eq_true]
  refine ⟨fun h => ?_, fun ⟨⟨j, hj⟩, h⟩ => ?_⟩
  · rcases h with (h | h) | h
    · exact ⟨0, (hlit 0).1 h⟩
    · exact ⟨1, (hlit 1).1 h⟩
    · exact ⟨2, (hlit 2).1 h⟩
  · interval_cases j
    · exact Or.inl (Or.inl ((hlit 0).2 h))
    · exact Or.inl (Or.inr ((hlit 1).2 h))
    · exact Or.inr ((hlit 2).2 h)

private theorem all_clauseSat_iff {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1)))
    (w : List Bool) :
    (BitString.enumList q).all (clauseSat D.code r w) = true ↔
      (SuccinctVerifier.toCNF D).eval (MCSP.tableFunction r w) = true := by
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff, List.all_eq_true]
  constructor
  · intro h idx
    exact (clauseSat_ofFn_iff D w idx).1 (h _ (BitString.mem_enumList.2 List.length_ofFn))
  · intro h z hz
    have hof : List.ofFn (BitString.ofList q z) = z :=
      BitString.ofFn_ofList (BitString.mem_enumList.1 hz)
    rw [← hof]
    exact (clauseSat_ofFn_iff D w _).2 (h _)

private theorem polyBounded_two_pow_min_of_bound {α : Type} {enc : α ↪ List Bool}
    {cap bound : α → ℕ} (hbound : ComputableInPolyTime bound enc encUnary)
    (hcap_le : ∀ p, 2 ^ cap p ≤ bound p) (f : α → ℕ) :
    PolyBounded (fun p => (enc p).length) (fun p => 2 ^ min (f p) (cap p)) :=
  hbound.polyBounded.mono fun p =>
    (Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)).trans (hcap_le p)

private def cnfCheckCore (q_D r_D : List Bool → ℕ)
    (D : ∀ x, Circuit Boolean.signature (q_D x) (3 * (r_D x + 1)))
    (x tbl : List Bool) (cap : ℕ) : Bool :=
  (BitString.enumList (min (q_D x) cap)).all (clauseSat (D x).code (r_D x) tbl)

private theorem computableInPolyTime_cnfCheckCore {α : Type} {enc : α ↪ List Bool}
    {q_D r_D : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q_D x) (3 * (r_D x + 1)))
    (hq : ComputableInPolyTime q_D encBits encUnary)
    (hr : ComputableInPolyTime r_D encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    {inst tbl : α → List Bool} {cap bound : α → ℕ}
    (hinst : ComputableInPolyTime inst enc encBits)
    (htbl : ComputableInPolyTime tbl enc encBits)
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hbound : ComputableInPolyTime bound enc encUnary)
    (hcap_le : ∀ p, 2 ^ cap p ≤ bound p) :
    ComputableInPolyTime (fun p => cnfCheckCore q_D r_D D (inst p) (tbl p) (cap p))
      enc encBool := by
  open ComputableInPolyTime in
  have hlist := bitsEnumList_of_polyBounded
    (show ComputableInPolyTime (fun p => min (q_D (inst p)) (cap p)) enc encUnary by polytime)
    (polyBounded_two_pow_min_of_bound hbound hcap_le fun p => q_D (inst p))
  have htest : ComputableInPolyTime
      (fun p : α × List Bool => clauseSat (D (inst p.1)).code (r_D (inst p.1)) (tbl p.1) p.2)
      (encProd enc encBits) encBool := by
    let encQ := encProd enc encBits
    have _ := computableInPolyTime_evalCircuitOutputs (hD.comp (hinst.comp (fst enc encBits)))
      (snd enc encBits)
    have _ := MCSP.computableInPolyTime_tableValue
    have hlit (j : ℕ) : ComputableInPolyTime
        (fun p : α × List Bool =>
          litSat (r_D (inst p.1)) (tbl p.1) (evalCircuitOutputs (D (inst p.1)).code p.2) j)
        encQ encBool := by
      have _ := bitsGetDWithInput (encIn := encQ)
        (list := fun p : α × List Bool => evalCircuitOutputs (D (inst p.1)).code p.2)
        (index := fun p : α × List Bool => j * (r_D (inst p.1) + 1) + r_D (inst p.1))
        (by polytime) (by polytime) false
      polytime [litSat]
    have _ := hlit 0
    have _ := hlit 1
    have _ := hlit 2
    polytime [clauseSat]
  exact allWithInput hlist htest

private abbrev IKWPadIn := NondetCAPPInput Boolean.signature × ℕ

private abbrev encIKWPadIn : IKWPadIn ↪ List Bool :=
  encProd (encNondetCAPPInput Boolean.signature Boolean.encOp) encUnary

private def ikwCappPad (d : ℕ) {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1))) (inp : IKWPadIn) : Option ℚ :=
  let m := inp.1.arity
  let x := inp.1.advice
  let c := inp.1.circuit
  let w := inp.1.witness
  let N := Nat.log 2 inp.2
  let S := (m + 1) ^ d
  let ℓ := tableSeedLength (r_v x) S m
  let ℓ' := min ℓ N
  let okPar := decide (q x ≤ N) && decide (r_v x ≤ N) &&
    decide (w.length = 2 ^ min (r_v x) N) && decide (ℓ ≤ N)
  let okCnf := cnfCheckCore q r_v D x w N
  if okPar && okCnf then
    let acc := ((BitString.enumList ℓ').filter fun seed =>
      c.2.eval Boolean.interpretation
        (BitString.ofList c.1 (tableGeneratorList S m w seed)) 0).length
    some ((acc : ℚ) / ((2 ^ ℓ' : ℕ) : ℚ))
  else none

private theorem computableInPolyTime_ikwCappPad (d : ℕ) {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)))
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r_v encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ComputableInPolyTime (ikwCappPad d D) encIKWPadIn (encOption encRat) := by
  open ComputableInPolyTime in
  have h1 := fst (encNondetCAPPInput Boolean.signature Boolean.encOp) encUnary
  have hm := encNondetCAPPInput_arity_polyTime Boolean.signature Boolean.encOp h1
  have hx := encNondetCAPPInput_advice_polyTime Boolean.signature Boolean.encOp h1
  have hc := encNondetCAPPInput_circuit_polyTime Boolean.signature Boolean.encOp h1
  have hw := encNondetCAPPInput_witness_polyTime Boolean.signature Boolean.encOp h1
  have hN : ComputableInPolyTime (fun inp : IKWPadIn => Nat.log 2 inp.2) encIKWPadIn encUnary := by
    polytime
  have hcap_le (inp : IKWPadIn) : 2 ^ Nat.log 2 inp.2 ≤ inp.2 + 1 :=
    (Nat.pow_le_pow_right Nat.two_pos (Nat.log_mono_right (Nat.le_succ _))).trans
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
  have hbound : ComputableInPolyTime (fun inp : IKWPadIn => inp.2 + 1) encIKWPadIn encUnary := by
    polytime
  have hS : ComputableInPolyTime (fun inp : IKWPadIn => (inp.1.arity + 1) ^ d)
      encIKWPadIn encUnary := by polytime
  have hℓ := computableInPolyTime_tableSeedLength (hr.comp hx) hS hm
  have hℓ' := unary_min' hℓ hN
  have _ : ComputableInPolyTime
      (fun inp : IKWPadIn => 2 ^ min (r_v inp.1.advice) (Nat.log 2 inp.2)) encIKWPadIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp (unary_min' (hr.comp hx) hN)) hbound
      fun inp => (Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)).trans (hcap_le inp)
  have hokPar : ComputableInPolyTime
      (fun inp : IKWPadIn =>
        decide (q inp.1.advice ≤ Nat.log 2 inp.2) && decide (r_v inp.1.advice ≤ Nat.log 2 inp.2) &&
          decide (inp.1.witness.length = 2 ^ min (r_v inp.1.advice) (Nat.log 2 inp.2)) &&
          decide (tableSeedLength (r_v inp.1.advice) ((inp.1.arity + 1) ^ d) inp.1.arity ≤
            Nat.log 2 inp.2)) encIKWPadIn encBool := by polytime
  have hacc := (length encBits).comp (filterWithInput
    (test := fun inp seed => inp.1.circuit.2.eval Boolean.interpretation
      (BitString.ofList inp.1.circuit.1
        (tableGeneratorList ((inp.1.arity + 1) ^ d) inp.1.arity inp.1.witness seed)) 0)
    (bitsEnumList_of_polyBounded hℓ' (polyBounded_two_pow_min_of_bound hbound hcap_le _))
    (Boolean.computableInPolyTime_evalCircuit (hc.comp (fst _ _))
      (computableInPolyTime_tableGeneratorList
        (hS.comp (fst _ _)) (hm.comp (fst _ _)) (hw.comp (fst _ _)) (snd _ _))))
  exact ((bool_and' hokPar (computableInPolyTime_cnfCheckCore D hq hr hD hx hw hN hbound hcap_le)
    ).ite ((optionSome encRat).comp (rat_div' (rat_natCast.comp (unary_to_binary.comp hacc))
      (rat_natCast.comp (binary_two_pow.comp hℓ')))) (const none)).of_enc_eq fun _ =>
    congrArg (encOption encRat) (by simp only [ikwCappPad, Function.comp_apply])

private theorem eventually_ikw_params {d c_seed c_r d_r K_pad E M_time : ℕ}
    (hd_r : 1 ≤ d_r) (hK : 1 ≤ K_pad) (hE : 2 * d_r + 2 ≤ E) :
    ∀ᶠ k : ℕ in atTop,
      M_time ≤ (k + 2) ^ E ∧
      c_r * (k + 1) ^ d_r ≤ (k + 2) ^ E ∧
      c_seed * (c_r * (k + 1) ^ d_r +
          Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) + 1) ^ 2 +
        (c_r * (k + 1) ^ d_r + 2) ≤ (k + 2) ^ (2 * d_r + 2) / K_pad := by
  obtain ⟨eL, heL⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (by fun_prop : PolynomiallyBounded fun k =>
      c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1)
  let B_all : ℕ := c_r + eL + 2
  filter_upwards [eventually_ge_atTop (max M_time (K_pad * (c_seed * B_all ^ 2 + c_r + 4) + 16))]
    with k hk
  let R := c_r * (k + 1) ^ d_r
  let L := Nat.log 2 (R + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1)
  have hk_big : K_pad * (c_seed * B_all ^ 2 + c_r + 4) + 16 ≤ k := (le_max_right _ _).trans hk
  have hpow_d : k + 2 ≤ (k + 2) ^ d_r := Nat.le_self_pow (by omega) _
  have hpow_k1 : (k + 1) ^ d_r ≤ (k + 2) ^ d_r := Nat.pow_le_pow_left (by omega) d_r
  have hcr_le : c_r ≤ k + 2 := by
    have := Nat.mul_le_mul hK (show c_r ≤ c_seed * B_all ^ 2 + c_r + 4 by omega)
    omega
  have hR_m : R ≤ (k + 2) ^ E :=
    ((Nat.mul_le_mul hcr_le hpow_k1).trans_eq (pow_succ' _ _).symm).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hL_bd : L ≤ eL * (k + 2) ^ d_r :=
    ((Nat.log_le_clog 2 _).trans (heL k)).trans
      (Nat.mul_le_mul_left eL ((Nat.add_le_add_right (Nat.log_le_self 2 k) 1).trans
        ((by omega : k + 1 ≤ k + 2).trans hpow_d)))
  refine ⟨((le_max_left _ _).trans hk).trans
      ((by omega : k ≤ k + 2).trans (Nat.le_self_pow (by omega) _)),
    hR_m, (Nat.le_div_iff_mul_le hK).2 ?_⟩
  have hinner : R + L + 1 ≤ B_all * (k + 2) ^ d_r := by
    have := Nat.mul_le_mul_left c_r hpow_k1
    have : 1 ≤ (k + 2) ^ d_r := Nat.one_le_pow _ _ (by omega)
    dsimp only [R, B_all] at this ⊢
    nlinarith only [this, hL_bd, ‹c_r * (k + 1) ^ d_r ≤ c_r * (k + 2) ^ d_r›]
  have hsq : (R + L + 1) ^ 2 ≤ B_all ^ 2 * (k + 2) ^ (2 * d_r) :=
    (Nat.pow_le_pow_left hinner 2).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm d_r 2])
  have hsum : c_seed * (R + L + 1) ^ 2 + (R + 2) ≤
      (c_seed * B_all ^ 2 + c_r + 4) * (k + 2) ^ (2 * d_r) := by
    have hA := Nat.mul_le_mul_left c_seed hsq
    have hB : R ≤ c_r * (k + 2) ^ (2 * d_r) :=
      Nat.mul_le_mul_left c_r (hpow_k1.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have h1p2 : 1 ≤ (k + 2) ^ (2 * d_r) := Nat.one_le_pow _ _ (by omega)
    nlinarith only [hA, hB, h1p2]
  exact ((mul_comm _ K_pad ▸ Nat.mul_le_mul_left K_pad hsum).trans
    (mul_assoc K_pad _ _ ▸ Nat.mul_le_mul_right _
      ((by omega : _ ≤ k + 2).trans (Nat.le_self_pow (n := 2) (by decide) _)))).trans_eq
    (by rw [← pow_add, Nat.add_comm 2 (2 * d_r)])

private theorem eventually_ikw_plen {r C_cap d_cap C_pad D_p K_pad : ℕ}
    {P_len : ℕ → ℕ} (hP_pb : PolynomiallyBounded P_len)
    (hr0 : r ≠ 0) (hK4 : 4 ≤ K_pad) :
    ∀ᶠ m : ℕ in atTop,
      C_cap * (m + 1) ^ d_cap + P_len m + (C_pad + 1) * 8 ^ D_p ≤
        2 ^ (Nat.nthRoot r m / K_pad) ∧
      2 ^ (Nat.nthRoot r m / K_pad + 1) * (Nat.nthRoot r m + 2) ≤ 2 ^ Nat.nthRoot r m := by
  have h1 := (QuasipolynomiallyBounded.of_polynomiallyBounded (f := fun m =>
    (2 * (C_cap * (m + 1) ^ d_cap + P_len m + (C_pad + 1) * 8 ^ D_p)) ^ K_pad)
    (by fun_prop)).eventually_le_two_pow_nthRoot (Nat.pos_of_ne_zero hr0)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun a => 2 * a + 4) (by fun_prop))
  filter_upwards [h1, eventually_ge_atTop ((2 * A₀ + 8) ^ r)] with m hm hmA
  have hnr_ge : 2 * A₀ + 8 ≤ Nat.nthRoot r m := (Nat.le_nthRoot_iff hr0).2 hmA
  constructor
  · have hdiv_up : Nat.nthRoot r m ≤ K_pad * (Nat.nthRoot r m / K_pad + 1) := by
      have := Nat.div_add_mod (Nat.nthRoot r m) K_pad
      have := Nat.mod_lt (Nat.nthRoot r m) (by omega : 0 < K_pad)
      rw [mul_add, mul_one]
      omega
    have hpow := hm.trans ((Nat.pow_le_pow_right Nat.two_pos hdiv_up).trans_eq
      (by rw [mul_comm, pow_mul, pow_succ']))
    have h2le := (Nat.pow_le_pow_iff_left (by omega : K_pad ≠ 0)).1 hpow
    omega
  · have hq : Nat.nthRoot r m / K_pad + 1 + Nat.nthRoot r m / 2 ≤ Nat.nthRoot r m := by
      have := Nat.div_le_div_left (a := Nat.nthRoot r m) hK4 (by decide : 0 < 4)
      omega
    have hlog_nr : Nat.nthRoot r m + 2 ≤ 2 ^ (Nat.nthRoot r m / 2) := by
      have := hA₀ (Nat.nthRoot r m / 2) (by omega)
      omega
    exact ((Nat.mul_le_mul_left _ hlog_nr).trans_eq (pow_add 2 _ _).symm).trans
      (Nat.pow_le_pow_right Nat.two_pos hq)

private theorem ikwCappPad_complete_and_sound {d m N c_G : ℕ}
    (hfool_G : TableGeneratorFoolsWith (1 / 12) c_G)
    {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)))
    (x : List Bool) (c : Circuit Boolean.signature m 1) (hc : c.size ≤ (m + 1) ^ d)
    (hhard : ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
      c_G * (r_v x + (m + 1) ^ d + m + 1) ^ c_G <
        complexity Boolean.interpretation (single f))
    (hq_N : q x ≤ N) (hr_N : r_v x ≤ N)
    (hℓ_N : tableSeedLength (r_v x) ((m + 1) ^ d) m ≤ N) :
    (∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
      (ikwCappPad d D (⟨m, x, ⟨m, c⟩, List.ofFn (MCSP.truthTable (r_v x) f)⟩, 2 ^ N)).isSome) ∧
    (∀ w : List Bool, ∀ μ : ℚ,
      ikwCappPad d D (⟨m, x, ⟨m, c⟩, w⟩, 2 ^ N) = some μ →
        |μ - (c.satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12) := by
  have hpar_eq (w : List Bool) :
      ikwCappPad d D (⟨m, x, ⟨m, c⟩, w⟩, 2 ^ N) =
        if w.length = 2 ^ r_v x ∧
            (BitString.enumList (q x)).all (clauseSat (D x).code (r_v x) w) = true then
          let acc := ((BitString.enumList (tableSeedLength (r_v x) ((m + 1) ^ d) m)).filter
            fun seed => c.eval Boolean.interpretation
              (BitString.ofList m (tableGeneratorList ((m + 1) ^ d) m w seed)) 0).length
          some ((acc : ℚ) / ((2 ^ tableSeedLength (r_v x) ((m + 1) ^ d) m : ℕ) : ℚ))
        else none := by
    unfold ikwCappPad cnfCheckCore
    dsimp only
    rw [Nat.log_pow Nat.one_lt_two N]
    simp only [hq_N, hr_N, hℓ_N, decide_true, Bool.true_and, Bool.and_true,
      min_eq_left hq_N, min_eq_left hr_N, min_eq_left hℓ_N, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro f hf_sat
    rw [hpar_eq, ite_eq_left ⟨List.length_ofFn,
      (all_clauseSat_iff (D x) _).2 (by rwa [MCSP.tableFunction_ofFn_truthTable])⟩]
    rfl
  · intro w μ hμ
    rw [hpar_eq] at hμ
    split_ifs at hμ with hcond
    obtain rfl := Option.some.inj hμ
    have htest : complexity Boolean.interpretation
        (single fun r_bits : BitString m => c.eval Boolean.interpretation r_bits 0) ≤
        (m + 1) ^ d :=
      (complexity_le_of_computes c fun _ => funext fun o => by
        rw [Subsingleton.elim o 0]
        rfl).trans hc
    have hfoil := hfool_G (r_v x) ((m + 1) ^ d) m (MCSP.tableFunction (r_v x) w)
      (hhard _ ((all_clauseSat_iff (D x) w).1 hcond.2))
      (fun r_bits => c.eval Boolean.interpretation r_bits 0) htest
    have hcnt : ((BitString.enumList (tableSeedLength (r_v x) ((m + 1) ^ d) m)).filter
          fun seed => c.eval Boolean.interpretation
            (BitString.ofList m (tableGeneratorList ((m + 1) ^ d) m w seed)) 0).length =
        #{z : BitString (tableSeedLength (r_v x) ((m + 1) ^ d) m) |
          c.eval Boolean.interpretation
            (tableGenerator (r_v x) ((m + 1) ^ d) m (MCSP.tableFunction (r_v x) w) z) 0 =
            true} := by
      rw [← List.countP_eq_length_filter, BitString.countP_enumList]
      exact congrArg Finset.card (Finset.filter_congr fun z _ => by
        rw [tableGeneratorList_eq ((m + 1) ^ d) m w hcond.1 z, BitString.ofList_ofFn])
    rw [hcnt]
    exact Rat.cast_le (K := ℝ).1 (by
      simpa only [Circuit.satCount, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
        hfoil.le)

private def ikwCappTrunc (d r K_pad : ℕ) {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)))
    (inp : NondetCAPPInput Boolean.signature) : Option ℚ :=
  let N := Nat.nthRoot r inp.arity / K_pad
  ikwCappPad d D (⟨inp.arity, inp.advice, inp.circuit, inp.witness.take (2 ^ N)⟩, 2 ^ N)

private theorem computableInO_ikwCappTrunc (d r : ℕ) (hr0 : r ≠ 0) {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r_v encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ∃ (K_pad M_time : ℕ) (T S : NondetCAPPInput Boolean.signature → ℕ),
      4 ≤ K_pad ∧
      ComputableInOWithOutput (ikwCappTrunc d r K_pad D)
        (encNondetCAPPInput Boolean.signature Boolean.encOp) (encOption encRat) T S ∧
      ∀ (m : ℕ) (adv : List Bool) (c : Circuit Boolean.signature m 1) (π : List Bool),
        M_time ≤ m → adv.length ≤ Nat.nthRoot r m → c.size ≤ (m + 1) ^ d →
        π.length ≤ 2 ^ Nat.nthRoot r m →
        T ⟨m, adv, ⟨m, c⟩, π⟩ ≤ 40 * 2 ^ Nat.nthRoot r m + 40 := by
  obtain ⟨E_c, hEc_pb, hEc⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun m => (m + 1) ^ d) (by fun_prop) (by fun_prop)
  obtain ⟨T_pad, _, hT_pb, _, hpadO⟩ :=
    (computableInPolyTime_ikwCappPad d D hq_pt hr_pt hD_pt).exists_computableInO
  obtain ⟨C_pad, D_pad, hC_pad⟩ := hT_pb.exists_le
  let D_p := max D_pad 2
  let K_pad := 2 * D_p + 4
  let cap_exp (m : ℕ) : ℕ := Nat.nthRoot r m / K_pad
  have hcap_pt : ComputableInPolyTime cap_exp encUnary encUnary := by
    have _ : ComputableInPolyTime (fun m => Nat.nthRoot r m) encUnary encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded
        (ComputableInPolyTime.binary_nthRoot' (.const r) (by polytime)) (by polytime)
        (Nat.nthRoot_le_self (Nat.pos_of_ne_zero hr0))
    have _ := ComputableInPolyTime.unary_div_const K_pad
    polytime [cap_exp]
  obtain ⟨T_cap, _, hTcap_pb, _, hcapO⟩ := hcap_pt.exists_computableInO
  obtain ⟨C_cap, d_cap, hCcap⟩ := hTcap_pb.exists_le
  let encIn := encNondetCAPPInput Boolean.signature Boolean.encOp
  have hAr := encNondetCAPPInput_arity_inO Boolean.signature Boolean.encOp
  have hPuO := ComputableInOWithOutput.unary_two_pow.comp (hcapO.comp hAr)
  have hVO := hpadO.comp ((encNondetCAPPInput_mk_inO Boolean.signature Boolean.encOp hAr
    (encNondetCAPPInput_advice_inO Boolean.signature Boolean.encOp)
    (encNondetCAPPInput_circuit_inO Boolean.signature Boolean.encOp)
    (ComputableInDegree.listToBits.inO_one.comp_linear (ComputableInOWithOutput.take'
      (ComputableInDegree.bitsToList.inO_one.comp_linear
        (encNondetCAPPInput_witness_inO Boolean.signature Boolean.encOp)) hPuO))).prod hPuO)
  let P_len (m : ℕ) : ℕ := 12 * m + 2 * E_c m + 32
  obtain ⟨M_time, hM_time⟩ := eventually_atTop.1 (eventually_ikw_plen
    (C_cap := C_cap) (d_cap := d_cap) (C_pad := C_pad) (D_p := D_p) (K_pad := K_pad)
    (by fun_prop : PolynomiallyBounded P_len) hr0 (by omega))
  refine ⟨K_pad, M_time, _, _, by omega, hVO, fun m adv c π hm_time hadv hc hπ => ?_⟩
  set N := cap_exp m with hN_def
  obtain ⟨hPlen_bd, h2q_bd⟩ := hM_time m hm_time
  have hN_eq : Nat.nthRoot r m / K_pad = N := hN_def.symm
  rw [hN_eq] at hPlen_bd h2q_bd
  have hclen : (Boolean.encCircuit 1 ⟨m, c⟩).length ≤ E_c m := hEc m ⟨m, c⟩ le_rfl hc
  have hα_m : adv.length ≤ m := hadv.trans (Nat.nthRoot_le_self (Nat.pos_of_ne_zero hr0) m)
  have hinp_bd (w : List Bool) : (encIn ⟨m, adv, ⟨m, c⟩, w⟩).length ≤ P_len m + w.length := by
    dsimp only [Boolean.encCircuit] at hclen
    enc_len [encIn, encNondetCAPPInput_apply, encNondetCAPPInputFields, P_len]
  have hinp_le := (hinp_bd π).trans (Nat.add_le_add_left hπ _)
  have htrunc_le : (encIKWPadIn (⟨m, adv, ⟨m, c⟩, π.take (2 ^ N)⟩, 2 ^ N)).length + 1 ≤
      8 * 2 ^ N := by
    have ht := List.length_take_le (2 ^ N) π
    have hsub := hinp_bd (π.take (2 ^ N))
    have h1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    dsimp only [encIn] at hsub
    enc_len [encIKWPadIn]
  have hTpad_le : T_pad (⟨m, adv, ⟨m, c⟩, π.take (2 ^ N)⟩, 2 ^ N) ≤ 2 ^ Nat.nthRoot r m := by
    have hDle : D_pad ≤ D_p := le_max_left _ _
    have hC8 : C_pad * 8 ^ D_p ≤ 2 ^ N :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right C_pad 1)).trans (by omega)
    have hDN : N + D_p * N ≤ Nat.nthRoot r m := by
      have hle : (1 + D_p) * N ≤ K_pad * N := Nat.mul_le_mul_right N (by omega)
      rw [Nat.add_mul, one_mul] at hle
      exact hle.trans (hN_eq ▸ Nat.mul_div_le _ _)
    calc T_pad _ ≤ C_pad * (8 * 2 ^ N) ^ D_pad :=
          (hC_pad _).trans (Nat.mul_le_mul_left C_pad (Nat.pow_le_pow_left htrunc_le D_pad))
      _ ≤ C_pad * (8 ^ D_p * 2 ^ (D_p * N)) := Nat.mul_le_mul_left C_pad <| by
          rw [mul_pow, ← pow_mul, mul_comm N D_pad]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hDle)
            (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right N hDle))
      _ ≤ 2 ^ N * 2 ^ (D_p * N) := (Nat.mul_assoc _ _ _).symm ▸ Nat.mul_le_mul_right _ hC8
      _ ≤ 2 ^ Nat.nthRoot r m := (pow_add 2 _ _).symm ▸ Nat.pow_le_pow_right Nat.two_pos hDN
  have hTcap_le : T_cap m ≤ 2 ^ N := by
    have hc := hCcap m
    enc_len at hc
  have h2N_le : 2 ^ N ≤ 2 ^ Nat.nthRoot r m :=
    Nat.pow_le_pow_right Nat.two_pos (hN_eq ▸ Nat.div_le_self _ _)
  have he_le : (N + 1) * 2 ^ N ≤ 2 ^ Nat.nthRoot r m :=
    mul_comm _ (2 ^ N) ▸ (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ N))
      (Nat.add_le_add_right (hN_eq ▸ Nat.div_le_self _ _) _ |>.trans (by omega))).trans h2q_bd
  dsimp only [Function.comp_apply]
  rw [← hN_def]
  dsimp only [encIn] at hinp_le
  have hPlen_2 : P_len m ≤ 2 ^ Nat.nthRoot r m := (by omega : P_len m ≤ 2 ^ N).trans h2N_le
  enc_len [length_encList_encBool]

end IKWNondetCAPPInternals

/-- **IKW hard-witness `NondetCAPP` necessity branch**: if `EXP ⊆ P/poly` and `NEXP ⊄ P/poly`,
then `P/poly` admits infinitely-often subexponential nondeterministic `CAPP` with `≤ m^{1/r}`
bits of advice. -/
theorem hasIOSubexpNondetCAPP_PPoly_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly
    (hEXP : EXP encBits ⊆ PPolyOn encBits) (hNEXP : ¬ (NEXP encBits ⊆ PPolyOn encBits)) :
    HasIOSubexpNondetCAPPForPPoly := by
  classical
  obtain ⟨A, q, r_v, D, _, hq_pt, hr_pt, hD_pt, hqr, hA_sat, hHard⟩ :=
    exists_hard_succinctDecoder_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly hEXP hNEXP
  obtain ⟨c_G, hfool_G⟩ := exists_tableGenerator_foolsWith (ε := (1 : ℝ) / 12) (by norm_num)
  obtain ⟨c_seed, hc_seed⟩ := tableSeedLength_le
  obtain ⟨c_r, d_r0, hcr0⟩ := hr_pt.polyBounded.exists_le
  let d_r := max d_r0 1
  have hcr (x : List Bool) : r_v x ≤ c_r * (x.length + 1) ^ d_r :=
    (hcr0 x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  intro d r hr
  have hr0 : r ≠ 0 := by omega
  obtain ⟨K_pad, M_time, T, S, hK4, hVO, hT_bd⟩ :=
    computableInO_ikwCappTrunc d r hr0 D hq_pt hr_pt hD_pt
  let E : ℕ := r * (2 * d_r + 2) + 1
  obtain ⟨M_big, hM_big⟩ := eventually_atTop.1 (eventually_ikw_params
    (d := d) (c_seed := c_seed) (c_r := c_r) (d_r := d_r) (K_pad := K_pad) (E := E)
    (M_time := M_time) (le_max_right _ _) (by omega)
    (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ hr)))
  let s_star : Polynomial ℕ :=
    Polynomial.C c_G * (Polynomial.C 4 * ((Polynomial.X + 2) ^ E + 1) ^ (max d 1)) ^ c_G
  let goodX (m : ℕ) : Prop :=
    ∃ x ∈ A, m = (x.length + 2) ^ E ∧ M_big ≤ x.length ∧
      ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
        s_star.eval x.length < complexity Boolean.interpretation (single f)
  let α (m : ℕ) : List Bool := if h : goodX m then Classical.choose h else []
  have hα_len (m : ℕ) : (α m).length ≤ Nat.nthRoot r m := by
    dsimp only [α]
    split_ifs with h
    · obtain ⟨_, hm_eq, _, _⟩ := Classical.choose_spec h
      exact (Nat.le_nthRoot_iff hr0).2 (((Nat.pow_le_pow_left (by omega) r).trans
        (Nat.pow_le_pow_right (by omega)
          (Nat.le_succ_of_le (Nat.le_mul_of_pos_right r (by omega))))).trans_eq hm_eq.symm)
    · simp
  refine ⟨_, _, _, α, 40, hVO, hα_len, frequently_atTop.2 fun M₀ => ?_⟩
  obtain ⟨x₀, hx₀A, hx₀_ge, hx₀_hard⟩ := hHard s_star (max M₀ M_big)
  let m := (x₀.length + 2) ^ E
  have hgm : goodX m := ⟨x₀, hx₀A, rfl, (le_max_right _ _).trans hx₀_ge, hx₀_hard⟩
  refine ⟨m, ((le_max_left _ _).trans hx₀_ge).trans ((Nat.le_add_right _ 2).trans
    (Nat.le_self_pow (by omega : E ≠ 0) _)), fun c hc => ?_⟩
  set x := Classical.choose hgm
  obtain ⟨hxA, hm_eq, hx_big, hx_hard⟩ := Classical.choose_spec hgm
  have hαm : α m = x := dite_eq_left hgm
  obtain ⟨hm_time, hrx_m, hparam_div⟩ := hM_big x.length hx_big
  rw [← hm_eq] at hm_time hrx_m
  set N := Nat.nthRoot r m / K_pad
  have hnr_ge : (x.length + 2) ^ (2 * d_r + 2) ≤ Nat.nthRoot r m :=
    (Nat.le_nthRoot_iff hr0).2 (hm_eq ▸ (Nat.pow_mul _ _ _).symm ▸
      Nat.pow_le_pow_right (by omega)
        (Nat.le_succ_of_le (mul_comm r (2 * d_r + 2) ▸ le_rfl)))
  have hrx_le : r_v x ≤ c_r * (x.length + 1) ^ d_r := hcr x
  have hseed_le : tableSeedLength (r_v x) ((m + 1) ^ d) m + (r_v x + 2) ≤ N :=
    (Nat.add_le_add ((hc_seed (r_v x) ((m + 1) ^ d) m).trans <| by
        rw [hm_eq]
        gcongr)
      (Nat.add_le_add_right hrx_le 2)).trans (hparam_div.trans (Nat.div_le_div_right hnr_ge))
  have hhard_le : c_G * (r_v x + (m + 1) ^ d + m + 1) ^ c_G ≤ s_star.eval x.length := by
    have hbase : r_v x + (m + 1) ^ d + m + 1 ≤ 4 * (m + 1) ^ (max d 1) := by
      have h1 : m + 1 ≤ (m + 1) ^ (max d 1) := Nat.le_self_pow (by omega) _
      have h2 : (m + 1) ^ d ≤ (m + 1) ^ (max d 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left _ _)
      omega
    simp only [s_star, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    exact hm_eq ▸ Nat.mul_le_mul_left c_G (Nat.pow_le_pow_left hbase c_G)
  have hqr_x := hqr x
  obtain ⟨hComp, hSound⟩ := ikwCappPad_complete_and_sound (N := N) hfool_G D x c hc
    (fun f hf => hhard_le.trans_lt (hx_hard f hf)) (by omega) (by omega) (by omega)
  constructor
  · obtain ⟨f, hf_sat⟩ := (hA_sat x).1 hxA
    have hπ_cap : (List.ofFn (MCSP.truthTable (r_v x) f)).length ≤ 2 ^ N :=
      List.length_ofFn ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
    refine ⟨_, hπ_cap.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.div_le_self _ _)), ?_⟩
    dsimp only [ikwCappTrunc]
    rw [hαm, List.take_of_length_le hπ_cap]
    exact hComp f hf_sat
  · intro π hπ
    exact ⟨hT_bd m (α m) c π hm_time (hα_len m) hc hπ,
      fun μ hμ => hSound (π.take (2 ^ N)) μ (by rwa [ikwCappTrunc, hαm] at hμ)⟩

end Cslib.Complexity
