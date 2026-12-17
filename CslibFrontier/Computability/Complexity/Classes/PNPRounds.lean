/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
public import CslibFrontier.Foundations.Data.Code.SelfCorrection
public import Mathlib.Algebra.Field.ZMod
import Cslib.Foundations.Control.Monad.IsMonadHom.List
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Data.Code.IndividualDegreeSoundness
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialDegree
import CslibFrontier.Foundations.Data.Nat.Bitwise.Sparse
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SumRing

/-!
# Bounded-round `P^{NP}` (`PNPRounds`) and single-prime `H^m` encoded history verification

This module formalizes the fine-grained bounded-adaptive `P^{NP}` oracle hierarchy
`P^{NP}[#rounds = r, length = s]` (`Cslib.Complexity.PNPRounds`, after Ren–Williams,
ECCC TR26-118, non-peer-reviewed preprint; exact locator not verified offline), together with the
algebraic encoded-computational-history engine used by the iterative win-win tower in
`CslibFrontier/Computability/Complexity/Classes/O2P/RenWilliams/EncodedHistory.lean` and
`CslibFrontier/Computability/Complexity/Classes/O2P/RenWilliams/CanonicalTower.lean`:

1. **`PNPRounds` (`P^{NP}[#rounds = r, length = s]`):**
   polynomial-time machines executing `r(|enc a|)` adaptive rounds of parallel queries to an `NP`
   verifier whose witnesses have length `s(|enc a|)` with polynomial bounds on rounds, batch sizes,
   query lengths, and active witness length, with inclusions `P ⊆ PNPRounds 0 s`,
   `P^{NP||} ⊆ PNPRounds 1 s`, and `PNPRounds r s ⊆ P^{NP}` (`PNPRounds_subset_PNP`), general
   multi-round Buss–Hay census uniqueness (`unique_roundHistory_of_census`), and the single-table
   lex-first preimage census theorem (`lexFirstPreimage_unique_of_census`).
2. **`H^m` radix bijection, `ltBoundPoly`, and exact binary-carry sum tree (`CarrySumTree`):**
   for grid `H^m = Fin m → Fin h` and a single prime `p > 4 * h + 2`, the `B_bits`-bit binary
   carry-sum tree certifies exact integer sums `∑_{k ∈ H^m} (a k).toNat` over `ZMod p` without
   modulo wraparound, uniquely determining every sum bit and carry bit
   (`carrySumTree_complete`, `carrySumTree_sound_unique`).
3. **Single-prime `H^m` polynomial zero-check system (`zeroCheckEval`):**
   for any `E ∈ MvPolynomial.restrictDegree (Fin m) (ZMod p) D`, the partial-sum polynomials
   `g_i(z, k_{< i}) = ∑_{u ∈ H} g_{i+1}(z, k_{< i} ++ [u])` with base
   `g_m(z, k) = eq_H(z, k) * E(k)` and root `g_0 = 0` verify `∀ k ∈ H^m, E(k) = 0` with perfect
   completeness, Schwartz–Zippel soundness, and **exact polynomial uniqueness**
   (`zeroCheckEval_complete`, `zeroCheckEval_sound_and_unique`).
4. **Self-corrected polynomial identity testing (`selfCorrect_identity_sound`):**
   combining `Code.exists_restrictDegree_hammingDist_lt_of_lineOracle`,
   `Code.card_lagrangeDecode_ne_le`, and `Code.card_eval_eq_zero_le_of_restrictDegree`,
   any two near-low-degree oracles whose unique nearby polynomials differ are caught by a random
   self-corrected point comparison with probability at least `1 / 2`.

## Main definitions

* `Cslib.Complexity.PNPRounds`: `P^{NP}[#rounds = r, length = s]`.
* `Cslib.Complexity.RenWilliams.radixVal`, `Cslib.Complexity.RenWilliams.radixDigits`,
  `Cslib.Complexity.RenWilliams.radixEquiv`: base-`h` bijection `(Fin m → Fin h) ≃ Fin (h ^ m)`.
* `Cslib.Complexity.RenWilliams.ltBoundPoly`: individual-degree-`(h - 1)` indicator of
  `radixVal h k < bound`.
* `Cslib.Complexity.RenWilliams.CarrySumTree`: exact binary-carry sum tree over `H^m`.
* `Cslib.Complexity.RenWilliams.eqHPoly`, `Cslib.Complexity.RenWilliams.zeroCheckEval`:
  single-prime `H^m` zero-check polynomials.

## Main results

* `Cslib.Complexity.P_subset_PNPRounds_zero`, `Cslib.Complexity.PNPParallel_subset_PNPRounds_one`,
  `Cslib.Complexity.PNPRounds_subset_PNP`.
* `Cslib.Complexity.unique_roundHistory_of_census`,
  `Cslib.Complexity.lexFirstPreimage_unique_of_census`.
* `Cslib.Complexity.RenWilliams.carrySumTree_complete`,
  `Cslib.Complexity.RenWilliams.carrySumTree_sound_unique`.
* `Cslib.Complexity.RenWilliams.zeroCheckEval_complete`,
  `Cslib.Complexity.RenWilliams.zeroCheckEval_sound_and_unique`.
* `Cslib.Complexity.RenWilliams.selfCorrect_identity_sound`.

## References

* H. Ren and R. Williams, *Near-Maximum Circuit Lower Bounds for Exponential Time with
  Merlin-Arthur Queries* (after ECCC TR26-118 / arXiv:2607.09963, non-peer-reviewed preprint;
  exact locator not verified offline)
-/

public section

namespace Cslib.Complexity

open Finset MvPolynomial Turing.MultiTapeTM Cslib.Code Cslib.Probability

/-! ### Section 1: Bounded-round `P^{NP}[#rounds = r, length = s]` and census uniqueness -/

/-- The `NP` oracle language defined by a verifier `V` at fixed witness length `s`. -/
@[expose] def npOracleAtLen (V : List Bool × List Bool → Bool) (s : ℕ) : Set (List Bool) :=
  {q | ∃ w : List Bool, w.length = s ∧ V (q, w) = true}

/-- Execute `t` adaptive rounds of parallel queries generated by `gen` against oracle `A`,
accumulating the list of Boolean answer vectors. -/
@[expose] noncomputable def runParallelRounds {α : Type} (A : Set (List Bool))
    (gen : α × List (List Bool) → List (List Bool)) (a : α) : ℕ → List (List Bool)
  | 0 => []
  | t + 1 =>
    let hist := runParallelRounds A gen a t
    let ans := (gen (a, hist)).map fun q => @decide (q ∈ A) (Classical.propDecidable _)
    hist ++ [ans]

/-- **`P^{NP}[#rounds = r, length = s]`** (after Ren–Williams, ECCC TR26-118, non-peer-reviewed
preprint; exact locator not verified offline):
problems decided in polynomial time using `r(|enc a|)` adaptive rounds of parallel queries to an
`NP` verifier `V` whose witnesses have length `s(|enc a|)`. Both `r` and the active witness length
`if r n = 0 then 0 else s n` are unary-polytime computable, and executed rounds, batch sizes,
generated query lengths, and active witness lengths are all polynomially bounded in `|enc a|`,
ensuring `PNPRounds r s enc ⊆ P^{NP}` (`PNPRounds_subset_PNP`). -/
@[expose] def PNPRounds {α : Type} (r s : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (V : List Bool × List Bool → Bool) (gen : α × List (List Bool) → List (List Bool))
      (dec : α × List (List Bool) → Bool)
      (pRounds pBatch pQuery pSize : Polynomial ℕ),
    ComputableInPolyTime r encUnary encUnary ∧
    ComputableInPolyTime (fun n => if r n = 0 then 0 else s n) encUnary encUnary ∧
    ComputableInPolyTime V (encProd encBits encBits) encBool ∧
    ComputableInPolyTime gen (encProd enc (encList encBits)) (encList encBits) ∧
    ComputableInPolyTime dec (encProd enc (encList encBits)) encBool ∧
    (∀ a, r (enc a).length ≤ pRounds.eval (enc a).length) ∧
    (∀ a, 0 < r (enc a).length → s (enc a).length ≤ pSize.eval (enc a).length) ∧
    (∀ a, ∀ t < r (enc a).length,
      let hist := runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t
      (gen (a, hist)).length ≤ pBatch.eval (enc a).length ∧
      ∀ q ∈ gen (a, hist), q.length ≤ pQuery.eval (enc a).length) ∧
    ∀ a, a ∈ L ↔
      dec (a, runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a (r (enc a).length)) =
        true}

/-- Zero rounds of `NP` queries contain all of `P`. -/
theorem P_subset_PNPRounds_zero {α : Type} (s : ℕ → ℕ) (enc : α ↪ List Bool) :
    P enc ⊆ PNPRounds (fun _ => 0) s enc := by
  rintro L ⟨f, hf, hL⟩
  refine ⟨fun _ => false, fun _ => [], fun p => f p.1, 0, 0, 0, 0,
    by fun_prop,
    by
      simp only [↓reduceIte]
      fun_prop,
    by fun_prop, by fun_prop, by fun_prop,
    fun _ => Nat.zero_le _, fun _ h => absurd h (Nat.lt_irrefl 0),
    fun _ _ h => absurd h (Nat.not_lt_zero _), fun a => ?_⟩
  simpa only [runParallelRounds] using hL a

/-- Every problem in `P^{NP||}` (`Θ₂P`) lies in `PNPRounds (fun _ => 1) s` for some polynomial
witness length `s`. -/
theorem PNPParallel_subset_PNPRounds_one {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ PNPParallel enc) :
    ∃ s : Polynomial ℕ, L ∈ PNPRounds (fun _ => 1) (fun n => s.eval n) enc := by
  classical
  obtain ⟨A, hANP, gen, dec, hgen, hdec, hL_spec⟩ := mem_PNPParallel.mp hL
  obtain ⟨pA, VA, hVA, hA⟩ := mem_NP.1 hANP
  obtain ⟨c, d, hgen_len⟩ := hgen.polyBounded_length.exists_le
  -- Bound the maximum query length in `gen a` by `Q.eval |enc a|`, then witness length by `pA ∘ Q`.
  let Q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  let s : Polynomial ℕ := pA.comp Q
  let V : List Bool × List Bool → Bool := fun p =>
    VA (p.1, p.2.take (pA.eval p.1.length))
  have hV : ComputableInPolyTime V (encProd encBits encBits) encBool := by
    unfold V
    fun_prop
  have hQ_eval : ∀ a, (encList encBits (gen a)).length ≤ Q.eval (enc a).length := fun a => by
    simpa only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hgen_len a
  refine ⟨s, V, fun p => gen p.1, fun p => dec (p.1, p.2.headD []), 1, Q, Q, s,
    by fun_prop,
    by simpa only [Nat.one_ne_zero, ↓reduceIte] using ComputableInPolyTime.unary_eval s,
    hV, by fun_prop, by fun_prop,
    fun _ => by simp, fun _ _ => le_rfl,
    fun a _ _ =>
      ⟨(SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) (gen a)).trans
          (hQ_eval a),
       fun q hq => (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
          (gen a) q hq).trans (hQ_eval a)⟩,
    fun a => ?_⟩
  rw [hL_spec a]
  simp only [runParallelRounds, List.nil_append, List.headD_cons]
  refine Iff.of_eq (congrArg (fun ans => dec (a, ans) = true) ?_)
  refine List.map_congr_left fun q hq => decide_eq_decide.mpr ?_
  have hq_le : q.length ≤ Q.eval (enc a).length :=
    (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
      (gen a) q hq).trans (hQ_eval a)
  have hplen_le : pA.eval q.length ≤ s.eval (enc a).length := by
    simpa only [s, Polynomial.eval_comp] using Polynomial.monotone_eval pA hq_le
  rw [hA q]
  simp only [npOracleAtLen, Set.mem_ofPred_eq, encBits_apply, V]
  refine ⟨fun ⟨w, hw, hVw⟩ =>
      ⟨w ++ List.replicate (s.eval (enc a).length - pA.eval q.length) false,
        by rw [List.length_append, hw, List.length_replicate, Nat.add_sub_of_le hplen_le],
        by rwa [List.take_left' hw]⟩,
    fun ⟨w, hw, hVw⟩ => ⟨w.take (pA.eval q.length),
      by rw [List.length_take, hw, Nat.min_eq_left hplen_le], hVw⟩⟩

/-- Every problem in `PNPRounds r s enc` lies in `P^{NP}` (`⋃ A ∈ NP encBits, PWithOracle A enc`).
-/
theorem PNPRounds_subset_PNP {α : Type} (r s : ℕ → ℕ) (enc : α ↪ List Bool) :
    PNPRounds r s enc ⊆ ⋃ A ∈ NP encBits, PWithOracle A enc := by
  classical
  rintro L ⟨V, gen, dec, pRounds, pBatch, pQuery, pSize, hr, hs, hV, hgen, hdec,
    _hRounds, _hSize, hBatchQuery, hL_spec⟩
  -- Build the `NP` oracle language `A = encProd encBits encUnary '' B` for fixed-length witnesses.
  let B : Set (List Bool × ℕ) :=
    {qm | ∃ w : List Bool, w.length = qm.2 ∧ V (qm.1, w) = true}
  have hB_NP : B ∈ NP (encProd encBits encUnary) := by
    refine mem_NP.mpr ⟨Polynomial.X, fun p => V (p.1.1, p.2.take p.1.2), by fun_prop, fun qm => ?_⟩
    have hm_le : qm.2 ≤ (encProd encBits encUnary qm).length := by enc_len
    simp only [B, Set.mem_ofPred_eq, Polynomial.eval_X]
    refine ⟨fun ⟨w, hw, hVw⟩ =>
        ⟨w ++ List.replicate ((encProd encBits encUnary qm).length - qm.2) false,
          by rw [List.length_append, hw, List.length_replicate, Nat.add_sub_of_le hm_le],
          by rwa [List.take_left' hw]⟩,
      fun ⟨w, hw, hVw⟩ =>
        ⟨w.take qm.2, by rw [List.length_take, hw, Nat.min_eq_left hm_le], hVw⟩⟩
  let A : Set (List Bool) := encProd encBits encUnary '' B
  refine Set.mem_iUnion₂.mpr ⟨A, mem_NP_image (.pair .bits .unary) hB_NP, ?_⟩
  let sEff (a : α) : ℕ := if r (enc a).length = 0 then 0 else s (enc a).length
  have hsEff : ComputableInPolyTime sEff enc encUnary := hs.comp (by fun_prop)
  -- Deterministic word-query program simulating `r(|enc a|)` rounds against `A`.
  let roundReqs (pair : α × List (List Bool)) : List (List Bool) :=
    ((gen pair).take (pBatch.eval (enc pair.1).length)).map fun q =>
      encProd encBits encUnary (q, sEff pair.1)
  let roundStep (a : α) (hist : List (List Bool)) : WordQueryComp Unit (List (List Bool)) :=
    (fun replies => hist ++ [replies.map (List.headD · false)]) <$>
      (roundReqs (a, hist)).mapM fun req => List.take 1 <$> OracleComp.query ((), req)
  let program (a : α) : WordQueryComp Unit Bool :=
    (fun hist => dec (a, hist)) <$> OracleComp.iterate (r (enc a).length) (roundStep a) []
  have hreqs_pt : ComputableInPolyTime roundReqs
      (encProd enc (encList encBits)) (encList encBits) := by
    unfold roundReqs
    fun_prop
  have hroundStep_ppt : IsOraclePPTOn (encProd enc (encList encBits)) (encList encBits)
      (fun pair => (fun replies => pair.2 ++ [replies.map (List.headD · false)]) <$>
        (roundReqs pair).mapM fun req => List.take 1 <$> ProbOracleComp.query ((), req)) :=
    (IsOraclePPTOn.mapM_query_take () hreqs_pt (by fun_prop)).map_with (by polytime)
  have hBatch_pt : ComputableInPolyTime (fun a => pBatch.eval (enc a).length) enc encUnary := by
    fun_prop
  have hiter_ppt : IsOraclePPTOn enc (encList encBits)
      (fun a => OracleComp.iterate (r (enc a).length)
        (fun hist => (fun replies => hist ++ [replies.map (List.headD · false)]) <$>
          (roundReqs (a, hist)).mapM fun req => List.take 1 <$> ProbOracleComp.query ((), req))
        []) :=
    IsOraclePPTOn.iterateWith_of_bounded_growth (by fun_prop) (by fun_prop) hroundStep_ppt
      (growth := fun a => 2 * pBatch.eval (enc a).length + 1) (by growth_poly)
      fun a hist next hnext => by
        obtain ⟨replies, hreplies, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        have hlen := ((OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hreplies).length_eq
        simp only [roundReqs, List.length_map, List.length_take] at hlen
        enc_len [encList_append, List.append_nil, List.length_map]
  have hprog_ppt : IsOraclePPTOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (program a)) := by
    have hhom : IsMonadHom (WordQueryComp Unit) (FunctionOracleComp Unit)
        (OracleComp.interpret ProbOracleComp.query) :=
      PFunctor.FreeM.isMonadHom_liftM ProbOracleComp.query
    convert hiter_ppt.map_with (f := fun a hist => dec (a, hist)) hdec using 1
    funext a
    simp only [program, OracleComp.interpret_map, OracleComp.interpret_iterate, roundStep,
      hhom.map_listMapM, Function.comp_def, OracleComp.interpret_query]
  -- Evaluate `program a` deterministically against `languageOracle A`.
  have hiter_eval : ∀ (a : α) (t : ℕ), t ≤ r (enc a).length →
      OracleComp.evalPure (languageOracle A) (OracleComp.iterate t (roundStep a) []) =
      runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t := by
    intro a t
    induction t with
    | zero =>
      intro _
      rfl
    | succ t ih =>
      intro ht
      rw [OracleComp.iterate_succ, OracleComp.evalPure_bind, ih (Nat.le_of_succ_le ht)]
      simp only [roundStep, OracleComp.evalPure_map, OracleComp.evalPure_mapM,
        OracleComp.evalPure_query, languageOracle_apply, List.map_map, Function.comp_def,
        runParallelRounds]
      have htake : (gen (a, runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t)).take
          (pBatch.eval (enc a).length) =
          gen (a, runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t) :=
        List.take_of_length_le (hBatchQuery a t ht).1
      have hpos : r (enc a).length ≠ 0 := by omega
      have hs_eq : sEff a = s (enc a).length := by simp [sEff, hpos]
      congr 2
      simp only [roundReqs, htake, List.map_map, Function.comp_def, hs_eq, List.take_succ_cons,
        List.take_zero, List.headD_cons]
      refine List.map_congr_left fun q _ => decide_eq_decide.mpr ?_
      simp only [A, Set.mem_image, (encProd encBits encUnary).injective.eq_iff, exists_eq_right,
        B, Set.mem_ofPred_eq, npOracleAtLen]
  refine ⟨fun a => dec (a, runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a
      (r (enc a).length)),
    ⟨program, hprog_ppt.isOraclePolyTimeOn, fun a => by
      change OracleComp.evalPure (languageOracle A) (program a) = _
      rw [OracleComp.evalPure_map, hiter_eval a (r (enc a).length) le_rfl]⟩,
    hL_spec⟩

/-- **Multi-round Buss–Hay census uniqueness**: in `r` adaptive rounds of parallel `NP` queries,
any sound answer history achieving at least the true YES-count `c*_t` in every round `t < r`
must equal the exact true answer history in every round. -/
theorem unique_roundHistory_of_census {α : Type} (A : Set (List Bool))
    (gen : α × List (List Bool) → List (List Bool)) (a : α) :
    ∀ (r : ℕ) (cand : List (List Bool)) (hlen : cand.length = r),
      (∀ t (ht : t < r),
        let qs := gen (a, cand.take t)
        let row := cand[t]'(hlen ▸ ht)
        row.length = qs.length ∧
        (∀ i (hi : i < qs.length), row.getD i false = true → qs[i] ∈ A) ∧
        ((runParallelRounds A gen a (t + 1)).getD t []).countP id ≤ row.countP id) →
      cand = runParallelRounds A gen a r := by
  classical
  have hlen_run : ∀ t, (runParallelRounds A gen a t).length = t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => simp [runParallelRounds, ih]
  intro r
  induction r with
  | zero =>
    intro cand hlen _
    exact List.eq_nil_of_length_eq_zero hlen
  | succ r ih =>
    intro cand hlen hspec
    have htake_len : (cand.take r).length = r := by simp [hlen]
    have hpref : cand.take r = runParallelRounds A gen a r :=
      ih (cand.take r) htake_len fun t ht => by
        simpa only [List.take_take, Nat.min_eq_left (by omega : t ≤ r), List.getElem_take] using
          hspec t (Nat.lt_succ_of_lt ht)
    obtain ⟨hlast_len, hlast_sound, hlast_cnt⟩ := hspec r (Nat.lt_succ_self r)
    rw [hpref] at hlast_len hlast_sound
    set qs := gen (a, runParallelRounds A gen a r)
    set trueAns := qs.map fun q => decide (q ∈ A)
    set last := cand[r]'(hlen ▸ Nat.lt_succ_self r)
    rw [show (runParallelRounds A gen a (r + 1)).getD r [] = trueAns by
      simp only [runParallelRounds, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlen_run]), hlen_run, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, qs, trueAns]] at hlast_cnt
    have hsubset :
        (univ.filter fun i : Fin qs.length => last[i.val]'(by omega) = true) ⊆
        (univ.filter fun i : Fin qs.length => decide (qs[i.val] ∈ A) = true) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hi ⊢
      exact hlast_sound i.val i.isLt (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hi)
    have hcard_last : last.countP id =
        #(univ.filter fun i : Fin qs.length => last[i.val]'(by omega) = true) := by
      rw [List.countP_eq_card_filter_getElem]
      exact Finset.card_bij (fun i _ => ⟨i.val, by omega⟩)
        (fun i hi => by simpa using hi)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j hj => ⟨⟨j.val, by omega⟩, by simpa using hj, rfl⟩)
    have hcard_true : trueAns.countP id =
        #(univ.filter fun i : Fin qs.length => decide (qs[i.val] ∈ A) = true) := by
      simpa only [trueAns, List.countP_map, Function.comp_def, id_eq, Fin.getElem_fin] using
        List.countP_eq_card_filter_getElem qs fun q => decide (q ∈ A)
    have hfin_eq := Finset.eq_of_subset_of_card_le hsubset (by omega)
    have hlast_eq : last = trueAns := by
      refine List.ext_getElem (by simp [trueAns, hlast_len]) fun i hi₁ hi₂ => ?_
      have hiq : i < qs.length := by simpa [trueAns] using hi₂
      have hmem := congrArg (fun S => (⟨i, hiq⟩ : Fin qs.length) ∈ S) hfin_eq
      simp only [mem_filter, mem_univ, true_and] at hmem
      simp only [trueAns, List.getElem_map]
      exact Bool.eq_iff_iff.mpr (iff_of_eq hmem)
    have hsplit : cand = cand.take r ++ [last] := by
      simpa [List.take_of_length_le (by omega : cand.length ≤ r + 1)] using
        List.take_succ_eq_append_getElem (l := cand) (i := r) (by omega)
    rw [hsplit, hpref, hlast_eq]
    rfl

/-- **Single-table lex-first preimage uniqueness via bit-by-bit census**:
if every `k : Fin bound` has a preimage under `C : (Fin nIn → Bool) → (Fin nOut → Bool)`,
`xStar k` is the lexicographically first preimage of `Y k`, and `x : Fin bound → (Fin nIn → Bool)`
is any family of valid preimages whose zero-count at every bit position `b < nIn` is at least
`#{k | xStar k b = false}`, then `x = xStar` identically! -/
theorem lexFirstPreimage_unique_of_census {bound nIn nOut : ℕ}
    (C : (Fin nIn → Bool) → (Fin nOut → Bool))
    (Y : Fin bound → (Fin nOut → Bool))
    (xStar x : Fin bound → (Fin nIn → Bool))
    (hStar_lex : ∀ (k : Fin bound) (u : Fin nIn → Bool),
      C u = Y k → ∀ b : Fin nIn,
        (∀ b' : Fin nIn, b'.val < b.val → u b' = xStar k b') →
        xStar k b = true → u b = true)
    (hx_valid : ∀ k, C (x k) = Y k)
    (hx_census : ∀ b : Fin nIn,
      #{k : Fin bound | xStar k b = false} ≤ #{k : Fin bound | x k b = false}) :
    x = xStar := by
  have hbit : ∀ (m : ℕ) (hm : m ≤ nIn),
      ∀ (b : Fin nIn), b.val < m → ∀ k : Fin bound, x k b = xStar k b := by
    intro m
    induction m with
    | zero => intro _ b hb; omega
    | succ m ih =>
      intro hm b hb
      by_cases hbm : b.val < m
      · exact ih (by omega) b hbm
      · have hbm' : b.val = m := by omega
        have hbeq : b = ⟨m, hm⟩ := Fin.ext hbm'
        subst hbeq
        have hsub : (univ.filter fun k : Fin bound => x k ⟨m, hm⟩ = false) ⊆
            (univ.filter fun k : Fin bound => xStar k ⟨m, hm⟩ = false) := by
          intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk ⊢
          by_contra hne
          have htrue : xStar k ⟨m, hm⟩ = true := Bool.eq_true_of_not_eq_false hne
          have hprev : ∀ b' : Fin nIn, b'.val < m → x k b' = xStar k b' := fun b' hb' =>
            ih (by omega) b' hb' k
          have := hStar_lex k (x k) (hx_valid k) ⟨m, hm⟩ hprev htrue
          exact Bool.false_ne_true (hk.symm.trans this)
        have heq_set := Finset.eq_of_subset_of_card_le hsub (hx_census ⟨m, hm⟩)
        intro k
        have hmem := congrArg (fun S => k ∈ S) heq_set
        simp only [mem_filter, mem_univ, true_and] at hmem
        cases hx0 : x k ⟨m, hm⟩ <;> cases hs0 : xStar k ⟨m, hm⟩ <;> simp_all
  funext k b
  exact hbit nIn le_rfl b b.isLt k

/-! ### Section 2: `H^m` radix bijection, `ltBoundPoly`, and exact binary-carry sum tree -/

namespace RenWilliams

/-- Base-`h` value of a grid tuple `k : Fin m → Fin h`: `∑ i, (k i).val * h ^ i.val`. -/
@[expose] def radixVal {m : ℕ} (h : ℕ) (k : Fin m → Fin h) : ℕ :=
  ∑ i : Fin m, (k i).val * h ^ i.val

/-- Base-`h` digits of `idx : ℕ` of length `m` (requiring `0 < h`). -/
@[expose] def radixDigits (h m idx : ℕ) (hh : 0 < h) : Fin m → Fin h :=
  fun i => ⟨(idx / h ^ i.val) % h, Nat.mod_lt _ hh⟩

theorem radixVal_lt {m h : ℕ} (k : Fin m → Fin h) : radixVal h k < h ^ m := by
  simpa only [radixVal, ← finFunctionFinEquiv_apply] using (finFunctionFinEquiv k).isLt

theorem radixVal_radixDigits {h m idx : ℕ} (hh : 0 < h) (hidx : idx < h ^ m) :
    radixVal h (radixDigits h m idx hh) = idx := by
  calc radixVal h (radixDigits h m idx hh)
      = ∑ i : Fin m, h ^ i.val * Cslib.Radix.digit h idx i.val :=
        Finset.sum_congr rfl fun i _ => by
          simp [radixDigits, Cslib.Radix.digit_eq_div_pow_mod, mul_comm]
    _ = ∑ i ∈ Finset.range m, h ^ i * Cslib.Radix.digit h idx i :=
        Fin.sum_univ_eq_sum_range (fun i => h ^ i * Cslib.Radix.digit h idx i) m
    _ = idx := by rw [Cslib.Radix.sum_digit_mul_pow, Nat.mod_eq_of_lt hidx]

theorem radixDigits_radixVal {h m : ℕ} (hh : 0 < h) (k : Fin m → Fin h) :
    radixDigits h m (radixVal h k) hh = k := by
  funext i
  apply Fin.ext
  simpa only [radixVal, radixDigits, ← Nat.ofDigits_ofFn_eq_sum] using
    Nat.ofDigits_ofFn_div_mod (fun j => (k j).val) (fun j => (k j).isLt) i

/-- Base-`h` bijection `(Fin m → Fin h) ≃ Fin (h ^ m)`. -/
@[expose] def radixEquiv (h m : ℕ) (hh : 0 < h) : (Fin m → Fin h) ≃ Fin (h ^ m) where
  toFun k := ⟨radixVal h k, radixVal_lt k⟩
  invFun idx := radixDigits h m idx.val hh
  left_inv k := radixDigits_radixVal hh k
  right_inv idx := Fin.ext (radixVal_radixDigits hh idx.isLt)

/-- Bit `u` of `radixVal (2 ^ e) k` equals bit `u % e` of the `(u / e)`-th base-`2^e` digit. -/
theorem testBit_radixVal_two_pow {e m : ℕ} (he : 0 < e) (k : Fin m → Fin (2 ^ e))
    {u : ℕ} (hu : u < e * m) :
    (radixVal (2 ^ e) k).testBit u =
      (k ⟨u / e, (Nat.div_lt_iff_lt_mul he).2 (by rw [mul_comm]; exact hu)⟩).val.testBit
        (u % e) := by
  rw [Bool.eq_iff_iff, show radixVal (2 ^ e) k = Nat.ofDigits (2 ^ e) (List.ofFn fun i => (k i).val)
    from (Nat.ofDigits_ofFn_eq_sum (2 ^ e) fun i => (k i).val).symm,
    Nat.testBit_ofDigits_ofFn he (fun i => (k i).val) (fun i => (k i).isLt)]
  refine ⟨fun ⟨r, b, hrb, hb⟩ => ?_, fun h =>
    ⟨⟨u / e, (Nat.div_lt_iff_lt_mul he).2 (by rw [mul_comm]; exact hu)⟩, ⟨u % e, Nat.mod_lt _ he⟩,
      by simpa only [Nat.mul_comm] using Nat.div_add_mod u e, h⟩⟩
  have hr : r.val = u / e := by
    rw [← hrb, Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt b.isLt, zero_add]
  have hbm : b.val = u % e := by
    rw [← hrb, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  have hreq : r = ⟨u / e, (Nat.div_lt_iff_lt_mul he).2 (by rw [mul_comm]; exact hu)⟩ := Fin.ext hr
  rwa [hreq, hbm] at hb

/-- Canonical embedding `Fin h ↪ ZMod p` when `h ≤ p`. -/
@[expose] def finEmbedZMod {h p : ℕ} (hp : h ≤ p) : Fin h ↪ ZMod p where
  toFun u := (u.val : ZMod p)
  inj' a b hab := Fin.ext <| by
    have ha : a.val < p := a.isLt.trans_le hp
    have hb : b.val < p := b.isLt.trans_le hp
    have hval := congrArg ZMod.val hab
    have : NeZero p := ⟨by omega⟩
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

/-- Exact low-degree polynomial over `ZMod p` of individual degree `≤ h - 1` evaluating on `H^m`
to `1` iff `radixVal h k < bound` and `0` otherwise. -/
@[expose] noncomputable def ltBoundPoly (h m p bound : ℕ) (hh : 0 < h) (hp : h ≤ p) [Fact p.Prime] :
    MvPolynomial (Fin m) (ZMod p) :=
  let ι := finEmbedZMod hp
  let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
  if bound ≥ h ^ m then 1
  else
    let d := radixDigits h m bound hh
    ∑ i : Fin m,
      (∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val), (L (d j)).toMvPolynomial j) *
      (∑ u ∈ univ.filter (fun u : Fin h => u.val < (d i).val), (L u).toMvPolynomial i)

theorem ltBoundPoly_mem_restrictDegree (h m p bound : ℕ) (hh : 0 < h) (hp : h ≤ p) [Fact p.Prime] :
    ltBoundPoly h m p bound hh hp ∈ MvPolynomial.restrictDegree (Fin m) (ZMod p) (h - 1) := by
  classical
  unfold ltBoundPoly
  dsimp only
  split_ifs
  · rw [MvPolynomial.mem_restrictDegree]
    intro s hs i
    have hs0 : s = 0 := by simpa [MvPolynomial.support_one] using hs
    simp [hs0]
  · let ι := finEmbedZMod hp
    let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
    have hLdeg (u : Fin h) : (L u).natDegree ≤ h - 1 := by
      rw [Lagrange.natDegree_basis ι.injective.injOn (mem_univ u), card_univ, Fintype.card_fin]
    have hto (u : Fin h) (v w : Fin m) :
        ((L u).toMvPolynomial v).degreeOf w ≤ if w = v then h - 1 else 0 :=
      (MvPolynomial.degreeOf_toMvPolynomial_le (L u) v w).trans
        (by split_ifs <;> [exact hLdeg u; rfl])
    rw [MvPolynomial.mem_restrictDegree]
    intro s hs w
    refine (MvPolynomial.le_degreeOf_of_mem_support w hs).trans
      ((MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun i _ => ?_))
    refine (MvPolynomial.degreeOf_mul_le w _ _).trans ?_
    have h1 : (∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val),
        (L (radixDigits h m bound hh j)).toMvPolynomial j).degreeOf w ≤
        if i.val < w.val then h - 1 else 0 := by
      refine (MvPolynomial.degreeOf_prod_le w _ _).trans ?_
      calc ∑ j ∈ univ.filter (fun j : Fin m => i.val < j.val),
              ((L (radixDigits h m bound hh j)).toMvPolynomial j).degreeOf w
          ≤ ∑ j ∈ univ.filter (fun j : Fin m => i.val < j.val), if j = w then h - 1 else 0 :=
            Finset.sum_le_sum fun j _ => by simpa [eq_comm] using hto _ j w
        _ = if i.val < w.val then h - 1 else 0 := by
            rw [Finset.sum_ite_eq']
            simp
    have h2 : (∑ u ∈ univ.filter (fun u : Fin h => u.val < (radixDigits h m bound hh i).val),
        (L u).toMvPolynomial i).degreeOf w ≤ if w = i then h - 1 else 0 :=
      (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun u _ => hto u i w)
    dsimp only [L, ι] at h1 h2
    split_ifs at h1 h2 with hlt hwi
    · subst hwi
      omega
    · omega
    · omega
    · omega

theorem eval_ltBoundPoly_grid (h m p bound : ℕ) (hh : 0 < h) (hp : h ≤ p) [Fact p.Prime]
    (k : Fin m → Fin h) :
    MvPolynomial.eval (fun i => finEmbedZMod hp (k i)) (ltBoundPoly h m p bound hh hp) =
      if radixVal h k < bound then 1 else 0 := by
  classical
  unfold ltBoundPoly
  dsimp only
  by_cases hbig : bound ≥ h ^ m
  · simp [hbig, (radixVal_lt k).trans_le hbig]
  · rw [ite_eq_right hbig]
    set d := radixDigits h m bound hh
    have hd_val : radixVal h d = bound := radixVal_radixDigits hh (by omega)
    let ι := finEmbedZMod hp
    let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
    have hLeval (u v : Fin h) : (L u).eval (ι v) = if v = u then 1 else 0 := by
      split_ifs with huv
      · subst huv
        exact Lagrange.eval_basis_self ι.injective.injOn (mem_univ v)
      · exact Lagrange.eval_basis_of_ne (Ne.symm huv) (mem_univ v)
    have hterm (i : Fin m) :
        MvPolynomial.eval (fun j => ι (k j))
          ((∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val), (L (d j)).toMvPolynomial j) *
           (∑ u ∈ univ.filter (fun u : Fin h => u.val < (d i).val), (L u).toMvPolynomial i)) =
        if (∀ j : Fin m, i.val < j.val → k j = d j) ∧ (k i).val < (d i).val then 1 else 0 := by
      rw [map_mul, map_prod, map_sum]
      simp only [MvPolynomial.eval_toMvPolynomial, hLeval, Finset.sum_ite_eq, mem_filter, mem_univ,
        true_and]
      have hp1 : (∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val),
            if k j = d j then (1 : ZMod p) else 0) =
          if ∀ j : Fin m, i.val < j.val → k j = d j then 1 else 0 := by
        split_ifs with hall
        · exact Finset.prod_eq_one fun j hj => ite_eq_left (hall j (mem_filter.mp hj).2)
        · push Not at hall
          obtain ⟨j, hjlt, hjne⟩ := hall
          exact Finset.prod_eq_zero (mem_filter.mpr ⟨mem_univ j, hjlt⟩) (ite_eq_right hjne)
      rw [hp1]
      by_cases h1 : ∀ j : Fin m, i.val < j.val → k j = d j
      · by_cases h2 : (k i).val < (d i).val
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, mul_one]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2), mul_zero]
      · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
    rw [map_sum, Finset.sum_congr rfl fun i _ => hterm i]
    have hlex : radixVal h k < radixVal h d ↔
        ∃ i : Fin m, (∀ j : Fin m, i.val < j.val → k j = d j) ∧ (k i).val < (d i).val := by
      have hlt_iff := finFunctionFinEquiv_lt_iff k d
      simp only [Fin.lt_def] at hlt_iff
      exact hlt_iff.trans (exists_congr fun _ => and_comm)
    rw [← hd_val]
    by_cases hlt : radixVal h k < radixVal h d
    · rw [ite_eq_left hlt]
      obtain ⟨i₀, hi₀1, hi₀2⟩ := hlex.mp hlt
      rw [Finset.sum_eq_single i₀]
      · exact ite_eq_left ⟨hi₀1, hi₀2⟩
      · intro i _ hne
        refine ite_eq_right fun ⟨h1, h2⟩ => ?_
        rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt' | hgt'
        · have := h1 i₀ hlt'
          rw [this] at hi₀2
          omega
        · have := hi₀1 i hgt'
          rw [this] at h2
          omega
      · exact fun h => absurd (mem_univ i₀) h
    · rw [ite_eq_right hlt]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hlt (hlex.mpr ⟨i, h⟩)

/-! ### Exact binary-carry sum tree over `H^m` with a single prime `p > 4 * h + 2` -/

/-- Exact binary-carry sum tree equations over `H^m` in `ZMod p` (`p > 4 * h + 2`):
at level `ℓ ≤ m`, `S ℓ u b ∈ {0, 1}` is bit `b` of `∑_{v : H^{m-ℓ}} a(u ++ v)` and
`C ℓ u b r ∈ {0, 1}` is bit `r < wC` of the base-2 carry into bit position `b` when summing `h`
children at level `ℓ + 1`. -/
structure CarrySumTree (h m B wC p : ℕ) where
  /-- Sum bits `S ℓ u b ∈ ZMod p` for level `ℓ ≤ m`, prefix `u : Fin ℓ → Fin h`, bit `b : Fin B`. -/
  S : ∀ ℓ : Fin (m + 1), (Fin ℓ.val → Fin h) → Fin B → ZMod p
  /-- Carry bits `C ℓ u b r ∈ ZMod p` for `ℓ < m`, `u : Fin ℓ → Fin h`, bit `b : Fin (B + 1)`,
  bit position `r : Fin wC`. -/
  C : ∀ ℓ : Fin m, (Fin ℓ.val → Fin h) → Fin (B + 1) → Fin wC → ZMod p

/-- Value of a binary-encoded carry `∑_{r < wC} 2^r * (C ... r)` in `ZMod p`. -/
@[expose] def CarrySumTree.carryZMod {h m B wC p : ℕ} (T : CarrySumTree h m B wC p)
    (ℓ : Fin m) (u : Fin ℓ.val → Fin h) (b : Fin (B + 1)) : ZMod p :=
  ∑ r : Fin wC, ((2 ^ r.val : ℕ) : ZMod p) * T.C ℓ u b r

/-- Helper casting a prefix-plus-digit tuple `Fin.snoc u d : Fin (ℓ + 1) → Fin h`. -/
@[expose] def snocDigit {ℓ h : ℕ} (u : Fin ℓ → Fin h) (d : Fin h) : Fin (ℓ + 1) → Fin h :=
  Fin.snoc u d

/-- Validity predicate for a `CarrySumTree` against a Boolean leaf function
`a : (Fin m → Fin h) → Bool`: every bit is Boolean (`0` or `1`), leaves equal `a k` in bit 0
and `0` in bits `≥ 1`, boundary carries vanish, and every internal node satisfies the linear
carry equation over `ZMod p`. -/
@[expose] def CarrySumTree.Valid {h m B wC p : ℕ} (T : CarrySumTree h m B wC p)
    (a : (Fin m → Fin h) → Bool) : Prop :=
  (∀ ℓ u b, T.S ℓ u b = 0 ∨ T.S ℓ u b = 1) ∧
  (∀ ℓ u b r, T.C ℓ u b r = 0 ∨ T.C ℓ u b r = 1) ∧
  (∀ k : Fin m → Fin h, ∀ b : Fin B,
    T.S (Fin.last m) k b = if b.val = 0 then (if a k then 1 else 0) else 0) ∧
  (∀ ℓ u r, T.C ℓ u 0 r = 0 ∧ T.C ℓ u (Fin.last B) r = 0) ∧
  (∀ (ℓ : Fin m) (u : Fin ℓ.val → Fin h) (b : Fin B),
    T.S ℓ.castSucc u b + 2 * T.carryZMod ℓ u b.succ =
      T.carryZMod ℓ u b.castSucc + ∑ d : Fin h, T.S ℓ.succ (snocDigit u d) b)

/-- Integer decoded from a Boolean-valued `Fin B → ZMod p` bit vector. -/
@[expose] def bitsValNat {B p : ℕ} (v : Fin B → ZMod p) : ℕ :=
  ∑ b : Fin B, (v b).val * 2 ^ b.val

/-- Canonical partial sum `∑_{v : Fin (m - ℓ) → Fin h} a(u ++ v)` at level `ℓ ≤ m`, defined by
explicit sum over all suffix tuples `Fin (m - ℓ) → Fin h`. -/
@[expose] def exactSubtreeSum {h m : ℕ} (a : (Fin m → Fin h) → Bool)
    (ℓ : Fin (m + 1)) (u : Fin ℓ.val → Fin h) : ℕ :=
  ∑ suf : Fin (m - ℓ.val) → Fin h,
    (a fun j : Fin m => if hj : j.val < ℓ.val then u ⟨j.val, hj⟩ else suf ⟨j.val - ℓ.val,
        by omega⟩).toNat

private theorem sum_suffix_castSucc {h m : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin m) {β : Type*} (u : Fin i.val → β) (g : Fin h → β) (F : (Fin m → β) → M) :
    (∑ suf : Fin (m - i.castSucc.val) → Fin h,
      F fun j => if hj : j.val < i.castSucc.val then u ⟨j.val, hj⟩
        else g (suf ⟨j.val - i.castSucc.val, by omega⟩)) =
    ∑ d : Fin h, ∑ suf : Fin (m - i.succ.val) → Fin h,
      F fun j => if hj : j.val < i.succ.val then Fin.snoc (α := fun _ => β) u (g d) ⟨j.val, hj⟩
        else g (suf ⟨j.val - i.succ.val, by omega⟩) := by
  let eSplit : (Fin (m - i.castSucc.val) → Fin h) ≃ Fin h × (Fin (m - i.succ.val) → Fin h) :=
    (Equiv.arrowCongr (finCongr (by simp; omega)) (Equiv.refl _)).trans
      (Fin.consEquiv fun _ => Fin h).symm
  rw [Fintype.sum_equiv eSplit _ (fun pr =>
      F fun j => if hj : j.val < i.succ.val then Fin.snoc (α := fun _ => β) u (g pr.1) ⟨j.val, hj⟩
        else g (pr.2 ⟨j.val - i.succ.val, by omega⟩)) ?_,
    Fintype.sum_prod_type]
  intro suf
  congr 1
  funext j
  by_cases h1 : j.val < i.val
  · simp only [Fin.val_castSucc, Fin.val_succ, h1, show j.val < i.val + 1 by omega, ↓reduceDIte,
      Fin.snoc, cast_eq]
    rfl
  · by_cases h2 : j.val = i.val
    · simp only [Fin.val_castSucc, Fin.val_succ, h1, show j.val < i.val + 1 by omega, ↓reduceDIte,
        Fin.snoc, cast_eq, eSplit, Equiv.trans_apply, Equiv.arrowCongr_apply,
        Fin.consEquiv_symm_apply]
      congr 2
      exact Fin.ext (by simp [h2])
    · simp only [Fin.val_castSucc, Fin.val_succ, h1, show ¬j.val < i.val + 1 by omega, ↓reduceDIte,
        eSplit, Equiv.trans_apply, Equiv.arrowCongr_apply, Fin.consEquiv_symm_apply]
      congr 2
      exact Fin.ext (by simp; omega)

private theorem exactSubtreeSum_last {h m : ℕ} (a : (Fin m → Fin h) → Bool)
    (k : Fin m → Fin h) :
    exactSubtreeSum a (Fin.last m) k = if a k then 1 else 0 := by
  have : IsEmpty (Fin (m - (Fin.last m).val)) := ⟨fun j => by have := j.isLt; simp at this⟩
  unfold exactSubtreeSum
  rw [Fintype.sum_unique]
  have hk : (fun j : Fin m => if hj : j.val < (Fin.last m).val then k ⟨j.val, hj⟩
      else (default : Fin (m - (Fin.last m).val) → Fin h) ⟨j.val - (Fin.last m).val, by omega⟩) =
      k := funext fun j => by simp [j.isLt]
  rw [hk]
  cases a k <;> rfl

private theorem exactSubtreeSum_castSucc {h m : ℕ} (a : (Fin m → Fin h) → Bool)
    (ℓ : Fin m) (u : Fin ℓ.val → Fin h) :
    exactSubtreeSum a ℓ.castSucc u = ∑ d : Fin h, exactSubtreeSum a ℓ.succ (snocDigit u d) :=
  sum_suffix_castSucc ℓ u id fun k => (a k).toNat

private theorem exactSubtreeSum_le_pow {h m : ℕ} (a : (Fin m → Fin h) → Bool)
    (ℓ : Fin (m + 1)) (u : Fin ℓ.val → Fin h) :
    exactSubtreeSum a ℓ u ≤ h ^ (m - ℓ.val) := by
  unfold exactSubtreeSum
  calc _ ≤ ∑ _suf : Fin (m - ℓ.val) → Fin h, 1 :=
        Finset.sum_le_sum fun suf _ => by cases a _ <;> decide
    _ = h ^ (m - ℓ.val) := by simp

private theorem exactSubtreeSum_zero_eq_sum {h m : ℕ} (a : (Fin m → Fin h) → Bool) :
    exactSubtreeSum a 0 Fin.elim0 = ∑ k : Fin m → Fin h, (a k).toNat :=
  Fintype.sum_equiv (Equiv.arrowCongr (finCongr (by simp)) (Equiv.refl _)) _ _ fun _ => rfl

/-- Exact carry sequence when adding `h` natural numbers in binary. -/
@[expose] def exactCarry {h : ℕ} (vs : Fin h → ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => (exactCarry vs b + ∑ d : Fin h, ((vs d).testBit b).toNat) / 2

private theorem exactCarry_spec {h : ℕ} (vs : Fin h → ℕ) :
    ∀ b, (∑ d : Fin h, vs d) / 2 ^ b =
      exactCarry vs b + ∑ d : Fin h, (vs d) / 2 ^ b := by
  intro b
  induction b with
  | zero => simp [exactCarry]
  | succ b ih =>
    have hstep (x : ℕ) : x / 2 ^ b = 2 * (x / 2 ^ (b + 1)) + (x.testBit b).toNat := by
      rw [Cslib.Radix.toNat_testBit_eq_digit, Cslib.Radix.digit_eq_div_pow_mod,
        pow_succ, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod _ 2).symm
    have hsum_split : ∑ d : Fin h, (vs d) / 2 ^ b =
        2 * (∑ d : Fin h, (vs d) / 2 ^ (b + 1)) + ∑ d : Fin h, ((vs d).testBit b).toNat := by
      sum_ring [hstep]
    have htot := hstep (∑ d : Fin h, vs d)
    rw [ih, hsum_split] at htot
    have hrem : ((∑ d : Fin h, vs d).testBit b).toNat < 2 := by
      cases (∑ d : Fin h, vs d).testBit b <;> decide
    unfold exactCarry
    omega

private theorem exactCarry_bit_eq {h : ℕ} (vs : Fin h → ℕ) (b : ℕ) :
    (((∑ d : Fin h, vs d).testBit b).toNat) + 2 * exactCarry vs (b + 1) =
      exactCarry vs b + ∑ d : Fin h, ((vs d).testBit b).toNat := by
  have hmod : ((∑ d : Fin h, vs d).testBit b).toNat =
      (exactCarry vs b + ∑ d : Fin h, ((vs d).testBit b).toNat) % 2 := by
    rw [Cslib.Radix.toNat_testBit_eq_digit, Cslib.Radix.digit_eq_div_pow_mod, exactCarry_spec,
      Nat.add_mod, Finset.sum_nat_mod, ← Nat.add_mod]
    congr 2
    exact Finset.sum_congr rfl fun d _ => by
      rw [Cslib.Radix.toNat_testBit_eq_digit, Cslib.Radix.digit_eq_div_pow_mod]
  rw [hmod, exactCarry, add_comm]
  exact Nat.div_add_mod _ 2

/-- **Canonical honest `CarrySumTree`** for any leaf predicate `a : (Fin m → Fin h) → Bool`. -/
@[expose] def honestCarrySumTree (h m B wC p : ℕ) (a : (Fin m → Fin h) → Bool) :
    CarrySumTree h m B wC p where
  S ℓ u b := if (exactSubtreeSum a ℓ u).testBit b.val then 1 else 0
  C ℓ u b r :=
    if (exactCarry (fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)) b.val).testBit r.val
    then 1 else 0

/-- Binary reconstruction of `x < 2 ^ w` from its `w` low bits. -/
theorem sum_testBit_mul_two_pow {w x : ℕ} (hx : x < 2 ^ w) :
    ∑ r : Fin w, (if x.testBit r.val then (1 : ℕ) else 0) * 2 ^ r.val = x := by
  simpa [mul_comm, Bool.toNat] using Nat.sum_two_pow_mul_testBit hx

/-- **Completeness of `honestCarrySumTree`**: whenever `h ^ m < 2 ^ B` and `h ≤ 2 ^ wC`, the
canonical `honestCarrySumTree` satisfies `Valid` and its root decodes to `∑ k, (a k).toNat`. -/
theorem carrySumTree_complete {h m B wC p : ℕ} (hh : 1 ≤ h) (hB : h ^ m < 2 ^ B)
    (hwC : h ≤ 2 ^ wC) (hp : 2 ≤ p) (a : (Fin m → Fin h) → Bool) :
    (honestCarrySumTree h m B wC p a).Valid a ∧
      bitsValNat ((honestCarrySumTree h m B wC p a).S 0 Fin.elim0) =
        ∑ k : Fin m → Fin h, (a k).toNat := by
  have : NeZero p := ⟨by omega⟩
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one_eq_one_mod p ▸ Nat.mod_eq_of_lt hp
  have hcarry_lt (vs : Fin h → ℕ) : ∀ b, exactCarry vs b < h := fun b => by
    induction b with
    | zero => exact hh
    | succ b ih =>
      have hsum : ∑ d : Fin h, ((vs d).testBit b).toNat ≤ h :=
        (Finset.sum_le_sum (g := fun _ => 1) fun d _ => by
          cases (vs d).testBit b <;> decide).trans_eq (by simp)
      unfold exactCarry
      omega
  have hcarry_eq (ℓ : Fin m) (u : Fin ℓ.val → Fin h) (b : Fin (B + 1)) :
      (honestCarrySumTree h m B wC p a).carryZMod ℓ u b =
        (exactCarry (fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)) b.val : ZMod p) :=
            by
    set c := exactCarry (fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)) b.val
    unfold CarrySumTree.carryZMod honestCarrySumTree
    dsimp only
    rw [show (c : ZMod p) =
        ((∑ r : Fin wC, (if c.testBit r.val then (1 : ℕ) else 0) * 2 ^ r.val : ℕ) : ZMod p) by
      rw [sum_testBit_mul_two_pow ((hcarry_lt _ b.val).trans_le hwC)], Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases c.testBit r.val <;> simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ℓ u b
    dsimp only [honestCarrySumTree]
    split_ifs <;> simp
  · intro ℓ u b r
    dsimp only [honestCarrySumTree]
    split_ifs <;> simp
  · intro k b
    change (if (exactSubtreeSum a (Fin.last m) k).testBit b.val then (1 : ZMod p) else 0) = _
    rw [exactSubtreeSum_last]
    cases a k <;> cases hb : b.val <;> simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  · intro ℓ u r
    refine ⟨by simp [honestCarrySumTree, exactCarry], ?_⟩
    set vs := fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)
    have hsum_le : ∑ d : Fin h, vs d ≤ h ^ m :=
      (exactSubtreeSum_castSucc a ℓ u).symm ▸ (exactSubtreeSum_le_pow a ℓ.castSucc u).trans
        (Nat.pow_le_pow_right hh (Nat.sub_le m ℓ.val))
    have hc0 : exactCarry vs B = 0 := by
      have := exactCarry_spec vs B
      rw [Nat.div_eq_of_lt (hsum_le.trans_lt hB)] at this
      omega
    change (if (exactCarry vs (Fin.last B).val).testBit r.val then (1 : ZMod p) else 0) = 0
    simp [Fin.val_last, hc0]
  · intro ℓ u b
    rw [hcarry_eq, hcarry_eq]
    set vs := fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)
    have hcast : ((((∑ d : Fin h, vs d).testBit b.val).toNat + 2 * exactCarry vs (b.val + 1) : ℕ) :
        ZMod p) =
        (((exactCarry vs b.val + ∑ d : Fin h, ((vs d).testBit b.val).toNat : ℕ) : ZMod p)) :=
      congrArg Nat.cast (exactCarry_bit_eq vs b.val)
    have hbit_cast (t : Bool) : (if t then (1 : ZMod p) else 0) = (t.toNat : ZMod p) := by
      cases t <;> simp
    change (if (exactSubtreeSum a ℓ.castSucc u).testBit b.val then (1 : ZMod p) else 0) + _ =
      _ + ∑ d : Fin h, if (vs d).testBit b.val then (1 : ZMod p) else 0
    rw [exactSubtreeSum_castSucc]
    simp_rw [hbit_cast]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Fin.val_succ,
      Fin.val_castSucc] using hcast
  · unfold bitsValNat
    have hlt : exactSubtreeSum a 0 Fin.elim0 < 2 ^ B :=
      (exactSubtreeSum_le_pow a 0 Fin.elim0).trans_lt (by simpa using hB)
    rw [← exactSubtreeSum_zero_eq_sum, ← sum_testBit_mul_two_pow hlt]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (if (exactSubtreeSum a 0 Fin.elim0).testBit b.val then (1 : ZMod p) else 0).val *
      2 ^ b.val = _
    split_ifs <;> simp [h1val]

/-- **Soundness and exact uniqueness of `CarrySumTree`**:
over any prime modulus `p` with `1 + 2 * 2 ^ wC < p` and `2 ^ wC + h < p`, and `0 < B`, any
`Valid` `CarrySumTree` has root value **equal in `ℕ`** to `∑ k, (a k).toNat` AND agrees
bit-for-bit with `honestCarrySumTree` everywhere! -/
theorem carrySumTree_sound_unique {h m B wC p : ℕ} (hB0 : 0 < B)
    (hp1 : 1 + 2 * 2 ^ wC < p) (hp2 : 2 ^ wC + h < p)
    {a : (Fin m → Fin h) → Bool} {T : CarrySumTree h m B wC p}
    (hT : T.Valid a) :
    bitsValNat (T.S 0 Fin.elim0) = ∑ k : Fin m → Fin h, (a k).toNat ∧
    (∀ ℓ u b, T.S ℓ u b = (honestCarrySumTree h m B wC p a).S ℓ u b) ∧
    (∀ ℓ u b r, T.C ℓ u b r = (honestCarrySumTree h m B wC p a).C ℓ u b r) := by
  have : Fact (1 < p) := ⟨by have := Nat.one_le_two_pow (n := wC); omega⟩
  have : NeZero p := ⟨by omega⟩
  obtain ⟨hSbool, hCbool, hleaf, hCbdy, hrec⟩ := hT
  have hval_le_one {x : ZMod p} (hx : x = 0 ∨ x = 1) : x.val ≤ 1 := by
    rcases hx with rfl | rfl <;> simp [ZMod.val_one]
  have hbits_eq {N : ℕ} {v : Fin N → ZMod p} (hv : ∀ i, v i = 0 ∨ v i = 1) :
      bitsValNat v = ∑ j : Fin N, (decide (v j = 1)).toNat * 2 ^ j.val :=
    Finset.sum_congr rfl fun j _ => by rcases hv j with h | h <;> simp [h, ZMod.val_one]
  have hbit_eq {N : ℕ} {v : Fin N → ZMod p} (hv : ∀ i, v i = 0 ∨ v i = 1) {x : ℕ}
      (hx : bitsValNat v = x) (i : Fin N) :
      v i = if x.testBit i.val then (1 : ZMod p) else 0 := by
    have htb : x.testBit i.val = decide (v i = 1) := by
      rw [← hx, hbits_eq hv, Bool.eq_iff_iff,
        Nat.testBit_sum_injective univ Fin.val Fin.val_injective.injOn]
      simp [← Fin.ext_iff]
    rw [htb]
    rcases hv i with h | h <;> simp [h]
  have hcarry_lt (ℓ : Fin m) (u : Fin ℓ.val → Fin h) (b : Fin (B + 1)) :
      bitsValNat (T.C ℓ u b) < 2 ^ wC := by
    rw [hbits_eq (hCbool ℓ u b)]
    exact Nat.sum_injective_lt_two_pow univ Fin.val Fin.val_injective.injOn _ fun r _ => r.isLt
  have hbit_nat (ℓ' : Fin m) (u : Fin ℓ'.val → Fin h) (b : Fin B) :
      (T.S ℓ'.castSucc u b).val + 2 * bitsValNat (T.C ℓ' u b.succ) =
        bitsValNat (T.C ℓ' u b.castSucc) + ∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) b).val := by
    have := hval_le_one (hSbool ℓ'.castSucc u b)
    have := hcarry_lt ℓ' u b.succ
    have := hcarry_lt ℓ' u b.castSucc
    have hsum : ∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) b).val ≤ h :=
      (Finset.sum_le_sum fun d _ => hval_le_one (hSbool ℓ'.succ (snocDigit u d) b)).trans_eq
        (by simp)
    have hval := congrArg ZMod.val (show
        (((T.S ℓ'.castSucc u b).val + 2 * bitsValNat (T.C ℓ' u b.succ) : ℕ) : ZMod p) =
        ((bitsValNat (T.C ℓ' u b.castSucc) +
          ∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) b).val : ℕ) : ZMod p) by
      simpa only [CarrySumTree.carryZMod, bitsValNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sum, ZMod.natCast_zmod_val, mul_comm (T.C _ _ _ _)] using hrec ℓ' u b)
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have hlevel : ∀ (dist : ℕ) (ℓ : Fin (m + 1)), m - ℓ.val = dist → ∀ u : Fin ℓ.val → Fin h,
      bitsValNat (T.S ℓ u) = exactSubtreeSum a ℓ u := fun dist => by
    induction dist with
    | zero =>
      intro ℓ hℓ u
      obtain rfl : ℓ = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB0.ne'
      rw [exactSubtreeSum_last, bitsValNat, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, hleaf u, Nat.succ_ne_zero,
        ↓reduceIte, ZMod.val_zero, zero_mul, Finset.sum_const_zero, add_zero]
      cases a u <;> simp [ZMod.val_one]
    | succ dist ih =>
      intro ℓ hℓ
      obtain ⟨ℓ', rfl⟩ : ∃ ℓ' : Fin m, ℓ = ℓ'.castSucc := ⟨⟨ℓ.val, by omega⟩, Fin.ext rfl⟩
      intro u
      have hc_cancel : ∑ b : Fin B, 2 * bitsValNat (T.C ℓ' u b.succ) * 2 ^ b.val =
          ∑ b : Fin B, bitsValNat (T.C ℓ' u b.castSucc) * 2 ^ b.val := by
        let f (k : Fin (B + 1)) : ℕ := bitsValNat (T.C ℓ' u k) * 2 ^ k.val
        have h1 : ∑ b : Fin B, f b.succ = ∑ k, f k := by
          simpa [f, bitsValNat, (hCbdy ℓ' u _).1] using (Fin.sum_univ_succ f).symm
        have h2 : ∑ k, f k = ∑ b : Fin B, f b.castSucc := by
          simpa [f, bitsValNat, (hCbdy ℓ' u _).2] using Fin.sum_univ_castSucc f
        exact (Finset.sum_congr rfl fun b _ => by
          simp only [f, Fin.val_succ, pow_succ', mul_assoc, mul_left_comm]).trans (h1.trans h2)
      have hsum_all : bitsValNat (T.S ℓ'.castSucc u) +
            ∑ b : Fin B, 2 * bitsValNat (T.C ℓ' u b.succ) * 2 ^ b.val =
          (∑ b : Fin B, bitsValNat (T.C ℓ' u b.castSucc) * 2 ^ b.val) +
            ∑ d : Fin h, bitsValNat (T.S ℓ'.succ (snocDigit u d)) := by
        calc _ = ∑ b : Fin B,
              ((T.S ℓ'.castSucc u b).val + 2 * bitsValNat (T.C ℓ' u b.succ)) * 2 ^ b.val := by
                sum_ring [bitsValNat]
          _ = ∑ b : Fin B, (bitsValNat (T.C ℓ' u b.castSucc) +
                ∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) b).val) * 2 ^ b.val :=
                Finset.sum_congr rfl fun b _ => congrArg (· * 2 ^ b.val) (hbit_nat ℓ' u b)
          _ = _ := by sum_ring [bitsValNat, Finset.sum_comm (s := (univ : Finset (Fin B)))]
      rw [exactSubtreeSum_castSucc]
      exact (show bitsValNat (T.S ℓ'.castSucc u) = _ by omega).trans
        (Finset.sum_congr rfl fun d _ => ih ℓ'.succ (by simp at hℓ ⊢; omega) (snocDigit u d))
  have hS_all (ℓ : Fin (m + 1)) (u : Fin ℓ.val → Fin h) (b : Fin B) :
      T.S ℓ u b = (honestCarrySumTree h m B wC p a).S ℓ u b :=
    hbit_eq (hSbool ℓ u) (hlevel (m - ℓ.val) ℓ rfl u) b
  have hSval (ℓ : Fin (m + 1)) (u : Fin ℓ.val → Fin h) (b : Fin B) :
      (T.S ℓ u b).val = ((exactSubtreeSum a ℓ u).testBit b.val).toNat := by
    rw [hS_all]
    change (if _ then (1 : ZMod p) else 0).val = _
    cases (exactSubtreeSum a ℓ u).testBit b.val <;> simp [ZMod.val_one]
  have hC_val (ℓ : Fin m) (u : Fin ℓ.val → Fin h) : ∀ (b : ℕ) (hb : b ≤ B),
      bitsValNat (T.C ℓ u ⟨b, by omega⟩) =
        exactCarry (fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)) b := fun b => by
    induction b with
    | zero => intro _; simp [bitsValNat, (hCbdy ℓ u _).1, exactCarry]
    | succ b ihb =>
      intro hb
      have hbn := hbit_nat ℓ u ⟨b, by omega⟩
      have hex := exactCarry_bit_eq (fun d => exactSubtreeSum a ℓ.succ (snocDigit u d)) b
      rw [← exactSubtreeSum_castSucc] at hex
      simp only [hSval, Fin.castSucc_mk, ihb (by omega)] at hbn
      change _ + 2 * bitsValNat (T.C ℓ u ⟨b + 1, by omega⟩) = _ at hbn
      omega
  refine ⟨(hlevel m 0 (by simp) Fin.elim0).trans (exactSubtreeSum_zero_eq_sum a), hS_all,
    fun ℓ u b r => hbit_eq (hCbool ℓ u b) ?_ r⟩
  simpa using hC_val ℓ u b.val (Nat.lt_succ_iff.mp b.isLt)

/-! ### Section 3: Single-prime `H^m` polynomial zero-check system (`ZeroCheckProof`) -/

/-- Grid equality polynomial `eq_H(z, k) = ∏ i, ∑ u : Fin h, L_u(z_i) * L_u(k_i)` on
`Fin (m + m) → ZMod p`, of individual degree `≤ h - 1`. -/
@[expose] noncomputable def eqHPoly (h m p : ℕ) (hp : h ≤ p) [Fact p.Prime] :
    MvPolynomial (Fin m ⊕ Fin m) (ZMod p) :=
  let ι := finEmbedZMod hp
  let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
  ∏ i : Fin m, ∑ u : Fin h,
    (L u).toMvPolynomial (Sum.inl i) * (L u).toMvPolynomial (Sum.inr i)

theorem eval_eqHPoly_grid (h m p : ℕ) (hp : h ≤ p) [Fact p.Prime]
    (z : Fin m → ZMod p) (k : Fin m → Fin h) :
    MvPolynomial.eval (Sum.elim z (fun i => finEmbedZMod hp (k i))) (eqHPoly h m p hp) =
      ∏ i : Fin m, (Lagrange.basis univ (finEmbedZMod hp) (k i)).eval (z i) := by
  classical
  let ι := finEmbedZMod hp
  let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
  unfold eqHPoly
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single (k i)]
  · rw [map_mul, MvPolynomial.eval_toMvPolynomial, MvPolynomial.eval_toMvPolynomial]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Lagrange.eval_basis_self ι.injective.injOn (mem_univ (k i)), mul_one]
  · intro u _ hu
    rw [map_mul, MvPolynomial.eval_toMvPolynomial, MvPolynomial.eval_toMvPolynomial]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Lagrange.eval_basis_of_ne hu (mem_univ (k i)), mul_zero]
  · exact fun hnot => absurd (mem_univ (k i)) hnot

/-- Partial-sum zero-check polynomial
`g_i(z, k_{< i}) = ∑_{v : H^{m-i}} eq_H(z, k_{<i}++v) * E(k_{<i}++v)` for `0 ≤ i ≤ m`,
evaluated as a function `(Fin m → ZMod p) → (Fin i → ZMod p) → ZMod p`. -/
@[expose] noncomputable def zeroCheckEval {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p)) (i : Fin (m + 1)) :
    (Fin m → ZMod p) → (Fin i.val → ZMod p) → ZMod p :=
  let ι := finEmbedZMod hp
  fun z pref =>
    ∑ suf : Fin (m - i.val) → Fin h,
      let k : Fin m → ZMod p := fun j =>
        if hj : j.val < i.val then pref ⟨j.val, hj⟩ else ι (suf ⟨j.val - i.val, by omega⟩)
      MvPolynomial.eval (Sum.elim z k) (eqHPoly h m p hp) * MvPolynomial.eval k E

/-- **Completeness of `zeroCheckEval`**:
1. At `i = m`, `zeroCheckEval E (Fin.last m) z k = eval (Sum.elim z k) eqHPoly * eval k E`.
2. For `i < m`,
   `zeroCheckEval E i.castSucc z u = ∑ d : Fin h, zeroCheckEval E i.succ z (Fin.snoc u (ι d))`.
3. If `∀ k : Fin m → Fin h, eval (ι ∘ k) E = 0`, then
   `zeroCheckEval E 0 z Fin.elim0 = 0` for all `z`. -/
theorem zeroCheckEval_complete {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p)) :
    (∀ z k, zeroCheckEval hp E (Fin.last m) z k =
      MvPolynomial.eval (Sum.elim z k) (eqHPoly h m p hp) * MvPolynomial.eval k E) ∧
    (∀ (i : Fin m) z u,
      zeroCheckEval hp E i.castSucc z u =
        ∑ d : Fin h, zeroCheckEval hp E i.succ z (Fin.snoc u (finEmbedZMod hp d))) ∧
    ((∀ k : Fin m → Fin h, MvPolynomial.eval (fun j => finEmbedZMod hp (k j)) E = 0) →
      ∀ z, zeroCheckEval hp E 0 z Fin.elim0 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z k
    have : IsEmpty (Fin (m - (Fin.last m).val)) := ⟨fun j => by have := j.isLt; simp at this⟩
    unfold zeroCheckEval
    rw [Fintype.sum_unique]
    have hk : (fun j : Fin m => if hj : j.val < (Fin.last m).val then k ⟨j.val, hj⟩
        else finEmbedZMod hp
          ((default : Fin (m - (Fin.last m).val) → Fin h) ⟨j.val - (Fin.last m).val, by omega⟩)) =
        k := funext fun j => by simp [j.isLt]
    dsimp only
    rw [hk]
  · exact fun i z u => sum_suffix_castSucc i u (finEmbedZMod hp) fun k =>
      MvPolynomial.eval (Sum.elim z k) (eqHPoly h m p hp) * MvPolynomial.eval k E
  · intro hzero z
    refine Finset.sum_eq_zero fun suf _ => mul_eq_zero_of_right _ ?_
    simpa only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero] using
      hzero fun j => suf ⟨j.val, by simp⟩

/-- **Soundness and exact uniqueness of the `H^m` zero-check system**:
if functions `G i : (Fin m → ZMod p) → (Fin i → ZMod p) → ZMod p` satisfy the base, inductive,
and root identities everywhere, then:
1. `G i = zeroCheckEval hp E i` **identically** for every `i : Fin (m + 1)`, AND
2. `∀ k : Fin m → Fin h, MvPolynomial.eval (ι ∘ k) E = 0`! -/
theorem zeroCheckEval_sound_and_unique {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p))
    (G : ∀ i : Fin (m + 1), (Fin m → ZMod p) → (Fin i.val → ZMod p) → ZMod p)
    (hbase : ∀ z k, G (Fin.last m) z k =
      MvPolynomial.eval (Sum.elim z k) (eqHPoly h m p hp) * MvPolynomial.eval k E)
    (hstep : ∀ (i : Fin m) z u,
      G i.castSucc z u = ∑ d : Fin h, G i.succ z (Fin.snoc u (finEmbedZMod hp d)))
    (hroot : ∀ z, G 0 z Fin.elim0 = 0) :
    (∀ i z u, G i z u = zeroCheckEval hp E i z u) ∧
    (∀ k : Fin m → Fin h, MvPolynomial.eval (fun j => finEmbedZMod hp (k j)) E = 0) := by
  obtain ⟨hcb, hcs, _⟩ := zeroCheckEval_complete hp E
  have huniq : ∀ (dist : ℕ) (i : Fin (m + 1)), m - i.val = dist →
      ∀ z u, G i z u = zeroCheckEval hp E i z u := by
    intro dist
    induction dist with
    | zero =>
      intro i hi z u
      obtain rfl : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hbase, hcb]
    | succ dist ih =>
      intro i hi
      let i' : Fin m := ⟨i.val, by omega⟩
      have hcast : i = i'.castSucc := Fin.ext rfl
      rw [hcast]
      intro z u
      rw [hstep i' z u, hcs i' z u]
      exact Finset.sum_congr rfl fun d _ => ih i'.succ (by simp [i']; omega) z _
  have hG_eq (i : Fin (m + 1)) (z : Fin m → ZMod p) (u : Fin i.val → ZMod p) :
      G i z u = zeroCheckEval hp E i z u := huniq (m - i.val) i rfl z u
  refine ⟨hG_eq, fun k => ?_⟩
  let ι := finEmbedZMod hp
  have h0 : zeroCheckEval hp E 0 (fun j => ι (k j)) Fin.elim0 = 0 :=
    (hG_eq 0 (fun j => ι (k j)) Fin.elim0).symm.trans (hroot (fun j => ι (k j)))
  have h0' : ∑ suf : Fin m → Fin h,
      MvPolynomial.eval (Sum.elim (fun j => ι (k j)) (fun j => ι (suf j))) (eqHPoly h m p hp) *
      MvPolynomial.eval (fun j => ι (suf j)) E = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun suf _ => ?_
    have hfun : (fun j : Fin m =>
        if hj : j.val < (0 : Fin (m + 1)).val then Fin.elim0 ⟨j.val, hj⟩
        else finEmbedZMod hp (suf ⟨j.val - (0 : Fin (m + 1)).val, by omega⟩)) =
        fun j => finEmbedZMod hp (suf j) := funext fun j => by
      rw [dite_eq_right (by simp)]
      rfl
    exact congrArg₂ (· * ·)
      (congrArg (fun f => MvPolynomial.eval (Sum.elim (fun j => ι (k j)) f) (eqHPoly h m p hp))
        hfun.symm)
      (congrArg (fun f => MvPolynomial.eval f E) hfun.symm)
  rw [Finset.sum_eq_single k] at h0'
  · rw [eval_eqHPoly_grid, Finset.prod_eq_one fun i _ =>
        Lagrange.eval_basis_self ι.injective.injOn (mem_univ (k i)), one_mul] at h0'
    exact h0'
  · intro suf _ hne
    rw [eval_eqHPoly_grid]
    have hex : ∃ j : Fin m, k j ≠ suf j := by
      by_contra hall
      push Not at hall
      exact hne (funext fun r => (hall r).symm)
    obtain ⟨j, hj⟩ := hex
    rw [Finset.prod_eq_zero (mem_univ j) (Lagrange.eval_basis_of_ne hj.symm (mem_univ (k j))),
      zero_mul]
  · exact fun hnot => absurd (mem_univ k) hnot

/-! ### Section 4: Self-corrected polynomial identity test over `F ^ n` -/

/-- **Self-corrected polynomial identity soundness**:
suppose `P₁, P₂ ∈ MvPolynomial.restrictDegree (Fin n) F D` are distinct polynomials (`P₁ ≠ P₂`)
approximated by point oracles `f₁, f₂ : (Fin n → F) → F` within Hamming distance
`< |F|^n / (10 * (n * D + 1))` over a finite field `F` with `10 * (n * D + 1) ≤ |F|`.
Then for nonzero interpolation nodes `ν : Fin (n * D + 1) ↪ F`, sampling a uniformly random
`(x, v) ∈ F^n × F^n` and comparing `lagrangeDecode ν f₁ x v = lagrangeDecode ν f₂ x v`
rejects (`≠`) on **strictly more than half** of all `(|F|^n)^2` pairs `(x, v)`! -/
theorem selfCorrect_identity_sound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n D : ℕ} (hcard : 10 * (n * D + 1) ≤ Fintype.card F)
    (ν : Fin (n * D + 1) ↪ F) (hν : ∀ i, ν i ≠ 0)
    {P₁ P₂ : MvPolynomial (Fin n) F}
    (hP₁ : P₁ ∈ MvPolynomial.restrictDegree (Fin n) F D)
    (hP₂ : P₂ ∈ MvPolynomial.restrictDegree (Fin n) F D)
    (hne : P₁ ≠ P₂)
    {f₁ f₂ : (Fin n → F) → F}
    (hf₁ : 10 * (n * D + 1) * hammingDist f₁ (fun x => MvPolynomial.eval x P₁) <
      Fintype.card F ^ n)
    (hf₂ : 10 * (n * D + 1) * hammingDist f₂ (fun x => MvPolynomial.eval x P₂) <
      Fintype.card F ^ n) :
    (Fintype.card F ^ n) ^ 2 <
      2 * #{p : (Fin n → F) × (Fin n → F) |
        lagrangeDecode ν f₁ p.1 p.2 ≠ lagrangeDecode ν f₂ p.1 p.2} := by
  classical
  set q := Fintype.card F
  set M := q ^ n
  have hM_pos : 0 < M := pow_pos Fintype.card_pos n
  have hrm {P : MvPolynomial (Fin n) F} (hP : P ∈ MvPolynomial.restrictDegree (Fin n) F D) :
      (fun x => MvPolynomial.eval x P) ∈ reedMuller F n (n * D) :=
    eval_mem_reedMuller <| Finset.sup_le fun s hs => by
      calc s.sum (fun _ e => e) = ∑ i : Fin n, s i := Finsupp.sum_fintype _ _ (fun _ => rfl)
        _ ≤ ∑ _i : Fin n, D :=
          Finset.sum_le_sum fun i _ => (MvPolynomial.mem_restrictDegree (Fin n) P D).mp hP s hs i
        _ = n * D := by simp
  have hB_err {P : MvPolynomial (Fin n) F} {f : (Fin n → F) → F}
      (hP : P ∈ MvPolynomial.restrictDegree (Fin n) F D)
      (hf : 10 * (n * D + 1) * hammingDist f (fun x => MvPolynomial.eval x P) < M) :
      10 * #{p : (Fin n → F) × (Fin n → F) |
        lagrangeDecode ν f p.1 p.2 ≠ MvPolynomial.eval p.1 P} ≤ M * M := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.mul_sum]
    calc _ ≤ ∑ _x : Fin n → F, M := Finset.sum_le_sum fun x _ => by
            rw [← Finset.card_filter]
            have h1 := card_lagrangeDecode_ne_le ν hν (hrm hP) f x
            have hlt : 10 * ((n * D + 1) * hammingDist f (fun y => MvPolynomial.eval y P)) < M := by
              rwa [← mul_assoc]
            exact (Nat.mul_le_mul_left 10 h1).trans hlt.le
      _ = M * M := by simp [M, q]
  have hsz := card_eval_eq_zero_le_of_restrictDegree
    ((MvPolynomial.restrictDegree (Fin n) F D).sub_mem hP₁ hP₂) (sub_ne_zero.mpr hne)
  have hzero_le : 10 * #{x : Fin n → F | MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂} ≤ M := by
    have heq_f : #{x : Fin n → F | MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂} =
        #{x : Fin n → F | MvPolynomial.eval x (P₁ - P₂) = 0} :=
      congrArg Finset.card (Finset.filter_congr fun x _ => by simp [sub_eq_zero])
    rw [heq_f]
    cases n with
    | zero =>
      have h0 : #{x : Fin 0 → F | MvPolynomial.eval x (P₁ - P₂) = 0} = 0 :=
        Nat.eq_zero_of_le_zero (by simpa using hsz)
      rw [h0]
      simp
    | succ m =>
      calc 10 * #{x : Fin (m + 1) → F | MvPolynomial.eval x (P₁ - P₂) = 0}
          ≤ (10 * ((m + 1) * D)) * q ^ m := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left 10 (by simpa using hsz)
        _ ≤ q * q ^ m := Nat.mul_le_mul_right _ (by omega)
        _ = M := (pow_succ' q m).symm
  let Bad : Finset ((Fin n → F) × (Fin n → F)) :=
    univ.filter fun p => lagrangeDecode ν f₁ p.1 p.2 = lagrangeDecode ν f₂ p.1 p.2
  have hBad_card : #Bad ≤
      #{p : (Fin n → F) × (Fin n → F) | MvPolynomial.eval p.1 P₁ = MvPolynomial.eval p.1 P₂} +
      #{p : (Fin n → F) × (Fin n → F) | lagrangeDecode ν f₁ p.1 p.2 ≠ MvPolynomial.eval p.1 P₁} +
      #{p : (Fin n → F) × (Fin n → F) |
        lagrangeDecode ν f₂ p.1 p.2 ≠ MvPolynomial.eval p.1 P₂} := by
    have hsub : Bad ⊆
        (univ.filter (fun p : (Fin n → F) × (Fin n → F) =>
          MvPolynomial.eval p.1 P₁ = MvPolynomial.eval p.1 P₂) ∪
         univ.filter (fun p : (Fin n → F) × (Fin n → F) =>
          lagrangeDecode ν f₁ p.1 p.2 ≠ MvPolynomial.eval p.1 P₁)) ∪
        univ.filter (fun p : (Fin n → F) × (Fin n → F) =>
          lagrangeDecode ν f₂ p.1 p.2 ≠ MvPolynomial.eval p.1 P₂) := by
      intro p hp
      simp only [Bad, mem_filter, mem_univ, true_and, mem_union] at hp ⊢
      by_contra! hc
      exact hc.1.1 (hc.1.2.symm.trans (hp.trans hc.2))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hB0 : #{p : (Fin n → F) × (Fin n → F) |
      MvPolynomial.eval p.1 P₁ = MvPolynomial.eval p.1 P₂} =
      #{x : Fin n → F | MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂} * M := by
    have hprod : (univ.filter fun p : (Fin n → F) × (Fin n → F) =>
          MvPolynomial.eval p.1 P₁ = MvPolynomial.eval p.1 P₂) =
        (univ.filter fun x : Fin n → F =>
          MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂) ×ˢ
          (univ : Finset (Fin n → F)) := by
      ext ⟨x, v⟩
      simp
    rw [hprod, card_product, card_univ, Fintype.card_fun, Fintype.card_fin]
  have h10Bad : 10 * #Bad ≤ 3 * M ^ 2 := by
    have h0m : 10 * #{p : (Fin n → F) × (Fin n → F) |
        MvPolynomial.eval p.1 P₁ = MvPolynomial.eval p.1 P₂} ≤ M * M := by
      rw [hB0, ← mul_assoc]
      exact Nat.mul_le_mul_right M hzero_le
    have h1 := hB_err hP₁ hf₁
    have h2 := hB_err hP₂ hf₂
    have hmul := Nat.mul_le_mul_left 10 hBad_card
    rw [Nat.mul_add, Nat.mul_add] at hmul
    rw [pow_two]
    omega
  have hpart : #Bad + #{p : (Fin n → F) × (Fin n → F) |
      lagrangeDecode ν f₁ p.1 p.2 ≠ lagrangeDecode ν f₂ p.1 p.2} = M ^ 2 := by
    simpa only [Bad, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_two]
      using Finset.card_filter_add_card_filter_not
        (s := (univ : Finset ((Fin n → F) × (Fin n → F))))
        (p := fun p => lagrangeDecode ν f₁ p.1 p.2 = lagrangeDecode ν f₂ p.1 p.2)
  have hM2_pos : 0 < M ^ 2 := pow_pos hM_pos 2
  omega

end RenWilliams

end Cslib.Complexity

