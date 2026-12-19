/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Operators
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.ParityP
public import CslibFrontier.Computability.Languages.Slice
import CslibFrontier.Computability.Circuit.Boolean.BoundedError
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Complexity.Classes.ParityP.Lowness
import CslibFrontier.Computability.Complexity.Classes.Toda.Hierarchy
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Derandomization
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Tactic.Linarith

/-!
# Derandomization-to-`⊕P` circuit lower bounds and Adleman for `BP·(P/poly)`

This module connects Toda's theorem (`PH ⊆ BP·⊕P`), Papadimitriou–Zachos self-lowness
(`P^{⊕P} = ⊕P`), Kannan's fixed-polynomial lower bound (`Σ₃ ⊄ SIZE(n^k)`, `Σ₃ ⊆ PH`), and the
Nisan–Wigderson / Impagliazzo–Wigderson / Sudan–Trevisan–Vadhan hardness-vs-randomness pipeline:

1. **Adleman for `BP·(P/poly)` and `⊕P ⊆ P/poly → PH ⊆ P/poly`:**
   * `Cslib.Complexity.BPOp_PPolyOn_subset_PPolyOn`: `BP·(P/poly) ⊆ P/poly`.
   * `Cslib.Complexity.PH_subset_PPolyOn_of_ParityP_subset_PPolyOn`: `⊕P ⊆ P/poly → PH ⊆ P/poly`.
2. **Nisan–Wigderson oracle derandomization for `BP·(P/poly)` and `⊕P ⊄ SIZE(n^k)`:**
   * `Cslib.Complexity.mem_PWithOracle_of_boundedError_of_mem_PPolyOn_of_isAverageCaseHard`:
     if `L_E ∈ E` is average-case hard for De Morgan size `2 ^ (n / c)`, and a problem `A` is
     decided with bounded error by a relation `L' ∈ PPolyOn (encProd enc encBits)`, then the
     Nisan–Wigderson generator fools `r ↦ [(x, r) ∈ L']`, so enumerating the `poly(|x|)` seeds and
     querying the oracle `O := encProd enc encBits '' L'` places `A ∈ PWithOracle O enc`.
   * `Cslib.Complexity.PH_subset_ParityP_of_isAverageCaseHard_of_ParityP_subset_PPolyOn`:
     combining Toda (`PH ⊆ BP·⊕P`), the NW oracle derandomization above, and Papadimitriou–Zachos
     (`P^{⊕P} ⊆ ⊕P`), average-case hardness in `E` together with `⊕P ⊆ P/poly` yields `PH ⊆ ⊕P`.
   * `Cslib.Complexity.exists_mem_ParityP_notMem_SIZE_of_isAverageCaseHard` and
     `Cslib.Complexity.exists_mem_ParityP_notMem_SIZE_of_eventually_two_pow_le_complexity`:
     exponential worst-case (or average-case) circuit lower bounds in `E` imply that for every
     fixed exponent `k`, some language in `⊕P` escapes `SIZE (fun n => c * (n + 1) ^ k)` for all
     `c` [ImpagliazzoWigderson1997], [KlivansVanMelkebeek2002], [Kannan1982], [Toda1991].

## Main results

* `Cslib.Complexity.BPOp_PPolyOn_subset_PPolyOn`,
  `Cslib.Complexity.PH_subset_PPolyOn_of_ParityP_subset_PPolyOn`.
* `Cslib.Complexity.mem_PWithOracle_of_boundedError_of_mem_PPolyOn_of_isAverageCaseHard`,
  `Cslib.Complexity.PH_subset_ParityP_of_isAverageCaseHard_of_ParityP_subset_PPolyOn`.
* `Cslib.Complexity.exists_mem_ParityP_notMem_SIZE_of_isAverageCaseHard`,
  `Cslib.Complexity.exists_mem_ParityP_notMem_SIZE_of_eventually_two_pow_le_complexity`.

## References

* [L. Adleman, *Two theorems on random polynomial time*][Adleman1978]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [R. Impagliazzo, A. Wigderson, *P = BPP if E requires exponential circuits: Derandomizing the
  XOR lemma*][ImpagliazzoWigderson1997]
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
* [A. R. Klivans, D. van Melkebeek, *Graph nonisomorphism has subexponential size proofs unless the
  polynomial-time hierarchy collapses*, SIAM J. Comput. 31(5):1501–1526, 2002]
  [KlivansVanMelkebeek2002]
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [C. H. Papadimitriou, S. Zachos, *Two remarks on the power of counting*][PapadimitriouZachos1983]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR
  lemma*][SudanTrevisanVadhan2001]
* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG.NisanWigderson
open Cslib.HardnessEncoding Cslib.Probability
open _root_.Turing.MultiTapeTM Finset Filter

/-! ### 1. Adleman for `BP·(P/poly)` and non-uniform `⊕P` collapses -/

/-- **Adleman's theorem for `BP·(P/poly)`**: bounded-error randomness over any relation in `P/poly`
stays in `P/poly`, for every instance encoding `enc`. -/
theorem BPOp_PPolyOn_subset_PPolyOn {α : Type} {enc : α ↪ List Bool} :
    BPOp enc (PPolyOn (encProd enc encBits)) ⊆ PPolyOn enc := by
  classical
  rintro A ⟨p, L', ⟨L_bits, hL_bits, hLL'⟩, hdec⟩
  have hF_poly : PolynomiallyBounded
      (fun n => complexity interpretation (single (framedSlice L_bits n (p.eval n)))) := by
    set q := fun N => complexity interpretation (single (L_bits.slice N))
    have hq : PolynomiallyBounded q := hL_bits
    exact PolynomiallyBounded.mono_of_le (g := fun n => q (2 * n + 1 + p.eval n) + 2)
      (by fun_prop) fun n => complexity_substitute_le _ _
  obtain ⟨L, hL, hLg⟩ := PPoly.exists_of_boundedError
    (fun n => framedSlice L_bits n (p.eval n)) hF_poly (Language.encodes enc)
    (Language.encodesMember enc A) fun n x ⟨a, ha⟩ => by
      have h := hdec a
      dsimp only [BoundedErrorAt] at h
      rw [ha, List.length_ofFn] at h
      have hv (r : Fin (p.eval n) → Bool) :
          decide ((a, List.ofFn r) ∈ L') = true ↔
            framedSlice L_bits n (p.eval n) (Fin.append x r) = true := by
        rw [decide_eq_true_iff, hLL', framedSlice_append_eq_true, encProd_apply, encBits_apply, ha]
      have hcard (b : Bool) :
          #{r : Fin (p.eval n) → Bool | decide ((a, List.ofFn r) ∈ L') = b} =
            #{r : Fin (p.eval n) → Bool |
              framedSlice L_bits n (p.eval n) (Fin.append x r) = b} :=
        congrArg Finset.card (Finset.filter_congr fun r _ => by
          cases b
          · simpa only [← Bool.not_eq_true] using not_congr (hv r)
          · exact hv r)
      by_cases haA : a ∈ A
      · rw [(Language.encodesMember_eq_true_iff ha).2 haA, ← hcard true]
        exact h.1 haA
      · rw [Bool.eq_false_iff.2 (mt (Language.encodesMember_eq_true_iff ha).1 haA), ← hcard false]
        exact h.2 haA
  exact ⟨L, hL, Language.mem_iff_of_slice_eq_encodesMember hLg⟩

/-- **`⊕P ⊆ P/poly → PH ⊆ P/poly`**: combining Toda's theorem (`PH ⊆ BP·⊕P`) with Adleman's
theorem (`BP·(P/poly) ⊆ P/poly`). -/
theorem PH_subset_PPolyOn_of_ParityP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (h : ParityP encBits ⊆ PPolyOn encBits) :
    PH enc ⊆ PPolyOn enc :=
  PH_subset_BPOp_ParityP.trans
    ((BPOp_mono (ParityP_subset_PPolyOn_of_encBits h _)).trans BPOp_PPolyOn_subset_PPolyOn)

/-! ### 2. Nisan–Wigderson oracle derandomization for `BP·(P/poly)` -/

/-- The seed map of the Nisan–Wigderson generator for oracle derandomization. -/
private abbrev nwOracleGen {α : Type} (g : List Bool → Bool) (seed block overlap out : α → ℕ)
    (x : α) : List Bool → List Bool :=
  listGenerator g (block x) ((greedyMasks (seed x) (block x) (overlap x)).take (out x))

open Classical in
/-- A polynomial-time query-list generator followed by strict majority over oracle answers yields a
decider in `PWithOracle O enc`. -/
private theorem mem_PWithOracle_of_queryList_majority {α : Type} {enc : α ↪ List Bool}
    {O : Set (List Bool)} {queryList : α → List (List Bool)} {decider : α → Bool} {A : Set α}
    (hqlist : ComputableInPolyTime queryList enc (encList encBits))
    (hdec : ∀ x, BitString.listStrictMajority ((queryList x).map fun w => decide (w ∈ O)) =
      decider x)
    (hA : ∀ x, x ∈ A ↔ decider x = true) :
    A ∈ PWithOracle O enc := by
  let prog : α → WordQueryComp Unit Bool := fun x =>
    BitString.listStrictMajority <$> (queryList x).mapM queryBit
  have hinterpret_mapM : ∀ (ws : List (List Bool)) {m : Type → Type} [Monad m] [LawfulMonad m]
      (h : Unit × List Bool → m (List Bool)),
      OracleComp.interpret h (ws.mapM queryBit) =
        ws.mapM fun w => OracleComp.interpret h (queryBit w) := by
    intro ws m _ _ h
    induction ws with
    | nil => simp only [List.mapM_nil, OracleComp.interpret_pure]
    | cons w ws ih =>
      simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_pure, ih]
  have hprog_ppt : IsOraclePPTOn enc encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (prog x)) := by
    have htrav : IsOraclePPTOn enc (encList encBool)
        (fun x => (queryList x).mapM fun w =>
          OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
      IsOraclePPTOn.mapMWith (item := encBits) (output := encBool) hqlist
        (isOraclePPTOn_queryBit (.snd enc encBits))
    have hstrict : ComputableInPolyTime BitString.listStrictMajority (encList encBool) encBool :=
      ComputableInPolyTime.bitsStrictMajority.comp ComputableInPolyTime.listToBits
    convert htrav.map hstrict using 1
    funext x
    simp only [prog, OracleComp.interpret_map, hinterpret_mapM]
  have hmapM_id : ∀ (ws : List (List Bool)) (f : List Bool → Bool),
      List.mapM (m := Id) f ws = ws.map f := by
    intro ws f
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.mapM_cons, List.map_cons, ih]
      rfl
  have hprog_eq (x : α) :
      OracleComp.interpret (m := Id) (languageOracle O) (prog x) = decider x := by
    rw [show prog x = BitString.listStrictMajority <$> (queryList x).mapM queryBit from rfl,
      OracleComp.interpret_map, hinterpret_mapM]
    simp only [interpret_queryBit]
    change BitString.listStrictMajority
      (List.mapM (m := Id) (fun w => decide (w ∈ O)) (queryList x)) = decider x
    rw [hmapM_id, hdec x]
  exact ⟨decider, ⟨prog, hprog_ppt.isOraclePolyTimeOn, hprog_eq⟩, hA⟩

open Classical in
/-- Pointwise discrepancy bound for the greedy Nisan–Wigderson generator against a `P/poly`
relation `L'` on input `x`, given an average-case hard slice of `L_E` and log-size parameter `τ`. -/
private theorem nwOracleGen_discrepancy_lt {L_E : Language Bool} {c n₀ τ m : ℕ}
    {g : List Bool → Bool} (hslice : (fun y : Fin (c * (4 * τ)) → Bool => g (List.ofFn y)) =
      L_E.slice (c * (4 * τ)))
    (hc : 0 < c) (hn₀ : ∀ n ≥ n₀, IsAverageCaseHard (L_E.slice n) (2 ^ (n / c)))
    (hτ3 : n₀ + 3 ≤ τ) {α : Type} {enc : α ↪ List Bool} {L' : Set (α × List Bool)}
    {L_bits : Language Bool} (hLL' : ∀ q, q ∈ L' ↔ encProd enc encBits q ∈ L_bits)
    {x : α} (hBτ : 8 * (m + complexity interpretation
      (single (L_bits.slice (2 * (enc x).length + 1 + m))) + 5) ≤ 2 ^ τ) :
    let b := 2 ^ (8 * c + 1)
    let gen : List Bool → List Bool :=
      listGenerator g (c * (4 * τ)) ((greedyMasks ((b + 1) * τ) (c * (4 * τ)) (τ - 1)).take m)
    |(#{z : Fin ((b + 1) * τ) → Bool | decide ((x, gen (List.ofFn z)) ∈ L') = true} : ℝ) /
        2 ^ ((b + 1) * τ) -
      acceptCount (fun q => decide (q ∈ L')) x m / 2 ^ m| < 1 / 6 := by
  intro b gen
  obtain ⟨hlen, hs, hεs⟩ := nw_design_and_size_bounds hc (by omega) hBτ
  set test : BooleanFunction m := fun r => decide ((x, List.ofFn r) ∈ L') with htest_def
  have htest : complexity interpretation (single test) ≤
      complexity interpretation (single (L_bits.slice (2 * (enc x).length + 1 + m))) + 2 := by
    have h := complexity_le_of_append_take L_bits (delimit (enc x)) le_rfl (f := test) fun r => by
      rw [htest_def, List.take_of_length_le (by simp), decide_eq_true_iff, hLL', encProd_apply,
        encBits_apply]
    rwa [length_delimit] at h
  have hgap := abs_card_div_sub_card_div_lt (Design.greedy _ _ _ _ hlen)
    (Nat.mul_div_cancel_left (4 * τ) hc ▸ hn₀ (c * (4 * τ)) (by nlinarith)) hs hεs test htest
  have hseeds : #{z : Fin ((b + 1) * τ) → Bool | decide ((x, gen (List.ofFn z)) ∈ L') = true} =
      #{z | test (generator (Design.greedy ((b + 1) * τ) (c * (4 * τ)) (τ - 1) m hlen)
        (L_E.slice (c * (4 * τ))) z) = true} := by
    refine congrArg _ (filter_congr fun z _ => ?_)
    have hgen_eq : gen (List.ofFn z) =
        List.ofFn (generator (Design.greedy ((b + 1) * τ) (c * (4 * τ)) (τ - 1) m hlen)
          (L_E.slice (c * (4 * τ))) z) := by
      change listGenerator g (c * (4 * τ))
        ((greedyMasks ((b + 1) * τ) (c * (4 * τ)) (τ - 1)).take m) (List.ofFn z) = _
      rw [listGenerator_take_greedyMasks hlen, hslice]
    rw [htest_def, hgen_eq]
  rwa [hseeds]

open Classical in
/-- **Nisan–Wigderson oracle derandomization for `BP·(P/poly)`**: if `L_E ∈ E encBits` has slices
average-case hard for De Morgan size `2 ^ (n / c)`, and `A` is decided with bounded error by a
relation `L' ∈ PPolyOn (encProd enc encBits)`, then enumerating the `poly(|enc x|)` Nisan–Wigderson
seeds and querying the oracle `O := encProd enc encBits '' L'` places `A ∈ PWithOracle O enc`. -/
theorem mem_PWithOracle_of_boundedError_of_mem_PPolyOn_of_isAverageCaseHard
    {L_E : Language Bool} {c : ℕ}
    (hE : (L_E : Set (List Bool)) ∈ E encBits) (hc : 0 < c)
    (hard : ∀ᶠ n in atTop, IsAverageCaseHard (L_E.slice n) (2 ^ (n / c)))
    {α : Type} {enc : α ↪ List Bool} {p : Polynomial ℕ} {A : Set α} {L' : Set (α × List Bool)}
    (hL'_ppoly : L' ∈ PPolyOn (encProd enc encBits))
    (hdec : DecidesWithBoundedError enc p (fun x => decide (x ∈ L')) A) :
    A ∈ PWithOracle (encProd enc encBits '' L') enc := by
  obtain ⟨k, hE_dtime⟩ := mem_E_iff.1 hE
  obtain ⟨g, hgE, hg⟩ := exists_computableInO_of_mem_DTIME hE_dtime
  have hslice (n : ℕ) : (fun y : Fin n → Bool => g (List.ofFn y)) = L_E.slice n := by
    funext y
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, ← hgE]
    rfl
  obtain ⟨L_bits, hL_bits, hLL'⟩ := hL'_ppoly
  let Tc : ℕ → ℕ := fun N =>
    complexity interpretation (single (L_bits.slice (2 * N + 1 + p.eval N)))
  have hBpoly : PolynomiallyBounded (fun N => p.eval N + Tc N + 5) :=
    have hTc : PolynomiallyBounded Tc :=
      (mem_PPoly.1 hL_bits).comp (g := fun N => 2 * N + 1 + p.eval N) (by fun_prop)
    by fun_prop
  obtain ⟨e, he⟩ := hBpoly.exists_clog_le_mul_log
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hard
  let t : ℕ → ℕ := fun N => n₀ + 3 + e * (Nat.log 2 N + 1)
  let b := 2 ^ (8 * c + 1)
  let seedFn : α → ℕ := fun x => (b + 1) * t (enc x).length
  let gen : α → List Bool → List Bool :=
    nwOracleGen g seedFn (fun x => c * (4 * t (enc x).length)) (fun x => t (enc x).length - 1)
      (fun x => p.eval (enc x).length)
  have hlog2 : ComputableInPolyTime (fun x => Nat.log 2 (enc x).length) enc encUnary :=
    ComputableInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.encoding_length enc))
  have ht_pt : ComputableInPolyTime (fun x => t (enc x).length) enc encUnary := by
    dsimp only [t]
    fun_prop
  have hseed_pt : ComputableInPolyTime seedFn enc encUnary := by
    dsimp only [seedFn]
    fun_prop
  have hgen_pt : ComputableInPolyTime (fun q : α × List Bool => gen q.1 q.2)
      (encProd enc encBits) encBits :=
    computableInPolyTime_listGenerator_greedyMasks
      (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k h)) hg hseed_pt
      (block := fun x => c * (4 * t (enc x).length)) (by fun_prop)
      (overlap := fun x => t (enc x).length - 1) (by fun_prop)
      (out := fun x => p.eval (enc x).length) (by fun_prop) (by growth_poly) (by growth_poly)
  have henum_pt : ComputableInPolyTime (fun x => BitString.enumList (seedFn x)) enc
      (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hseed_pt (by growth_poly)
  let queryList : α → List (List Bool) := fun x =>
    (BitString.enumList (seedFn x)).map fun z => encProd enc encBits (x, gen x z)
  have hqlist_pt : ComputableInPolyTime queryList enc (encList encBits) :=
    ComputableInPolyTime.mapWithInput henum_pt
      (((ComputableInPolyTime.fst enc encBits).prod hgen_pt).encoding_comp)
  refine mem_PWithOracle_of_queryList_majority hqlist_pt
    (decider := seedDecider (fun q => decide (q ∈ L')) gen seedFn) (fun x => ?_) (fun x => ?_)
  · dsimp only [queryList, seedDecider]
    rw [List.map_map]
    simp only [Function.comp_def, (encProd enc encBits).injective.mem_set_image]
  · set N := (enc x).length
    have hBτ : 8 * (p.eval N + Tc N + 5) ≤ 2 ^ t N := by
      dsimp only [t]
      rw [pow_add]
      exact Nat.mul_le_mul (by rw [pow_add]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
        ((Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (he N)))
    have hbound := nwOracleGen_discrepancy_lt (hslice _) hc hn₀ (by dsimp only [t]; omega) hLL' hBτ
    exact (seedDecider_eq_true_iff (boundedErrorAt_true_iff.1 ∘ (hdec x).1)
      (boundedErrorAt_false_iff.1 ∘ (hdec x).2) gen seedFn hbound).symm

/-! ### 3. Hardness-vs-randomness `⊕P ⊄ SIZE(n^k)` (Impagliazzo–Wigderson / Klivans–Melkebeek) -/

/-- **Hardness + `⊕P ⊆ P/poly` collapses `PH` into `⊕P`**: under average-case hardness in `E`,
if `ParityP encBits ⊆ PPolyOn encBits`, then `PH enc ⊆ ParityP enc` for every encoding `enc`
(via Toda's `PH ⊆ BP·⊕P`, NW oracle derandomization, and Papadimitriou–Zachos `P^{⊕P} ⊆ ⊕P`). -/
theorem PH_subset_ParityP_of_isAverageCaseHard_of_ParityP_subset_PPolyOn
    {L_E : Language Bool} {c : ℕ}
    (hE : (L_E : Set (List Bool)) ∈ E encBits) (hc : 0 < c)
    (hard : ∀ᶠ n in atTop, IsAverageCaseHard (L_E.slice n) (2 ^ (n / c)))
    (hPP : ParityP encBits ⊆ PPolyOn encBits)
    {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) :
    PH enc ⊆ ParityP enc := by
  intro A hA
  obtain ⟨p, L', hL'_par, hdec⟩ := PH_subset_BPOp_ParityP hA
  have hL'_ppoly : L' ∈ PPolyOn (encProd enc encBits) :=
    ParityP_subset_PPolyOn_of_encBits hPP (encProd enc encBits) hL'_par
  have hA_oracle : A ∈ PWithOracle (encProd enc encBits '' L') enc :=
    mem_PWithOracle_of_boundedError_of_mem_PPolyOn_of_isAverageCaseHard hE hc hard hL'_ppoly hdec
  have hO_par : encProd enc encBits '' L' ∈ ParityP encBits :=
    mem_ParityP_image (D.pair Decoder.bits) hL'_par
  exact PWithOracle_subset_ParityP_of_mem_ParityP hO_par enc hA_oracle

/-- **Average-case hardness in `E` implies fixed-polynomial circuit lower bounds for `⊕P`**:
if some language in `E` has slices average-case hard for De Morgan size `2 ^ (n / c)`, then for
every fixed exponent `k : ℕ`, some language in `ParityP encBits` escapes
`SIZE (fun n => c' * (n + 1) ^ k)` for all `c' : ℕ` [KlivansVanMelkebeek2002], [Kannan1982],
[Toda1991]. -/
theorem exists_mem_ParityP_notMem_SIZE_of_isAverageCaseHard
    {L_E : Language Bool} {c : ℕ}
    (hE : (L_E : Set (List Bool)) ∈ E encBits) (hc : 0 < c)
    (hard : ∀ᶠ n in atTop, IsAverageCaseHard (L_E.slice n) (2 ^ (n / c)))
    (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ParityP encBits ∧
      ∀ c' : ℕ, L ∉ SIZE fun n => c' * (n + 1) ^ k := by
  by_cases hPP : ParityP encBits ⊆ PPolyOn encBits
  · have hPH_par : PH encBits ⊆ ParityP encBits :=
      PH_subset_ParityP_of_isAverageCaseHard_of_ParityP_subset_PPolyOn hE hc hard hPP Decoder.bits
    refine ⟨Kannan.language k,
      hPH_par (SigmaP_subset_PH 3 (Kannan.language_mem_SigmaP_three k)),
      Kannan.language_notMem_SIZE k⟩
  · have hex : ∃ L : Language Bool, (L : Set (List Bool)) ∈ ParityP encBits ∧ L ∉ PPoly := by
      by_contra hall
      push Not at hall
      exact hPP fun A hA => mem_PPolyOn_encBits_iff.mpr (hall A hA)
    obtain ⟨L, hL_par, hL_notP⟩ := hex
    refine ⟨L, hL_par, fun c' hSIZE => hL_notP (mem_PPoly_iff_exists_mem_SIZE.mpr
      ⟨max c' k, SIZE_mono (fun n => ?_) hSIZE⟩)⟩
    exact Nat.mul_le_mul (le_max_left c' k)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right c' k))

/-- **Worst-case exponential hardness in `E` implies fixed-polynomial circuit lower bounds for
`⊕P`** [ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [KlivansVanMelkebeek2002]: if some
language in `E` requires De Morgan circuits of size `2 ^ (γ * n)` for some `γ > 0` at all
sufficiently large lengths `n`, then for every fixed exponent `k : ℕ`, some language in
`ParityP encBits` escapes `SIZE (fun n => c' * (n + 1) ^ k)` for all `c' : ℕ`. -/
theorem exists_mem_ParityP_notMem_SIZE_of_eventually_two_pow_le_complexity
    {L_E : Language Bool} (hE : (L_E : Set (List Bool)) ∈ E encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (L_E.slice n)))
    (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ParityP encBits ∧
      ∀ c' : ℕ, L ∉ SIZE fun n => c' * (n + 1) ^ k :=
  exists_mem_ParityP_notMem_SIZE_of_isAverageCaseHard
    (HardnessEncoding.encodedLanguage_mem_E hE (blockFactor γ))
    (c := hardnessDivisor γ) (by unfold hardnessDivisor; positivity)
    (by simpa only [slice_encodedLanguage] using eventually_isAverageCaseHard_encodedSlice hγ hard)
    k

end Cslib.Complexity
